'use strict';

/* ==========================================================================
   SmartCalc — Vanilla JavaScript Calculator Engine & UI Controller
   No external libraries or eval(): uses a safe recursive-descent math parser.
   ========================================================================== */

/* --------------------------------------------------------------------------
   1. Constants & DOM References
   -------------------------------------------------------------------------- */
const STORAGE_KEY = 'smartcalc_history_v1';
const MAX_HISTORY_ITEMS = 50;
const BINARY_OPERATORS = ['+', '-', '*', '/'];

const displayArea = document.getElementById('displayArea');
const previousExpressionEl = document.getElementById('previousExpression');
const mainExpressionWrap = document.getElementById('mainExpressionWrap');
const mainDisplayEl = document.getElementById('mainDisplay');
const livePreviewEl = document.getElementById('livePreview');
const keypadEl = document.getElementById('keypad');
const copyBtn = document.getElementById('copyBtn');

const historyPanel = document.getElementById('historyPanel');
const historyToggleBtn = document.getElementById('historyToggleBtn');
const historyListEl = document.getElementById('historyList');
const historyEmptyEl = document.getElementById('historyEmpty');
const historyCountEl = document.getElementById('historyCount');
const clearHistoryBtn = document.getElementById('clearHistoryBtn');

const shortcutsToggleBtn = document.getElementById('shortcutsToggleBtn');
const shortcutsPopover = document.getElementById('shortcutsPopover');
const shortcutsCloseBtn = document.getElementById('shortcutsCloseBtn');
const toastEl = document.getElementById('toast');

/* --------------------------------------------------------------------------
   2. Application State
   -------------------------------------------------------------------------- */
const state = {
  expression: '',        // Internal math expression using +, -, *, /, %, √, ², ( )
  previousText: '',      // Subtle top line showing the last evaluated expression
  lastResult: null,      // Raw numeric string of the last answer
  justEvaluated: false,  // True right after pressing "="
  hasError: false,       // True when an error message is displayed
  errorMessage: '',      // Human-friendly error text
  history: loadHistory() // Array of { id, expression, displayExpr, result, formattedResult, timestamp }
};

let toastTimer = null;

/* --------------------------------------------------------------------------
   3. Safe Expression Parser (Tokenizer + Recursive Descent)
   --------------------------------------------------------------------------
   Grammar (lowest to highest precedence):
     expression  := addSub
     addSub      := mulDiv (('+' | '-') mulDiv)*
                    Note: "a + b%" is computed as a + (a * b / 100)
                    and "a - b%" is computed as a - (a * b / 100).
     mulDiv      := unary (('*' | '/') unary)*
     unary       := ('+' | '-') unary | postfix
     postfix     := primary ('%' | '²')*
     primary     := NUMBER | '√' unary | '(' expression ')'

   Before parsing, we also:
     - Auto-close unmatched '(' brackets when evaluating.
     - Insert implicit multiplication where natural, e.g. 2(3+4) -> 2*(3+4),
       (2+3)(4+5) -> (2+3)*(4+5), 2√(9) -> 2*√(9), 5%2 -> 5%*2.
   -------------------------------------------------------------------------- */

/**
 * Custom error class for predictable calculator errors.
 */
class CalcError extends Error {
  constructor(message) {
    super(message);
    this.name = 'CalcError';
  }
}

/**
 * Convert raw expression string into a clean list of tokens.
 */
function tokenize(rawExpr) {
  const tokens = [];
  let i = 0;

  while (i < rawExpr.length) {
    const ch = rawExpr[i];

    // Skip any whitespace
    if (ch === ' ' || ch === '\t') {
      i++;
      continue;
    }

    // Number literal (supports decimals and scientific notation like 1.5e+12)
    if (isDigit(ch) || ch === '.') {
      let numStr = '';
      let hasDot = false;

      while (i < rawExpr.length) {
        const c = rawExpr[i];
        if (isDigit(c)) {
          numStr += c;
          i++;
        } else if (c === '.' && !hasDot) {
          hasDot = true;
          numStr += c;
          i++;
        } else if ((c === 'e' || c === 'E') && numStr.length > 0 && !numStr.includes('e') && !numStr.includes('E')) {
          numStr += c;
          i++;
          if (i < rawExpr.length && (rawExpr[i] === '+' || rawExpr[i] === '-')) {
            numStr += rawExpr[i];
            i++;
          }
        } else {
          break;
        }
      }

      if (rawExpr[i] === '.' && hasDot) {
        throw new CalcError('Invalid number');
      }

      const value = Number(numStr);
      if (numStr === '.' || !Number.isFinite(value)) {
        throw new CalcError('Invalid number');
      }
      tokens.push({ type: 'NUMBER', value });
      continue;
    }

    // Single-character operators, brackets, and special math symbols
    if (BINARY_OPERATORS.includes(ch)) {
      tokens.push({ type: 'OP', value: ch });
    } else if (ch === '(') {
      tokens.push({ type: 'LPAREN', value: ch });
    } else if (ch === ')') {
      tokens.push({ type: 'RPAREN', value: ch });
    } else if (ch === '%') {
      tokens.push({ type: 'PERCENT', value: ch });
    } else if (ch === '²') {
      tokens.push({ type: 'SQUARE', value: ch });
    } else if (ch === '√') {
      tokens.push({ type: 'SQRT', value: ch });
    } else {
      throw new CalcError('Invalid expression');
    }

    i++;
  }

  return insertImplicitMultiplication(tokens);
}

/**
 * Automatically insert '*' between tokens that imply multiplication.
 * Example: 2(3+4) => 2*(3+4), (2)(3) => (2)*(3), 2√(9) => 2*√(9).
 */
function insertImplicitMultiplication(tokens) {
  const result = [];
  const prevCanMultiply = new Set(['NUMBER', 'RPAREN', 'PERCENT', 'SQUARE']);
  const nextCanMultiply = new Set(['NUMBER', 'LPAREN', 'SQRT']);

  for (let i = 0; i < tokens.length; i++) {
    const current = tokens[i];
    if (result.length > 0) {
      const prev = result[result.length - 1];
      if (prevCanMultiply.has(prev.type) && nextCanMultiply.has(current.type)) {
        result.push({ type: 'OP', value: '*' });
      }
    }
    result.push(current);
  }

  return result;
}

/**
 * Count unmatched opening parentheses in an expression string.
 */
function countUnclosedBrackets(expr) {
  let balance = 0;
  for (const ch of expr) {
    if (ch === '(') balance++;
    else if (ch === ')' && balance > 0) balance--;
  }
  return balance;
}

/**
 * Safely evaluate a calculator expression string without using eval().
 */
function evaluateExpression(rawExpr) {
  if (!rawExpr || !rawExpr.trim()) {
    throw new CalcError('Invalid expression');
  }

  // Auto-close any open brackets (e.g., "√(9" becomes "√(9)")
  const unclosed = countUnclosedBrackets(rawExpr);
  const completedExpr = rawExpr + ')'.repeat(unclosed);

  const tokens = tokenize(completedExpr);
  if (tokens.length === 0) {
    throw new CalcError('Invalid expression');
  }

  let pos = 0;

  function peek() {
    return tokens[pos] || null;
  }

  function consume() {
    return tokens[pos++];
  }

  // Addition and subtraction (lowest precedence)
  function parseAddSub() {
    let left = parseMulDiv();

    while (peek() && peek().type === 'OP' && (peek().value === '+' || peek().value === '-')) {
      const op = consume().value;
      const right = parseMulDiv();

      // Smart percentage rule: 100 + 10% = 110, 100 - 15% = 85
      const rightValue = right.isSimplePercent ? left.value * right.value : right.value;

      left = {
        value: op === '+' ? left.value + rightValue : left.value - rightValue,
        isSimplePercent: false
      };
    }

    return left;
  }

  // Multiplication and division
  function parseMulDiv() {
    let left = parseUnary();

    while (peek() && peek().type === 'OP' && (peek().value === '*' || peek().value === '/')) {
      const op = consume().value;
      const right = parseUnary();

      if (op === '/') {
        if (right.value === 0) {
          throw new CalcError('Cannot divide by zero');
        }
        left = { value: left.value / right.value, isSimplePercent: false };
      } else {
        left = { value: left.value * right.value, isSimplePercent: false };
      }
    }

    return left;
  }

  // Unary plus and minus (e.g., -5, +3, -(2+4))
  function parseUnary() {
    if (peek() && peek().type === 'OP' && (peek().value === '+' || peek().value === '-')) {
      const op = consume().value;
      const operand = parseUnary();
      return {
        value: op === '-' ? -operand.value : operand.value,
        isSimplePercent: false
      };
    }
    return parsePostfix();
  }

  // Postfix operators: percentage (%) and square (²)
  function parsePostfix() {
    let node = parsePrimary();
    let appliedPercent = false;

    while (peek() && (peek().type === 'PERCENT' || peek().type === 'SQUARE')) {
      const token = consume();
      if (token.type === 'PERCENT') {
        node = { value: node.value / 100, isSimplePercent: true };
        appliedPercent = true;
      } else if (token.type === 'SQUARE') {
        node = { value: node.value * node.value, isSimplePercent: false };
        appliedPercent = false;
      }
    }

    // Preserve percentage flag only when '%' was the final postfix on a single term
    return { value: node.value, isSimplePercent: appliedPercent };
  }

  // Primary units: numbers, square root, and bracketed sub-expressions
  function parsePrimary() {
    const token = peek();
    if (!token) {
      throw new CalcError('Invalid expression');
    }

    if (token.type === 'NUMBER') {
      consume();
      return { value: token.value, isSimplePercent: false };
    }

    if (token.type === 'SQRT') {
      consume();
      const operand = parseUnary();
      if (operand.value < 0) {
        throw new CalcError('Invalid root (negative number)');
      }
      return { value: Math.sqrt(operand.value), isSimplePercent: false };
    }

    if (token.type === 'LPAREN') {
      consume();
      if (peek() && peek().type === 'RPAREN') {
        throw new CalcError('Invalid expression');
      }
      const inner = parseAddSub();
      if (!peek() || peek().type !== 'RPAREN') {
        throw new CalcError('Unmatched bracket');
      }
      consume();
      return { value: inner.value, isSimplePercent: false };
    }

    throw new CalcError('Invalid expression');
  }

  const finalNode = parseAddSub();

  // Make sure every single token was consumed cleanly
  if (pos < tokens.length) {
    throw new CalcError('Invalid expression');
  }

  if (!Number.isFinite(finalNode.value)) {
    throw new CalcError('Result out of range');
  }

  return normalizeNumber(finalNode.value);
}

/**
 * Fix IEEE-754 floating-point quirks like 0.1 + 0.2 = 0.30000000000000004.
 */
function normalizeNumber(num) {
  if (Object.is(num, -0) || Math.abs(num) < 1e-15) {
    return 0;
  }
  return parseFloat(Number(num).toPrecision(14));
}

/* --------------------------------------------------------------------------
   4. Formatting & Display Helpers
   -------------------------------------------------------------------------- */

function isDigit(ch) {
  return ch >= '0' && ch <= '9';
}

/**
 * Convert internal expression characters into clean math symbols for display.
 */
function formatExpressionForDisplay(expr) {
  // Temporarily protect scientific notation signs (e.g., 1.5e+12 or 1.5e-8)
  const placeholders = [];
  const protectedExpr = expr.replace(/(\d)(e[+-]\d+)/gi, (match, digit, exp) => {
    const token = `__SCI${placeholders.length}__`;
    placeholders.push(digit + exp);
    return token;
  });

  // Replace '-' before adding spaces around other operators so unary minus
  // stays attached to its number (e.g., "5*-2" -> "5 × −2", "5--2" -> "5 − −2")
  const withMinus = protectedExpr.replace(/-/g, (match, offset, full) => {
    const prev = full[offset - 1];
    if (offset === 0 || prev === '(' || BINARY_OPERATORS.includes(prev)) {
      return '−';
    }
    return ' − ';
  });

  const formatted = withMinus
    .replace(/\*/g, ' × ')
    .replace(/\//g, ' ÷ ')
    .replace(/\+/g, ' + ')
    .replace(/\s{2,}/g, ' ')
    .trim();

  return formatted.replace(/__SCI(\d+)__/g, (_, index) => placeholders[Number(index)]);
}

/**
 * Format a numeric value with thousand-separator commas or scientific notation.
 */
function formatResult(num) {
  const clean = normalizeNumber(num);
  if (!Number.isFinite(clean)) {
    return 'Error';
  }

  const abs = Math.abs(clean);
  if (abs >= 1e12 || (abs > 0 && abs < 1e-7)) {
    return clean.toExponential(6).replace(/\.?0+e/, 'e');
  }

  const str = String(clean);
  const [intPart, decPart] = str.split('.');
  const formattedInt = Number(intPart).toLocaleString('en-US');
  return decPart !== undefined ? `${formattedInt}.${decPart}` : formattedInt;
}

/**
 * Get the current number segment at the very end of the expression.
 */
function getCurrentNumberSegment(expr) {
  let i = expr.length - 1;
  while (i >= 0 && (isDigit(expr[i]) || expr[i] === '.')) {
    i--;
  }
  return expr.slice(i + 1);
}

/**
 * Check if a string is a plain single number (no operators or functions).
 */
function isPlainNumber(expr) {
  return /^-?(\d+\.?\d*|\.\d+)(e[+-]?\d+)?$/i.test(expr);
}

/**
 * Adjust the main display font size smoothly as the expression gets longer.
 */
function updateDisplayFontSize(text) {
  mainDisplayEl.classList.remove('size-medium', 'size-small');
  if (text.length > 18) {
    mainDisplayEl.classList.add('size-small');
  } else if (text.length > 11) {
    mainDisplayEl.classList.add('size-medium');
  }
}

/**
 * Update all display elements from the current state.
 */
function renderDisplay(animatePop = false) {
  previousExpressionEl.textContent = state.previousText;
  displayArea.classList.toggle('has-error', state.hasError);
  mainDisplayEl.classList.toggle('is-error', state.hasError);

  if (state.hasError) {
    mainDisplayEl.textContent = state.errorMessage;
    livePreviewEl.textContent = '';
    livePreviewEl.classList.remove('is-warning');
    return;
  }

  const shownText = state.expression
    ? formatExpressionForDisplay(state.expression)
    : '0';

  mainDisplayEl.textContent = shownText;
  updateDisplayFontSize(shownText);

  if (animatePop) {
    mainDisplayEl.classList.remove('pop');
    // Force a reflow so the animation replays cleanly every time
    void mainDisplayEl.offsetWidth;
    mainDisplayEl.classList.add('pop');
  }

  // Keep the right-most characters visible as the user types long expressions
  mainExpressionWrap.scrollLeft = mainExpressionWrap.scrollWidth;

  renderLivePreview();
}

/**
 * Show a live result preview beneath the expression whenever it is valid.
 */
function renderLivePreview() {
  livePreviewEl.classList.remove('is-warning');

  if (!state.expression || state.justEvaluated || isPlainNumber(state.expression)) {
    livePreviewEl.textContent = '';
    return;
  }

  try {
    const previewValue = evaluateExpression(state.expression);
    livePreviewEl.textContent = `= ${formatResult(previewValue)}`;
  } catch (err) {
    // Only surface division-by-zero / negative-root hints while still typing
    if (err instanceof CalcError && (err.message === 'Cannot divide by zero' || err.message === 'Invalid root (negative number)')) {
      livePreviewEl.textContent = err.message;
      livePreviewEl.classList.add('is-warning');
    } else {
      livePreviewEl.textContent = '';
    }
  }
}

/* --------------------------------------------------------------------------
   5. Input Handlers
   -------------------------------------------------------------------------- */

function clearErrorState() {
  if (state.hasError) {
    state.hasError = false;
    state.errorMessage = '';
    state.expression = '';
  }
}

function handleNumber(digit) {
  clearErrorState();

  if (state.justEvaluated) {
    state.expression = digit;
    state.previousText = '';
    state.justEvaluated = false;
    renderDisplay();
    return;
  }

  // Avoid ugly leading zeros like "05"
  const currentNum = getCurrentNumberSegment(state.expression);
  if (currentNum === '0' && !state.expression.endsWith('0.')) {
    state.expression = state.expression.slice(0, -1) + digit;
  } else {
    state.expression += digit;
  }

  renderDisplay();
}

function handleDecimal() {
  clearErrorState();

  if (state.justEvaluated) {
    state.expression = '0.';
    state.previousText = '';
    state.justEvaluated = false;
    renderDisplay();
    return;
  }

  const currentNum = getCurrentNumberSegment(state.expression);
  // Prevent multiple decimal points in the same number or inside scientific notation
  if (currentNum.includes('.') || /[eE][+-]?\d*$/.test(state.expression)) {
    return;
  }

  const lastChar = state.expression.slice(-1);
  if (!state.expression || BINARY_OPERATORS.includes(lastChar) || lastChar === '(') {
    state.expression += '0.';
  } else if (lastChar === ')' || lastChar === '%' || lastChar === '²') {
    state.expression += '*0.';
  } else {
    state.expression += '.';
  }

  renderDisplay();
}

function handleOperator(op) {
  clearErrorState();

  if (state.justEvaluated) {
    state.justEvaluated = false;
    state.previousText = '';
  }

  const expr = state.expression;
  const lastChar = expr.slice(-1);

  // Starting an empty expression: allow unary minus only
  if (!expr) {
    if (op === '-') {
      state.expression = '-';
      renderDisplay();
    }
    return;
  }

  // After "(", allow unary minus or plus
  if (lastChar === '(') {
    if (op === '-' || op === '+') {
      state.expression += op;
      renderDisplay();
    }
    return;
  }

  // Allow negative numbers after '*' or '/' (e.g., 5 × -2)
  if (op === '-' && (lastChar === '*' || lastChar === '/')) {
    state.expression += '-';
    renderDisplay();
    return;
  }

  // If user hits a different binary operator right after one, replace it
  if (BINARY_OPERATORS.includes(lastChar)) {
    const secondLast = expr.slice(-2, -1);
    if (lastChar === '-' && (secondLast === '*' || secondLast === '/' || secondLast === '(' || expr.length === 1)) {
      if (op !== '-' && secondLast && secondLast !== '(') {
        state.expression = expr.slice(0, -2) + op;
        renderDisplay();
      }
      return;
    }
    state.expression = expr.slice(0, -1) + op;
    renderDisplay();
    return;
  }

  state.expression += op;
  renderDisplay();
}

function handleBracket(bracket) {
  clearErrorState();

  if (bracket === '(') {
    if (state.justEvaluated) {
      state.expression = '(';
      state.previousText = '';
      state.justEvaluated = false;
    } else {
      state.expression += '(';
    }
    renderDisplay();
    return;
  }

  // Closing bracket ')' only allowed when there is an unmatched '('
  const unclosed = countUnclosedBrackets(state.expression);
  const lastChar = state.expression.slice(-1);
  if (unclosed === 0 || !lastChar || lastChar === '(' || BINARY_OPERATORS.includes(lastChar)) {
    return;
  }

  state.expression += ')';
  state.justEvaluated = false;
  renderDisplay();
}

function handlePercent() {
  clearErrorState();
  const lastChar = state.expression.slice(-1);

  if (!state.expression || lastChar === '(' || BINARY_OPERATORS.includes(lastChar)) {
    return;
  }

  state.justEvaluated = false;
  state.expression += '%';
  renderDisplay();
}

function handleSquare() {
  clearErrorState();
  const lastChar = state.expression.slice(-1);

  if (!state.expression || lastChar === '(' || BINARY_OPERATORS.includes(lastChar)) {
    return;
  }

  // Wrap negative single results in parentheses so (-5)² = 25 instead of -25
  if (state.justEvaluated && state.expression.startsWith('-') && isPlainNumber(state.expression)) {
    state.expression = `(${state.expression})²`;
  } else {
    state.expression += '²';
  }

  state.justEvaluated = false;
  renderDisplay();
}

function handleSqrt() {
  clearErrorState();

  // If a result was just calculated, wrap it as √(result) immediately
  if (state.justEvaluated && state.expression) {
    state.expression = `√(${state.expression})`;
    state.justEvaluated = false;
    renderDisplay();
    return;
  }

  // Avoid inserting √( in front of a lone initial "0"
  if (state.expression === '0') {
    state.expression = '√(';
  } else {
    state.expression += '√(';
  }

  renderDisplay();
}

function handleDelete() {
  if (state.hasError) {
    handleClear();
    return;
  }

  if (state.justEvaluated) {
    state.previousText = '';
    state.justEvaluated = false;
  }

  if (!state.expression) {
    return;
  }

  // Remove "√(" together in one backspace tap
  if (state.expression.endsWith('√(')) {
    state.expression = state.expression.slice(0, -2);
  } else {
    state.expression = state.expression.slice(0, -1);
  }

  renderDisplay();
}

function handleClear() {
  state.expression = '';
  state.previousText = '';
  state.lastResult = null;
  state.justEvaluated = false;
  state.hasError = false;
  state.errorMessage = '';
  renderDisplay();
}

function handleEquals() {
  if (state.hasError || !state.expression) {
    return;
  }

  const unclosed = countUnclosedBrackets(state.expression);
  const completedExpr = state.expression + ')'.repeat(unclosed);

  try {
    const result = evaluateExpression(completedExpr);
    const displayExpr = formatExpressionForDisplay(completedExpr);
    const formattedResult = formatResult(result);

    state.previousText = `${displayExpr} =`;
    state.lastResult = String(result);
    state.expression = String(result);
    state.justEvaluated = true;
    state.hasError = false;
    state.errorMessage = '';

    // Avoid cluttering history when pressing '=' repeatedly on a single number
    if (!isPlainNumber(completedExpr)) {
      addHistoryItem(completedExpr, displayExpr, String(result), formattedResult);
    }

    renderDisplay(true);
  } catch (err) {
    state.hasError = true;
    state.errorMessage = err instanceof CalcError ? err.message : 'Invalid expression';
    state.justEvaluated = false;
    renderDisplay();
  }
}

/* --------------------------------------------------------------------------
   6. Calculation History Manager (Persisted in localStorage)
   -------------------------------------------------------------------------- */

function loadHistory() {
  try {
    const raw = localStorage.getItem(STORAGE_KEY);
    if (!raw) return [];
    const parsed = JSON.parse(raw);
    return Array.isArray(parsed) ? parsed : [];
  } catch {
    return [];
  }
}

function saveHistory() {
  try {
    localStorage.setItem(STORAGE_KEY, JSON.stringify(state.history));
  } catch {
    // Ignore storage quota or private-mode errors gracefully
  }
}

function addHistoryItem(expression, displayExpr, result, formattedResult) {
  const entry = {
    id: `${Date.now()}-${Math.random().toString(36).slice(2, 7)}`,
    expression,
    displayExpr,
    result,
    formattedResult,
    timestamp: new Date().toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' })
  };

  state.history.unshift(entry);
  if (state.history.length > MAX_HISTORY_ITEMS) {
    state.history.length = MAX_HISTORY_ITEMS;
  }

  saveHistory();
  renderHistory();
}

function deleteHistoryItem(id) {
  state.history = state.history.filter((item) => item.id !== id);
  saveHistory();
  renderHistory();
}

function clearAllHistory() {
  state.history = [];
  saveHistory();
  renderHistory();
  showToast('History cleared');
}

function renderHistory() {
  historyListEl.innerHTML = '';
  const hasItems = state.history.length > 0;

  historyEmptyEl.hidden = hasItems;
  clearHistoryBtn.disabled = !hasItems;
  historyCountEl.textContent = String(state.history.length);

  if (!hasItems) {
    return;
  }

  const fragment = document.createDocumentFragment();

  state.history.forEach((item) => {
    const li = document.createElement('li');
    li.className = 'history-item';
    li.tabIndex = 0;
    li.title = 'Click to use result';

    const exprDiv = document.createElement('div');
    exprDiv.className = 'history-item-expr';
    exprDiv.textContent = `${item.displayExpr} =`;

    const resultDiv = document.createElement('div');
    resultDiv.className = 'history-item-result';
    resultDiv.textContent = item.formattedResult;

    const footerDiv = document.createElement('div');
    footerDiv.className = 'history-item-footer';

    const timeSpan = document.createElement('span');
    timeSpan.className = 'history-time';
    timeSpan.textContent = item.timestamp || '';

    const actionsDiv = document.createElement('div');
    actionsDiv.className = 'history-item-actions';

    const editBtn = document.createElement('button');
    editBtn.type = 'button';
    editBtn.className = 'history-action-btn';
    editBtn.textContent = 'Edit';
    editBtn.setAttribute('aria-label', `Reuse expression ${item.displayExpr}`);
    editBtn.addEventListener('click', (e) => {
      e.stopPropagation();
      loadExpressionFromHistory(item.expression);
    });

    const removeBtn = document.createElement('button');
    removeBtn.type = 'button';
    removeBtn.className = 'history-action-btn delete';
    removeBtn.innerHTML = '&times;';
    removeBtn.setAttribute('aria-label', `Delete history entry ${item.displayExpr}`);
    removeBtn.addEventListener('click', (e) => {
      e.stopPropagation();
      deleteHistoryItem(item.id);
    });

    actionsDiv.append(editBtn, removeBtn);
    footerDiv.append(timeSpan, actionsDiv);
    li.append(exprDiv, resultDiv, footerDiv);

    // Clicking the card loads its result into the calculator
    const loadResult = () => {
      clearErrorState();
      state.expression = item.result;
      state.previousText = `${item.displayExpr} =`;
      state.justEvaluated = true;
      renderDisplay(true);
      showToast('Result loaded');
    };

    li.addEventListener('click', loadResult);
    li.addEventListener('keydown', (e) => {
      if (e.key === 'Enter' || e.key === ' ') {
        e.preventDefault();
        loadResult();
      }
    });

    fragment.appendChild(li);
  });

  historyListEl.appendChild(fragment);
}

function loadExpressionFromHistory(expression) {
  clearErrorState();
  state.expression = expression;
  state.previousText = '';
  state.justEvaluated = false;
  renderDisplay();
  showToast('Expression loaded');
}

/* --------------------------------------------------------------------------
   7. Tactile Feedback, Copy & UI Utilities
   -------------------------------------------------------------------------- */

function spawnRipple(button, clientX, clientY) {
  const rect = button.getBoundingClientRect();
  const size = Math.max(rect.width, rect.height);
  const ripple = document.createElement('span');
  ripple.className = 'ripple';
  ripple.style.width = `${size}px`;
  ripple.style.height = `${size}px`;

  if (typeof clientX === 'number' && typeof clientY === 'number') {
    ripple.style.left = `${clientX - rect.left - size / 2}px`;
    ripple.style.top = `${clientY - rect.top - size / 2}px`;
  } else {
    // Centered ripple when triggered from keyboard
    ripple.style.left = `${(rect.width - size) / 2}px`;
    ripple.style.top = `${(rect.height - size) / 2}px`;
  }

  button.appendChild(ripple);
  ripple.addEventListener('animationend', () => ripple.remove(), { once: true });
}

function flashButtonForKey(dataKey) {
  const selector = `button[data-key="${CSS.escape(dataKey)}"]`;
  const btn = keypadEl.querySelector(selector);
  if (!btn) return;

  btn.classList.add('is-pressed');
  spawnRipple(btn);
  setTimeout(() => btn.classList.remove('is-pressed'), 140);
}

function showToast(message) {
  toastEl.textContent = message;
  toastEl.classList.add('is-visible');
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => toastEl.classList.remove('is-visible'), 1700);
}

function copyCurrentValue() {
  if (state.hasError) {
    return;
  }

  const textToCopy = state.expression
    ? (state.justEvaluated && isPlainNumber(state.expression)
        ? formatResult(Number(state.expression))
        : formatExpressionForDisplay(state.expression))
    : '0';

  if (navigator.clipboard && window.isSecureContext) {
    navigator.clipboard.writeText(textToCopy)
      .then(() => showToast(`Copied: ${textToCopy}`))
      .catch(() => fallbackCopy(textToCopy));
  } else {
    fallbackCopy(textToCopy);
  }
}

function fallbackCopy(text) {
  try {
    const temp = document.createElement('textarea');
    temp.value = text;
    temp.style.position = 'fixed';
    temp.style.opacity = '0';
    document.body.appendChild(temp);
    temp.select();
    document.execCommand('copy');
    temp.remove();
    showToast(`Copied: ${text}`);
  } catch {
    showToast('Unable to copy');
  }
}

function toggleShortcuts(forceState) {
  const shouldOpen = typeof forceState === 'boolean' ? forceState : shortcutsPopover.hidden;
  shortcutsPopover.hidden = !shouldOpen;
  shortcutsToggleBtn.setAttribute('aria-expanded', String(shouldOpen));
}

function toggleMobileHistory() {
  const isOpen = historyPanel.classList.toggle('is-open');
  historyToggleBtn.setAttribute('aria-expanded', String(isOpen));
}

/* --------------------------------------------------------------------------
   8. Event Listeners (Buttons & Keyboard)
   -------------------------------------------------------------------------- */

function dispatchAction(action, value) {
  switch (action) {
    case 'number':
      handleNumber(value);
      break;
    case 'decimal':
      handleDecimal();
      break;
    case 'operator':
      handleOperator(value);
      break;
    case 'bracket':
      handleBracket(value);
      break;
    case 'percent':
      handlePercent();
      break;
    case 'sqrt':
      handleSqrt();
      break;
    case 'square':
      handleSquare();
      break;
    case 'delete':
      handleDelete();
      break;
    case 'clear':
      handleClear();
      break;
    case 'equals':
      handleEquals();
      break;
  }
}

// Button click delegation on the keypad
keypadEl.addEventListener('click', (event) => {
  const button = event.target.closest('button[data-action]');
  if (!button) return;

  spawnRipple(button, event.clientX, event.clientY);
  dispatchAction(button.dataset.action, button.dataset.value);
});

// Copy button
copyBtn.addEventListener('click', copyCurrentValue);

// History controls
clearHistoryBtn.addEventListener('click', clearAllHistory);
historyToggleBtn.addEventListener('click', toggleMobileHistory);

// Keyboard shortcuts popover controls
shortcutsToggleBtn.addEventListener('click', () => toggleShortcuts());
shortcutsCloseBtn.addEventListener('click', () => toggleShortcuts(false));

// Full keyboard support
document.addEventListener('keydown', (event) => {
  // Ignore browser/system shortcuts (Ctrl+C, Ctrl+R, Alt+..., etc.)
  if (event.ctrlKey || event.metaKey || event.altKey) {
    return;
  }

  // Allow native Enter/Space activation when a history card or toolbar button is focused
  const activeTag = document.activeElement ? document.activeElement.tagName : '';
  const isInteractiveFocus =
    activeTag === 'LI' ||
    (activeTag === 'BUTTON' && !keypadEl.contains(document.activeElement));
  if (isInteractiveFocus && (event.key === 'Enter' || event.key === ' ')) {
    return;
  }

  const key = event.key;

  if (key >= '0' && key <= '9') {
    event.preventDefault();
    flashButtonForKey(key);
    handleNumber(key);
  } else if (key === '.') {
    event.preventDefault();
    flashButtonForKey('.');
    handleDecimal();
  } else if (BINARY_OPERATORS.includes(key)) {
    event.preventDefault();
    flashButtonForKey(key);
    handleOperator(key);
  } else if (key === '(' || key === ')') {
    event.preventDefault();
    flashButtonForKey(key);
    handleBracket(key);
  } else if (key === '%') {
    event.preventDefault();
    flashButtonForKey('%');
    handlePercent();
  } else if (key === 'r' || key === 'R') {
    event.preventDefault();
    flashButtonForKey('r');
    handleSqrt();
  } else if (key === 's' || key === 'S' || key === '^') {
    event.preventDefault();
    flashButtonForKey('s');
    handleSquare();
  } else if (key === 'Enter' || key === '=') {
    event.preventDefault();
    flashButtonForKey('Enter');
    handleEquals();
  } else if (key === 'Backspace') {
    event.preventDefault();
    flashButtonForKey('Backspace');
    handleDelete();
  } else if (key === 'Escape' || key === 'Delete') {
    event.preventDefault();
    if (!shortcutsPopover.hidden && key === 'Escape') {
      toggleShortcuts(false);
      return;
    }
    flashButtonForKey('Escape');
    handleClear();
  } else if (key === '?') {
    event.preventDefault();
    toggleShortcuts();
  }
});

/* --------------------------------------------------------------------------
   9. Initialize App
   -------------------------------------------------------------------------- */
renderDisplay();
renderHistory();
