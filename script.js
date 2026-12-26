'use strict';

/* ==========================================================================
   SmartCalc fx-991EX — Casio ClassWiz-Inspired Scientific Engine
   Pure vanilla JavaScript (NO frameworks, NO external libraries, NO eval()).
   ========================================================================== */

/* --------------------------------------------------------------------------
   1. Constants & DOM References
   -------------------------------------------------------------------------- */
const STORAGE_KEY = 'smartcalc_history_v1'; // Preserves all existing saved history
const MEMORY_STORAGE_KEY = 'smartcalc_memory_v1';
const SETTINGS_STORAGE_KEY = 'smartcalc_settings_v1';
const MAX_HISTORY_ITEMS = 50;
const THEMES = ['cyber', 'titanium', 'amber'];

const BINARY_OPERATORS = ['+', '-', '*', '/'];
const POWER_OPERATORS = ['^'];
const COMBINATORIC_OPERATORS = ['C', 'P']; // nCr and nPr

const GOLDEN_RATIO = (1 + Math.sqrt(5)) / 2;
const TAU = 2 * Math.PI;

// Ordered longest-first so cursor movement & Backspace delete whole tokens cleanly
const ATOMIC_TOKENS = [
  'round(', 'asin(', 'acos(', 'atan(', 'sinh(', 'cosh(', 'tanh(',
  'log2(', 'abs(', 'sin(', 'cos(', 'tan(', 'log(', 'ln(',
  '10^(', 'e^(', 'mod', 'Ans', 'Ran', '√(', '∛('
];

// Calculator shell & LCD elements
const calculatorEl = document.querySelector('.calculator');
const displayArea = document.getElementById('displayArea');
const lcdSweepEl = document.getElementById('lcdSweep');
const dpadEl = document.getElementById('dpad');
const themeToggleBtn = document.getElementById('themeToggleBtn');
const previousExpressionEl = document.getElementById('previousExpression');
const mainExpressionWrap = document.getElementById('mainExpressionWrap');
const mainDisplayEl = document.getElementById('mainDisplay');
const livePreviewEl = document.getElementById('livePreview');
const resultDisplayEl = document.getElementById('resultDisplay');
const keypadEl = document.getElementById('keypad');
const copyBtn = document.getElementById('copyBtn');

// Status bar indicators
const shiftIndicator = document.getElementById('shiftIndicator');
const alphaIndicator = document.getElementById('alphaIndicator');
const memIndicator = document.getElementById('memIndicator');
const angleIndicator = document.getElementById('angleIndicator');
const formatIndicator = document.getElementById('formatIndicator');
const sdIndicator = document.getElementById('sdIndicator');

// Modifier & Mode controls
const shiftBtn = document.getElementById('shiftBtn');
const alphaBtn = document.getElementById('alphaBtn');
const modeBtn = document.getElementById('modeBtn');
const modeMenu = document.getElementById('modeMenu');

// History panel elements
const historyPanel = document.getElementById('historyPanel');
const historyToggleBtn = document.getElementById('historyToggleBtn');
const historyListEl = document.getElementById('historyList');
const historyEmptyEl = document.getElementById('historyEmpty');
const historyCountEl = document.getElementById('historyCount');
const clearHistoryBtn = document.getElementById('clearHistoryBtn');

// Shortcuts popover & toast
const shortcutsToggleBtn = document.getElementById('shortcutsToggleBtn');
const shortcutsPopover = document.getElementById('shortcutsPopover');
const shortcutsCloseBtn = document.getElementById('shortcutsCloseBtn');
const toastEl = document.getElementById('toast');

/* --------------------------------------------------------------------------
   2. Application State
   -------------------------------------------------------------------------- */
const savedSettings = loadSettings();

const state = {
  expression: '',                 // Internal math expression
  cursorPos: 0,                   // Current edit cursor offset inside expression
  previousText: '',               // Top LCD line showing evaluated expression
  lastResult: null,               // Numeric result of the latest "=" (number)
  lastResultStr: '',              // String form of lastResult (for Ans / continuing ops)
  justEvaluated: false,           // True immediately after "="
  hasError: false,
  errorMessage: '',

  // Casio modifier & engineering modes
  shiftActive: false,
  alphaActive: false,
  angleMode: savedSettings.angleMode || 'DEG',       // 'DEG' | 'RAD'
  displayFormat: savedSettings.displayFormat || 'NORM', // 'NORM' | 'FIX2' | 'FIX4' | 'SCI'
  theme: THEMES.includes(savedSettings.theme) ? savedSettings.theme : 'cyber',
  outputAsFraction: false,        // S⇔D toggle for result display
  memory: loadMemory(),           // Persistent M register

  // History & D-pad replay cursor (-1 means editing fresh input)
  history: loadHistory(),
  historyIndex: -1
};

let toastTimer = null;

/* --------------------------------------------------------------------------
   3. Safe Scientific Expression Parser (Tokenizer + Recursive Descent)
   --------------------------------------------------------------------------
   Operator precedence (lowest to highest):
     1. addSub     : + , -        (smart %: 100+10% = 110, 100-15% = 85)
     2. mulDiv     : * , / , mod
     3. combPerm   : nCr (C) , nPr (P)
     4. unary      : + , -        (so -3^2 = -9, (-3)^2 = 9)
     5. power      : ^            (right-associative: 2^3^2 = 512)
     6. postfix    : % , ² , ³ , !
     7. primary    : NUMBER, CONSTANT, FUNCTION(arg), (expression)
   -------------------------------------------------------------------------- */

class CalcError extends Error {
  constructor(message) {
    super(message);
    this.name = 'CalcError';
  }
}

const FUNCTION_NAMES = [
  'round', 'asin', 'acos', 'atan', 'sinh', 'cosh', 'tanh',
  'log2', 'abs', 'sin', 'cos', 'tan', 'log', 'ln'
];

function isDigit(ch) {
  return ch >= '0' && ch <= '9';
}

function isLetter(ch) {
  return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z');
}

/**
 * Convert an internal expression string into tokens.
 */
function tokenize(rawExpr) {
  const tokens = [];
  let i = 0;

  while (i < rawExpr.length) {
    const ch = rawExpr[i];

    // Skip whitespace
    if (ch === ' ' || ch === '\t') {
      i++;
      continue;
    }

    // Number literal (supports decimals and scientific notation like 2.5E-3)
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
          // Only treat 'e'/'E' as scientific notation when followed by [+-]?digit
          const next1 = rawExpr[i + 1];
          const next2 = rawExpr[i + 2];
          if (isDigit(next1)) {
            numStr += c;
            i++;
          } else if ((next1 === '+' || next1 === '-') && isDigit(next2)) {
            numStr += c + next1;
            i += 2;
          } else {
            break;
          }
        } else {
          break;
        }
      }

      if (rawExpr[i] === '.' && hasDot) {
        throw new CalcError('Syntax ERROR');
      }

      const value = Number(numStr);
      if (numStr === '.' || !Number.isFinite(value)) {
        throw new CalcError('Syntax ERROR');
      }
      tokens.push({ type: 'NUMBER', value });
      continue;
    }

    // Named constants & operators written as letters
    if (rawExpr.startsWith('Ans', i)) {
      tokens.push({ type: 'CONSTANT', value: state.lastResult !== null ? state.lastResult : 0, name: 'Ans' });
      i += 3;
      continue;
    }

    if (rawExpr.startsWith('mod', i)) {
      tokens.push({ type: 'OP', value: 'mod' });
      i += 3;
      continue;
    }

    // Named scientific functions (sin, cos, asin, log, log2, ln, abs, round, etc.)
    const matchedFunc = FUNCTION_NAMES.find((name) => {
      if (!rawExpr.startsWith(name, i)) return false;
      const after = rawExpr[i + name.length];
      return !after || !isLetter(after);
    });
    if (matchedFunc) {
      tokens.push({ type: 'FUNC', value: matchedFunc });
      i += matchedFunc.length;
      continue;
    }

    // Single-character constants, operators, brackets, postfix operators
    if (ch === 'π') {
      tokens.push({ type: 'CONSTANT', value: Math.PI, name: 'π' });
    } else if (ch === 'e') {
      tokens.push({ type: 'CONSTANT', value: Math.E, name: 'e' });
    } else if (ch === 'φ') {
      tokens.push({ type: 'CONSTANT', value: GOLDEN_RATIO, name: 'φ' });
    } else if (ch === 'τ') {
      tokens.push({ type: 'CONSTANT', value: TAU, name: 'τ' });
    } else if (ch === 'M') {
      tokens.push({ type: 'CONSTANT', value: state.memory, name: 'M' });
    } else if (BINARY_OPERATORS.includes(ch)) {
      tokens.push({ type: 'OP', value: ch });
    } else if (POWER_OPERATORS.includes(ch)) {
      tokens.push({ type: 'POWER', value: ch });
    } else if (COMBINATORIC_OPERATORS.includes(ch)) {
      tokens.push({ type: 'COMB', value: ch });
    } else if (ch === '(') {
      tokens.push({ type: 'LPAREN', value: ch });
    } else if (ch === ')') {
      tokens.push({ type: 'RPAREN', value: ch });
    } else if (ch === '%') {
      tokens.push({ type: 'PERCENT', value: ch });
    } else if (ch === '²') {
      tokens.push({ type: 'SQUARE', value: ch });
    } else if (ch === '³') {
      tokens.push({ type: 'CUBE', value: ch });
    } else if (ch === '!') {
      tokens.push({ type: 'FACTORIAL', value: ch });
    } else if (ch === '√') {
      tokens.push({ type: 'FUNC', value: 'sqrt' });
    } else if (ch === '∛') {
      tokens.push({ type: 'FUNC', value: 'cbrt' });
    } else {
      throw new CalcError('Syntax ERROR');
    }

    i++;
  }

  return insertImplicitMultiplication(tokens);
}

/**
 * Insert '*' between adjacent tokens where multiplication is implied.
 * Examples: 2π => 2*π, 2sin(30) => 2*sin(30), 2(3+4) => 2*(3+4), (2)(3) => (2)*(3)
 */
function insertImplicitMultiplication(tokens) {
  const result = [];
  const prevCanMul = new Set(['NUMBER', 'CONSTANT', 'RPAREN', 'PERCENT', 'SQUARE', 'CUBE', 'FACTORIAL']);
  const nextCanMul = new Set(['NUMBER', 'CONSTANT', 'FUNC', 'LPAREN']);

  for (let i = 0; i < tokens.length; i++) {
    const current = tokens[i];
    if (result.length > 0) {
      const prev = result[result.length - 1];
      if (prevCanMul.has(prev.type) && nextCanMul.has(current.type)) {
        result.push({ type: 'OP', value: '*' });
      }
    }
    result.push(current);
  }

  return result;
}

function countUnclosedBrackets(expr) {
  let balance = 0;
  for (const ch of expr) {
    if (ch === '(') balance++;
    else if (ch === ')' && balance > 0) balance--;
  }
  return balance;
}

/* --- Math helpers for scientific functions --- */
function toRadians(value) {
  return state.angleMode === 'DEG' ? (value * Math.PI) / 180 : value;
}

function fromRadians(value) {
  return state.angleMode === 'DEG' ? (value * 180) / Math.PI : value;
}

function factorial(n) {
  if (!Number.isInteger(n) || n < 0) {
    throw new CalcError('Math ERROR: invalid !');
  }
  if (n > 170) {
    throw new CalcError('Overflow ERROR');
  }
  let acc = 1;
  for (let i = 2; i <= n; i++) {
    acc *= i;
  }
  return acc;
}

function combination(n, r) {
  if (!Number.isInteger(n) || !Number.isInteger(r) || n < 0 || r < 0 || r > n) {
    throw new CalcError('Math ERROR: invalid nCr');
  }
  // Use symmetry C(n, r) = C(n, n - r) and iterative multiplication to prevent overflow
  const k = Math.min(r, n - r);
  let res = 1;
  for (let i = 1; i <= k; i++) {
    res = (res * (n - k + i)) / i;
  }
  if (!Number.isFinite(res)) {
    throw new CalcError('Overflow ERROR');
  }
  return Math.round(res);
}

function permutation(n, r) {
  if (!Number.isInteger(n) || !Number.isInteger(r) || n < 0 || r < 0 || r > n) {
    throw new CalcError('Math ERROR: invalid nPr');
  }
  let res = 1;
  for (let i = 0; i < r; i++) {
    res *= (n - i);
    if (!Number.isFinite(res)) {
      throw new CalcError('Overflow ERROR');
    }
  }
  return Math.round(res);
}

function applyFunction(name, x) {
  switch (name) {
    case 'sin': {
      const r = toRadians(x);
      return cleanTrigZero(Math.sin(r));
    }
    case 'cos': {
      const r = toRadians(x);
      return cleanTrigZero(Math.cos(r));
    }
    case 'tan': {
      const r = toRadians(x);
      if (Math.abs(Math.cos(r)) < 1e-14) {
        throw new CalcError('Math ERROR: undefined');
      }
      return cleanTrigZero(Math.tan(r));
    }
    case 'asin': {
      if (x < -1 || x > 1) throw new CalcError('Math ERROR: domain');
      return fromRadians(Math.asin(x));
    }
    case 'acos': {
      if (x < -1 || x > 1) throw new CalcError('Math ERROR: domain');
      return fromRadians(Math.acos(x));
    }
    case 'atan':
      return fromRadians(Math.atan(x));
    case 'sinh':
      return Math.sinh(x);
    case 'cosh':
      return Math.cosh(x);
    case 'tanh':
      return Math.tanh(x);
    case 'log':
      if (x <= 0) throw new CalcError('Math ERROR: domain');
      return Math.log10(x);
    case 'log2':
      if (x <= 0) throw new CalcError('Math ERROR: domain');
      return Math.log2(x);
    case 'ln':
      if (x <= 0) throw new CalcError('Math ERROR: domain');
      return Math.log(x);
    case 'sqrt':
      if (x < 0) throw new CalcError('Math ERROR: negative √');
      return Math.sqrt(x);
    case 'cbrt':
      return Math.cbrt(x);
    case 'abs':
      return Math.abs(x);
    case 'round':
      return Math.round(x);
    default:
      throw new CalcError('Syntax ERROR');
  }
}

function cleanTrigZero(val) {
  return Math.abs(val) < 1e-14 ? 0 : val;
}

/**
 * Fix IEEE-754 floating-point noise (e.g. 0.1 + 0.2 = 0.30000000000000004)
 * while keeping 14 significant digits of accuracy.
 */
function normalizeNumber(num) {
  if (Object.is(num, -0) || Math.abs(num) < 1e-15) {
    return 0;
  }
  return parseFloat(Number(num).toPrecision(14));
}

/**
 * Safely evaluate a scientific expression string without using eval().
 */
function evaluateExpression(rawExpr) {
  if (!rawExpr || !rawExpr.trim()) {
    throw new CalcError('Syntax ERROR');
  }

  const unclosed = countUnclosedBrackets(rawExpr);
  const completedExpr = rawExpr + ')'.repeat(unclosed);
  const tokens = tokenize(completedExpr);

  if (tokens.length === 0) {
    throw new CalcError('Syntax ERROR');
  }

  let pos = 0;

  const peek = () => tokens[pos] || null;
  const consume = () => tokens[pos++];

  // 1. Addition & Subtraction (with smart Casio percentage behavior)
  function parseAddSub() {
    let left = parseMulDiv();

    while (peek() && peek().type === 'OP' && (peek().value === '+' || peek().value === '-')) {
      const op = consume().value;
      const right = parseMulDiv();
      const rightValue = right.isSimplePercent ? left.value * right.value : right.value;
      left = {
        value: op === '+' ? left.value + rightValue : left.value - rightValue,
        isSimplePercent: false
      };
    }

    return left;
  }

  // 2. Multiplication, Division, Modulo
  function parseMulDiv() {
    let left = parseCombPerm();

    while (peek() && peek().type === 'OP' && (peek().value === '*' || peek().value === '/' || peek().value === 'mod')) {
      const op = consume().value;
      const right = parseCombPerm();

      if (op === '/') {
        if (right.value === 0) throw new CalcError('Cannot divide by zero');
        left = { value: left.value / right.value, isSimplePercent: false };
      } else if (op === 'mod') {
        if (right.value === 0) throw new CalcError('Cannot divide by zero');
        left = { value: left.value % right.value, isSimplePercent: false };
      } else {
        left = { value: left.value * right.value, isSimplePercent: false };
      }
    }

    return left;
  }

  // 3. Combinatorics: nCr (C) and nPr (P) — binds tighter than * and /
  function parseCombPerm() {
    let left = parseUnary();

    while (peek() && peek().type === 'COMB') {
      const op = consume().value;
      const right = parseUnary();
      const val = op === 'C'
        ? combination(left.value, right.value)
        : permutation(left.value, right.value);
      left = { value: val, isSimplePercent: false };
    }

    return left;
  }

  // 4. Unary plus / minus
  function parseUnary() {
    if (peek() && peek().type === 'OP' && (peek().value === '+' || peek().value === '-')) {
      const op = consume().value;
      const operand = parseUnary();
      return {
        value: op === '-' ? -operand.value : operand.value,
        isSimplePercent: false
      };
    }
    return parsePower();
  }

  // 5. Exponentiation (^) — right-associative (2^3^2 = 512)
  function parsePower() {
    const base = parsePostfix();

    if (peek() && peek().type === 'POWER') {
      consume();
      const exp = parseUnary();
      const result = Math.pow(base.value, exp.value);
      if (Number.isNaN(result)) {
        throw new CalcError('Math ERROR: domain');
      }
      if (!Number.isFinite(result)) {
        throw new CalcError('Overflow ERROR');
      }
      return { value: result, isSimplePercent: false };
    }

    return base;
  }

  // 6. Postfix operators: % , ² , ³ , !
  function parsePostfix() {
    let node = parsePrimary();
    let appliedPercent = false;

    while (peek() && ['PERCENT', 'SQUARE', 'CUBE', 'FACTORIAL'].includes(peek().type)) {
      const token = consume();
      if (token.type === 'PERCENT') {
        node = { value: node.value / 100, isSimplePercent: true };
        appliedPercent = true;
      } else if (token.type === 'SQUARE') {
        node = { value: node.value * node.value, isSimplePercent: false };
        appliedPercent = false;
      } else if (token.type === 'CUBE') {
        node = { value: node.value * node.value * node.value, isSimplePercent: false };
        appliedPercent = false;
      } else if (token.type === 'FACTORIAL') {
        node = { value: factorial(node.value), isSimplePercent: false };
        appliedPercent = false;
      }
    }

    return { value: node.value, isSimplePercent: appliedPercent };
  }

  // 7. Primary atoms: numbers, constants, functions, bracketed expressions
  function parsePrimary() {
    const token = peek();
    if (!token) {
      throw new CalcError('Syntax ERROR');
    }

    if (token.type === 'NUMBER' || token.type === 'CONSTANT') {
      consume();
      return { value: token.value, isSimplePercent: false };
    }

    if (token.type === 'FUNC') {
      const fnName = consume().value;
      // Allow both sin(30) and direct unary like √9
      const operand = peek() && peek().type === 'LPAREN' ? parsePrimary() : parseUnary();
      return { value: applyFunction(fnName, operand.value), isSimplePercent: false };
    }

    if (token.type === 'LPAREN') {
      consume();
      if (peek() && peek().type === 'RPAREN') {
        throw new CalcError('Syntax ERROR');
      }
      const inner = parseAddSub();
      if (!peek() || peek().type !== 'RPAREN') {
        throw new CalcError('Unmatched bracket');
      }
      consume();
      return { value: inner.value, isSimplePercent: false };
    }

    throw new CalcError('Syntax ERROR');
  }

  const finalNode = parseAddSub();

  if (pos < tokens.length) {
    throw new CalcError('Syntax ERROR');
  }

  if (!Number.isFinite(finalNode.value)) {
    throw new CalcError('Overflow ERROR');
  }

  return normalizeNumber(finalNode.value);
}

/* --------------------------------------------------------------------------
   4. Fraction Converter (S⇔D) & Number Formatting
   -------------------------------------------------------------------------- */

/**
 * Convert a decimal number to a clean simplified fraction using continued fractions.
 * Returns { num, den } or null if no neat fraction exists within maxDen.
 */
function toFraction(value, maxDen = 10000, tolerance = 1e-9) {
  if (!Number.isFinite(value) || Number.isInteger(value)) {
    return null;
  }

  const sign = value < 0 ? -1 : 1;
  const xAbs = Math.abs(value);

  let h1 = 1, h2 = 0;
  let k1 = 0, k2 = 1;
  let b = xAbs;

  for (let iter = 0; iter < 30; iter++) {
    const a = Math.floor(b);
    const hNext = a * h1 + h2;
    const kNext = a * k1 + k2;

    if (kNext > maxDen) break;

    h2 = h1; h1 = hNext;
    k2 = k1; k1 = kNext;

    if (Math.abs(xAbs - h1 / k1) < tolerance) {
      return { num: sign * h1, den: k1 };
    }

    const diff = b - a;
    if (diff < 1e-12) break;
    b = 1 / diff;
  }

  return null;
}

/**
 * Format a numeric result respecting displayFormat (NORM / FIX2 / FIX4 / SCI)
 * and optional fraction toggle (S⇔D).
 */
function formatResult(num, allowFraction = state.outputAsFraction) {
  const clean = normalizeNumber(num);
  if (!Number.isFinite(clean)) {
    return 'Error';
  }

  if (allowFraction) {
    const frac = toFraction(clean);
    if (frac) {
      return `${frac.num}/${frac.den}`;
    }
  }

  if (state.displayFormat === 'FIX2') {
    return clean.toFixed(2);
  }
  if (state.displayFormat === 'FIX4') {
    return clean.toFixed(4);
  }
  if (state.displayFormat === 'SCI') {
    return clean.toExponential(6).replace(/\.?0+e/, 'e');
  }

  // NORM mode: commas up to 1e12, scientific notation outside normal range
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
 * Convert an internal expression string into clean ClassWiz-style math symbols.
 */
function formatExpressionForDisplay(expr) {
  // Protect scientific notation (e.g., 2.5E-3 -> __sci0__) before operator formatting.
  // Use lowercase placeholder so C / P / E replacements never touch it.
  const sciTokens = [];
  const protectedExpr = expr.replace(/(\d)(E[+-]?\d*)/g, (_, digit, exp) => {
    const id = `__sci${sciTokens.length}__`;
    sciTokens.push(`${digit}×10^${exp.slice(1)}`);
    return id;
  });

  // Replace binary/unary '-' before inserting spaces around other operators
  const withMinus = protectedExpr.replace(/-/g, (match, offset, full) => {
    const prev = full[offset - 1];
    if (offset === 0 || prev === '(' || prev === '^' || prev === 'C' || prev === 'P' || BINARY_OPERATORS.includes(prev)) {
      return '−';
    }
    return ' − ';
  });

  const formatted = withMinus
    .replace(/asin\(/g, 'sin⁻¹(')
    .replace(/acos\(/g, 'cos⁻¹(')
    .replace(/atan\(/g, 'tan⁻¹(')
    .replace(/log2\(/g, 'log₂(')
    .replace(/abs\(/g, 'Abs(')
    .replace(/\*/g, '×')
    .replace(/mod/g, ' mod ')
    .replace(/C/g, ' nCr ')
    .replace(/P/g, ' nPr ')
    .replace(/E/g, '×10^')
    .replace(/\s{2,}/g, ' ')
    .trim();

  return formatted.replace(/__sci(\d+)__/g, (_, index) => sciTokens[Number(index)]);
}

function getCurrentNumberSegment(expr) {
  let i = expr.length - 1;
  while (i >= 0 && (isDigit(expr[i]) || expr[i] === '.')) {
    i--;
  }
  return expr.slice(i + 1);
}

function isPlainNumber(expr) {
  return /^-?(\d+\.?\d*|\.\d+)([eE][+-]?\d+)?$/.test(expr);
}

/* --------------------------------------------------------------------------
   5. LCD Rendering & Status Indicators
   -------------------------------------------------------------------------- */

function updateIndicators() {
  shiftIndicator.classList.toggle('is-active', state.shiftActive);
  alphaIndicator.classList.toggle('is-active', state.alphaActive);
  memIndicator.classList.toggle('is-active', state.memory !== 0);

  angleIndicator.textContent = state.angleMode;
  formatIndicator.textContent = state.displayFormat;

  const isFracShown = state.outputAsFraction && state.lastResult !== null && Boolean(toFraction(state.lastResult));
  sdIndicator.textContent = isFracShown ? 'FRAC' : 'DEC';
  sdIndicator.classList.toggle('is-frac', isFracShown);

  shiftBtn.classList.toggle('is-active', state.shiftActive);
  shiftBtn.setAttribute('aria-pressed', String(state.shiftActive));

  alphaBtn.classList.toggle('is-active', state.alphaActive);
  alphaBtn.setAttribute('aria-pressed', String(state.alphaActive));

  calculatorEl.classList.toggle('shift-mode', state.shiftActive);
  calculatorEl.classList.toggle('alpha-mode', state.alphaActive);

  // Highlight active mode menu option
  modeMenu.querySelectorAll('.mode-option').forEach((btn) => {
    const val = btn.dataset.modeSet;
    const selected = val === state.angleMode || val === state.displayFormat;
    btn.classList.toggle('is-selected', selected);
  });
}

function renderDisplay(animateResultPop = false) {
  updateIndicators();

  previousExpressionEl.textContent = state.previousText;
  displayArea.classList.toggle('has-error', state.hasError);
  mainDisplayEl.classList.toggle('is-error', state.hasError);

  if (state.hasError) {
    mainDisplayEl.textContent = state.errorMessage;
    livePreviewEl.textContent = '';
    livePreviewEl.classList.remove('is-warning');
    resultDisplayEl.textContent = '';
    return;
  }

  // Render expression with a blinking LCD cursor at cursorPos when editing
  if (!state.expression) {
    mainDisplayEl.innerHTML = state.justEvaluated ? '0' : '<span class="lcd-cursor"></span>0';
    mainDisplayEl.classList.remove('size-medium', 'size-small');
  } else {
    const leftRaw = state.expression.slice(0, state.cursorPos);
    const rightRaw = state.expression.slice(state.cursorPos);
    const fullText = formatExpressionForDisplay(state.expression);

    mainDisplayEl.classList.remove('size-medium', 'size-small');
    if (fullText.length > 22) mainDisplayEl.classList.add('size-small');
    else if (fullText.length > 15) mainDisplayEl.classList.add('size-medium');

    if (state.justEvaluated) {
      mainDisplayEl.textContent = fullText;
    } else {
      const leftFormatted = formatExpressionForDisplay(leftRaw);
      const rightFormatted = formatExpressionForDisplay(rightRaw);
      mainDisplayEl.innerHTML = `${escapeHtml(leftFormatted)}<span class="lcd-cursor"></span>${escapeHtml(rightFormatted)}`;
    }
  }

  mainExpressionWrap.scrollLeft = mainExpressionWrap.scrollWidth;

  // Bottom result / live preview area
  if (state.justEvaluated && state.lastResult !== null) {
    const formatted = formatResult(state.lastResult);
    resultDisplayEl.textContent = formatted;
    resultDisplayEl.classList.remove('size-medium', 'size-small');
    if (formatted.length > 16) resultDisplayEl.classList.add('size-small');
    else if (formatted.length > 11) resultDisplayEl.classList.add('size-medium');

    if (animateResultPop) {
      resultDisplayEl.classList.remove('pop');
      void resultDisplayEl.offsetWidth;
      resultDisplayEl.classList.add('pop');
    }

    livePreviewEl.textContent = '';
    livePreviewEl.classList.remove('is-warning');
  } else {
    resultDisplayEl.textContent = '';
    renderLivePreview();
  }
}

function escapeHtml(text) {
  return text
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;');
}

function renderLivePreview() {
  livePreviewEl.classList.remove('is-warning');

  if (!state.expression || isPlainNumber(state.expression)) {
    livePreviewEl.textContent = '';
    return;
  }

  try {
    const previewValue = evaluateExpression(state.expression);
    livePreviewEl.textContent = `= ${formatResult(previewValue, state.outputAsFraction)}`;
  } catch (err) {
    if (err instanceof CalcError && err.message !== 'Syntax ERROR' && err.message !== 'Unmatched bracket') {
      livePreviewEl.textContent = err.message;
      livePreviewEl.classList.add('is-warning');
    } else {
      livePreviewEl.textContent = '';
    }
  }
}

/* --------------------------------------------------------------------------
   6. Cursor & Expression Editing Helpers
   -------------------------------------------------------------------------- */

function clearModifiers() {
  state.shiftActive = false;
  state.alphaActive = false;
}

function clearErrorState() {
  if (state.hasError) {
    state.hasError = false;
    state.errorMessage = '';
    state.expression = '';
    state.cursorPos = 0;
  }
}

/**
 * Insert a text snippet at the current cursor position.
 */
function insertAtCursor(text) {
  const before = state.expression.slice(0, state.cursorPos);
  const after = state.expression.slice(state.cursorPos);
  state.expression = before + text + after;
  state.cursorPos += text.length;
  state.historyIndex = -1;
}

/**
 * Find the length of the logical token immediately before cursorPos.
 */
function getTokenLengthBefore(pos) {
  const slice = state.expression.slice(0, pos);
  for (const tok of ATOMIC_TOKENS) {
    if (slice.endsWith(tok)) {
      return tok.length;
    }
  }
  return slice.length > 0 ? 1 : 0;
}

/**
 * Find the length of the logical token immediately after cursorPos.
 */
function getTokenLengthAfter(pos) {
  const slice = state.expression.slice(pos);
  for (const tok of ATOMIC_TOKENS) {
    if (slice.startsWith(tok)) {
      return tok.length;
    }
  }
  return slice.length > 0 ? 1 : 0;
}

function moveCursorLeft() {
  clearErrorState();
  if (state.justEvaluated) {
    state.justEvaluated = false;
    state.cursorPos = state.expression.length;
  }
  const step = getTokenLengthBefore(state.cursorPos);
  state.cursorPos = Math.max(0, state.cursorPos - step);
  renderDisplay();
}

function moveCursorRight() {
  clearErrorState();
  if (state.justEvaluated) {
    state.justEvaluated = false;
    state.cursorPos = 0;
  }
  const step = getTokenLengthAfter(state.cursorPos);
  state.cursorPos = Math.min(state.expression.length, state.cursorPos + step);
  renderDisplay();
}

/* --------------------------------------------------------------------------
   7. Input Action Handlers
   -------------------------------------------------------------------------- */

function handleNumber(digit) {
  clearErrorState();

  if (state.justEvaluated) {
    state.expression = digit;
    state.cursorPos = digit.length;
    state.previousText = '';
    state.justEvaluated = false;
    state.outputAsFraction = false;
    renderDisplay();
    return;
  }

  // Avoid ugly leading zeros like "05" when typing right after a standalone "0"
  const before = state.expression.slice(0, state.cursorPos);
  const currentNum = getCurrentNumberSegment(before);
  if (currentNum === '0' && !before.endsWith('0.')) {
    state.expression = before.slice(0, -1) + digit + state.expression.slice(state.cursorPos);
  } else {
    insertAtCursor(digit);
  }

  renderDisplay();
}

function handleDecimal() {
  clearErrorState();

  if (state.justEvaluated) {
    state.expression = '0.';
    state.cursorPos = 2;
    state.previousText = '';
    state.justEvaluated = false;
    state.outputAsFraction = false;
    renderDisplay();
    return;
  }

  const before = state.expression.slice(0, state.cursorPos);
  const currentNum = getCurrentNumberSegment(before);
  if (currentNum.includes('.') || /E[+-]?\d*$/.test(before)) {
    return;
  }

  const lastChar = before.slice(-1);
  if (!before || BINARY_OPERATORS.includes(lastChar) || lastChar === '(' || lastChar === '^' || lastChar === 'C' || lastChar === 'P') {
    insertAtCursor('0.');
  } else {
    insertAtCursor('.');
  }

  renderDisplay();
}

function handleOperator(op) {
  clearErrorState();

  if (state.justEvaluated) {
    state.expression = state.lastResult !== null ? 'Ans' : '';
    state.cursorPos = state.expression.length;
    state.previousText = '';
    state.justEvaluated = false;
    state.outputAsFraction = false;
  }

  const before = state.expression.slice(0, state.cursorPos);
  const after = state.expression.slice(state.cursorPos);
  const lastChar = before.slice(-1);

  if (!before) {
    if (op === '-') {
      insertAtCursor('-');
      renderDisplay();
    }
    return;
  }

  if (lastChar === '(' || lastChar === '^') {
    if (op === '-' || op === '+') {
      insertAtCursor(op);
      renderDisplay();
    }
    return;
  }

  if (op === '-' && (lastChar === '*' || lastChar === '/' || lastChar === 'E')) {
    insertAtCursor('-');
    renderDisplay();
    return;
  }

  if (BINARY_OPERATORS.includes(lastChar)) {
    const secondLast = before.slice(-2, -1);
    if (lastChar === '-' && (secondLast === '*' || secondLast === '/' || secondLast === '(' || before.length === 1)) {
      if (op !== '-' && secondLast && secondLast !== '(') {
        state.expression = before.slice(0, -2) + op + after;
        state.cursorPos -= 1;
        renderDisplay();
      }
      return;
    }
    state.expression = before.slice(0, -1) + op + after;
    renderDisplay();
    return;
  }

  insertAtCursor(op);
  renderDisplay();
}

function handleFraction() {
  handleOperator('/');
}

function handleMod() {
  clearErrorState();
  if (state.justEvaluated) {
    state.expression = state.lastResult !== null ? 'Ans' : '';
    state.cursorPos = state.expression.length;
    state.justEvaluated = false;
  }
  const before = state.expression.slice(0, state.cursorPos);
  if (!before || before.endsWith('(')) return;
  insertAtCursor('mod');
  renderDisplay();
}

function handleBracket(bracket) {
  clearErrorState();

  if (bracket === '(') {
    if (state.justEvaluated) {
      state.expression = '(';
      state.cursorPos = 1;
      state.previousText = '';
      state.justEvaluated = false;
    } else {
      insertAtCursor('(');
    }
    renderDisplay();
    return;
  }

  const unclosed = countUnclosedBrackets(state.expression);
  const lastChar = state.expression.slice(0, state.cursorPos).slice(-1);
  if (unclosed === 0 || !lastChar || lastChar === '(' || BINARY_OPERATORS.includes(lastChar)) {
    return;
  }

  state.justEvaluated = false;
  insertAtCursor(')');
  renderDisplay();
}

function handleFunc(funcToken) {
  clearErrorState();

  if (state.justEvaluated) {
    // Allow wrapping the previous answer cleanly when pressing a function right after "="
    if (state.lastResult !== null && ['√(', '∛(', 'sin(', 'cos(', 'tan(', 'asin(', 'acos(', 'atan(', 'log(', 'log2(', 'ln(', 'abs(', 'round('].includes(funcToken)) {
      state.expression = `${funcToken}Ans)`;
      state.cursorPos = state.expression.length;
      state.previousText = '';
      state.justEvaluated = false;
      renderDisplay();
      return;
    }
    state.expression = '';
    state.cursorPos = 0;
    state.previousText = '';
    state.justEvaluated = false;
  }

  if (state.expression === '0' && state.cursorPos === 1) {
    state.expression = '';
    state.cursorPos = 0;
  }

  insertAtCursor(funcToken);
  renderDisplay();
}

function handleConstant(symbol) {
  clearErrorState();

  if (state.justEvaluated) {
    state.expression = symbol;
    state.cursorPos = symbol.length;
    state.previousText = '';
    state.justEvaluated = false;
    renderDisplay();
    return;
  }

  if (state.expression === '0' && state.cursorPos === 1) {
    state.expression = '';
    state.cursorPos = 0;
  }

  insertAtCursor(symbol);
  renderDisplay();
}

function handlePostfix(symbol) {
  clearErrorState();

  if (state.justEvaluated) {
    if (state.lastResult === null) return;
    state.expression = state.lastResult < 0 && (symbol === '²' || symbol === '³') ? '(Ans)' : 'Ans';
    state.cursorPos = state.expression.length;
    state.previousText = '';
    state.justEvaluated = false;
  }

  const lastChar = state.expression.slice(0, state.cursorPos).slice(-1);
  if (!lastChar || lastChar === '(' || BINARY_OPERATORS.includes(lastChar) || lastChar === '^') {
    return;
  }

  insertAtCursor(symbol);
  renderDisplay();
}

function handlePower() {
  clearErrorState();

  if (state.justEvaluated) {
    if (state.lastResult === null) return;
    state.expression = state.lastResult < 0 ? '(Ans)' : 'Ans';
    state.cursorPos = state.expression.length;
    state.previousText = '';
    state.justEvaluated = false;
  }

  const lastChar = state.expression.slice(0, state.cursorPos).slice(-1);
  if (!lastChar || lastChar === '(' || BINARY_OPERATORS.includes(lastChar) || lastChar === '^') {
    return;
  }

  insertAtCursor('^');
  renderDisplay();
}

function handleReciprocal() {
  clearErrorState();

  if (state.justEvaluated && state.lastResult !== null) {
    state.expression = '1/(Ans)';
    state.cursorPos = state.expression.length;
    state.previousText = '';
    state.justEvaluated = false;
    renderDisplay();
    return;
  }

  if (!state.expression || state.expression === '0') {
    state.expression = '1/(';
    state.cursorPos = 3;
  } else {
    insertAtCursor('^-1');
  }
  renderDisplay();
}

function handleCombinatoric(op) {
  clearErrorState();

  if (state.justEvaluated) {
    if (state.lastResult === null) return;
    state.expression = 'Ans';
    state.cursorPos = 3;
    state.previousText = '';
    state.justEvaluated = false;
  }

  const lastChar = state.expression.slice(0, state.cursorPos).slice(-1);
  if (!lastChar || lastChar === '(' || BINARY_OPERATORS.includes(lastChar) || COMBINATORIC_OPERATORS.includes(lastChar)) {
    return;
  }

  insertAtCursor(op);
  renderDisplay();
}

function handleExp() {
  clearErrorState();

  if (state.justEvaluated) {
    state.expression = '1E';
    state.cursorPos = 2;
    state.previousText = '';
    state.justEvaluated = false;
    renderDisplay();
    return;
  }

  const before = state.expression.slice(0, state.cursorPos);
  const lastChar = before.slice(-1);
  if (!before || BINARY_OPERATORS.includes(lastChar) || lastChar === '(') {
    insertAtCursor('1E');
  } else if (lastChar !== 'E') {
    insertAtCursor('E');
  }
  renderDisplay();
}

function handleAns() {
  if (state.lastResult === null) {
    showToast('No previous answer');
    return;
  }
  handleConstant('Ans');
}

function handleRandom() {
  const rand = Number(Math.random().toFixed(4));
  handleConstant(String(rand));
  showToast(`Ran# = ${rand}`);
}

function handleToggleSD() {
  if (state.lastResult === null) {
    showToast('Evaluate a result first');
    return;
  }

  if (!state.outputAsFraction) {
    const frac = toFraction(state.lastResult);
    if (!frac) {
      showToast('No exact fraction');
      return;
    }
    state.outputAsFraction = true;
    showToast(`Fraction: ${frac.num}/${frac.den}`);
  } else {
    state.outputAsFraction = false;
    showToast('Decimal mode');
  }

  pulseBadge(sdIndicator);
  triggerLcdSweep();
  renderDisplay();
}

/* --- Memory Register Operations (M+, M-, MR, MC) --- */
function getCurrentEvaluatableValue() {
  if (state.justEvaluated && state.lastResult !== null) {
    return state.lastResult;
  }
  if (!state.expression) {
    return 0;
  }
  return evaluateExpression(state.expression);
}

function handleMemoryAdd(sign = 1) {
  try {
    const val = getCurrentEvaluatableValue();
    state.memory = normalizeNumber(state.memory + sign * val);
    saveMemory();
    updateIndicators();
    showToast(`M = ${formatResult(state.memory, false)}`);
  } catch {
    showToast('Cannot update memory');
  }
}

function handleMemoryRecall() {
  handleConstant('M');
  showToast(`Recalled M = ${formatResult(state.memory, false)}`);
}

function handleMemoryClear() {
  state.memory = 0;
  saveMemory();
  updateIndicators();
  showToast('Memory cleared');
}

/* --- Angle, Display Modes & Themes --- */
function applyTheme(themeName) {
  const valid = THEMES.includes(themeName) ? themeName : 'cyber';
  state.theme = valid;
  if (document.documentElement && document.documentElement.setAttribute) {
    document.documentElement.setAttribute('data-theme', valid);
  }
}

function cycleTheme() {
  const idx = THEMES.indexOf(state.theme);
  const next = THEMES[(idx + 1) % THEMES.length];
  applyTheme(next);
  saveSettings();
  const label = next.charAt(0).toUpperCase() + next.slice(1);
  showToast(`Theme: ${label}`);
}

function triggerLcdSweep() {
  if (!lcdSweepEl) return;
  lcdSweepEl.classList.remove('is-active');
  void lcdSweepEl.offsetWidth;
  lcdSweepEl.classList.add('is-active');
}

function pulseBadge(el) {
  if (!el) return;
  el.classList.remove('badge-pulse');
  void el.offsetWidth;
  el.classList.add('badge-pulse');
}

function tiltDpad(direction) {
  if (!dpadEl) return;
  const cls = `tilt-${direction}`;
  dpadEl.classList.remove('tilt-up', 'tilt-down', 'tilt-left', 'tilt-right');
  void dpadEl.offsetWidth;
  dpadEl.classList.add(cls);
  setTimeout(() => dpadEl.classList.remove(cls), 160);
}

function toggleAngleMode() {
  state.angleMode = state.angleMode === 'DEG' ? 'RAD' : 'DEG';
  saveSettings();
  pulseBadge(angleIndicator);
  renderDisplay();
  showToast(`Angle mode: ${state.angleMode}`);
}

function setModeOption(option) {
  if (option === 'DEG' || option === 'RAD') {
    state.angleMode = option;
    pulseBadge(angleIndicator);
  } else {
    state.displayFormat = option;
    pulseBadge(formatIndicator);
  }
  saveSettings();
  toggleModeMenu(false);
  triggerLcdSweep();
  renderDisplay();
  showToast(`Mode set: ${option}`);
}

function toggleModeMenu(forceState) {
  const shouldOpen = typeof forceState === 'boolean' ? forceState : modeMenu.hidden;
  modeMenu.hidden = !shouldOpen;
  modeBtn.classList.toggle('is-active', shouldOpen);
  modeBtn.setAttribute('aria-expanded', String(shouldOpen));
}

function handleDelete() {
  if (state.hasError) {
    handleClear();
    return;
  }

  if (state.justEvaluated) {
    state.justEvaluated = false;
    state.previousText = '';
    state.cursorPos = state.expression.length;
  }

  if (state.cursorPos === 0 || !state.expression) {
    return;
  }

  const len = getTokenLengthBefore(state.cursorPos);
  state.expression =
    state.expression.slice(0, state.cursorPos - len) +
    state.expression.slice(state.cursorPos);
  state.cursorPos -= len;
  renderDisplay();
}

function handleClear() {
  state.expression = '';
  state.cursorPos = 0;
  state.previousText = '';
  state.justEvaluated = false;
  state.hasError = false;
  state.errorMessage = '';
  state.outputAsFraction = false;
  state.historyIndex = -1;
  clearModifiers();
  toggleModeMenu(false);
  renderDisplay();
}

function handleEquals() {
  if (state.hasError || !state.expression) {
    return;
  }

  clearModifiers();
  toggleModeMenu(false);

  const unclosed = countUnclosedBrackets(state.expression);
  const completedExpr = state.expression + ')'.repeat(unclosed);

  try {
    const result = evaluateExpression(completedExpr);
    const displayExpr = formatExpressionForDisplay(completedExpr);
    const formattedResult = formatResult(result, false);

    state.previousText = `${displayExpr} =`;
    state.lastResult = result;
    state.lastResultStr = String(result);
    state.expression = completedExpr;
    state.cursorPos = completedExpr.length;
    state.justEvaluated = true;
    state.hasError = false;
    state.errorMessage = '';
    state.outputAsFraction = false;
    state.historyIndex = -1;

    if (!isPlainNumber(completedExpr)) {
      addHistoryItem(completedExpr, displayExpr, String(result), formattedResult, state.angleMode);
    }

    triggerLcdSweep();
    renderDisplay(true);
  } catch (err) {
    state.hasError = true;
    state.errorMessage = err instanceof CalcError ? err.message : 'Syntax ERROR';
    state.justEvaluated = false;
    renderDisplay();
  }
}

/* --- Replay History via D-Pad ▲ / ▼ --- */
function replayHistoryStep(direction) {
  if (state.history.length === 0) {
    showToast('History is empty');
    return;
  }

  clearErrorState();

  if (direction === 'prev') {
    state.historyIndex = Math.min(state.history.length - 1, state.historyIndex + 1);
  } else {
    state.historyIndex = Math.max(-1, state.historyIndex - 1);
  }

  if (state.historyIndex === -1) {
    state.expression = '';
    state.cursorPos = 0;
    state.previousText = '';
    state.justEvaluated = false;
  } else {
    const entry = state.history[state.historyIndex];
    state.expression = entry.expression;
    state.cursorPos = entry.expression.length;
    state.previousText = `${entry.displayExpr} =`;
    state.justEvaluated = false;
  }

  renderDisplay();
}

/* --------------------------------------------------------------------------
   8. Persistence: History, Memory & Mode Settings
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
    // Ignore restricted/private-mode storage errors
  }
}

function loadMemory() {
  try {
    const val = Number(localStorage.getItem(MEMORY_STORAGE_KEY));
    return Number.isFinite(val) ? val : 0;
  } catch {
    return 0;
  }
}

function saveMemory() {
  try {
    localStorage.setItem(MEMORY_STORAGE_KEY, String(state.memory));
  } catch {
    // Ignore
  }
}

function loadSettings() {
  try {
    const raw = localStorage.getItem(SETTINGS_STORAGE_KEY);
    return raw ? JSON.parse(raw) : {};
  } catch {
    return {};
  }
}

function saveSettings() {
  try {
    localStorage.setItem(SETTINGS_STORAGE_KEY, JSON.stringify({
      angleMode: state.angleMode,
      displayFormat: state.displayFormat,
      theme: state.theme
    }));
  } catch {
    // Ignore
  }
}

function addHistoryItem(expression, displayExpr, result, formattedResult, angleMode) {
  const entry = {
    id: `${Date.now()}-${Math.random().toString(36).slice(2, 7)}`,
    expression,
    displayExpr,
    result,
    formattedResult,
    angleMode,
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
  state.historyIndex = -1;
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

  if (!hasItems) return;

  const fragment = document.createDocumentFragment();

  state.history.forEach((item) => {
    const li = document.createElement('li');
    li.className = 'history-item';
    li.tabIndex = 0;
    li.title = 'Click to use result';

    const topDiv = document.createElement('div');
    topDiv.className = 'history-item-top';

    const exprDiv = document.createElement('div');
    exprDiv.className = 'history-item-expr';
    exprDiv.textContent = `${item.displayExpr} =`;
    topDiv.appendChild(exprDiv);

    if (item.angleMode) {
      const modeTag = document.createElement('span');
      modeTag.className = 'history-mode-tag';
      modeTag.textContent = item.angleMode;
      topDiv.appendChild(modeTag);
    }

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
    li.append(topDiv, resultDiv, footerDiv);

    const loadResult = () => {
      clearErrorState();
      state.lastResult = Number(item.result);
      state.lastResultStr = item.result;
      state.expression = item.result;
      state.cursorPos = item.result.length;
      state.previousText = `${item.displayExpr} =`;
      state.justEvaluated = true;
      state.outputAsFraction = false;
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
  state.cursorPos = expression.length;
  state.previousText = '';
  state.justEvaluated = false;
  state.outputAsFraction = false;
  renderDisplay();
  showToast('Expression loaded');
}

/* --------------------------------------------------------------------------
   9. Tactile Feedback, Copy & UI Utilities
   -------------------------------------------------------------------------- */

function spawnRipple(button, clientX, clientY) {
  if (!button.classList.contains('btn')) return;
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
    ripple.style.left = `${(rect.width - size) / 2}px`;
    ripple.style.top = `${(rect.height - size) / 2}px`;
  }

  button.appendChild(ripple);
  ripple.addEventListener('animationend', () => ripple.remove(), { once: true });
}

function flashButtonForKey(dataKey) {
  const btn = keypadEl.querySelector(`button[data-key="${CSS.escape(dataKey)}"]`);
  if (!btn) return;
  btn.classList.add('is-pressed');
  spawnRipple(btn);
  setTimeout(() => btn.classList.remove('is-pressed'), 130);
}

function showToast(message) {
  toastEl.textContent = message;
  toastEl.classList.add('is-visible');
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => toastEl.classList.remove('is-visible'), 1700);
}

function copyCurrentValue() {
  if (state.hasError) return;

  const textToCopy = state.justEvaluated && state.lastResult !== null
    ? formatResult(state.lastResult)
    : (state.expression ? formatExpressionForDisplay(state.expression) : '0');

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
   10. Action Dispatcher & Event Listeners
   -------------------------------------------------------------------------- */

function dispatchAction(action, value) {
  switch (action) {
    case 'shift':
      state.shiftActive = !state.shiftActive;
      if (state.shiftActive) state.alphaActive = false;
      updateIndicators();
      break;
    case 'alpha':
      state.alphaActive = !state.alphaActive;
      if (state.alphaActive) state.shiftActive = false;
      updateIndicators();
      break;
    case 'mode':
      toggleModeMenu();
      break;
    case 'angle-toggle':
      toggleAngleMode();
      break;
    case 'cursor-left':
      tiltDpad('left');
      moveCursorLeft();
      break;
    case 'cursor-right':
      tiltDpad('right');
      moveCursorRight();
      break;
    case 'history-prev':
      tiltDpad('up');
      replayHistoryStep('prev');
      break;
    case 'history-next':
      tiltDpad('down');
      replayHistoryStep('next');
      break;
    case 'number':
      handleNumber(value);
      break;
    case 'decimal':
      handleDecimal();
      break;
    case 'operator':
      handleOperator(value);
      break;
    case 'fraction':
      handleFraction();
      break;
    case 'mod':
      handleMod();
      break;
    case 'bracket':
      handleBracket(value);
      break;
    case 'func':
      handleFunc(value);
      break;
    case 'const':
      handleConstant(value);
      break;
    case 'percent':
      handlePostfix('%');
      break;
    case 'square':
      handlePostfix('²');
      break;
    case 'cube':
      handlePostfix('³');
      break;
    case 'factorial':
      handlePostfix('!');
      break;
    case 'power':
      handlePower();
      break;
    case 'reciprocal':
      handleReciprocal();
      break;
    case 'comb':
      handleCombinatoric('C');
      break;
    case 'perm':
      handleCombinatoric('P');
      break;
    case 'exp':
      handleExp();
      break;
    case 'ans':
      handleAns();
      break;
    case 'rand':
      handleRandom();
      break;
    case 'toggle-sd':
      handleToggleSD();
      break;
    case 'mem-add':
      handleMemoryAdd(1);
      break;
    case 'mem-sub':
      handleMemoryAdd(-1);
      break;
    case 'mem-recall':
      handleMemoryRecall();
      break;
    case 'mem-clear':
      handleMemoryClear();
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

// Unified keypad click handler supporting SHIFT & ALPHA secondary actions
keypadEl.addEventListener('click', (event) => {
  const button = event.target.closest('button[data-action]');
  if (!button) return;

  spawnRipple(button, event.clientX, event.clientY);

  let action = button.dataset.action;
  let value = button.dataset.value;

  // Don't consume modifier when pressing SHIFT or ALPHA itself
  if (action !== 'shift' && action !== 'alpha') {
    if (state.shiftActive && button.dataset.shiftAction) {
      action = button.dataset.shiftAction;
      value = button.dataset.shiftValue;
      clearModifiers();
      updateIndicators();
    } else if (state.alphaActive && button.dataset.alphaAction) {
      action = button.dataset.alphaAction;
      value = button.dataset.alphaValue;
      clearModifiers();
      updateIndicators();
    } else if (state.shiftActive || state.alphaActive) {
      // Clear modifier gracefully if the pressed key has no alternate function
      clearModifiers();
      updateIndicators();
    }
  }

  dispatchAction(action, value);
});

// In-LCD MODE setup menu clicks
modeMenu.addEventListener('click', (event) => {
  const opt = event.target.closest('button[data-mode-set]');
  if (!opt) return;
  setModeOption(opt.dataset.modeSet);
});

// Clickable DEG/RAD badge on LCD status bar
angleIndicator.addEventListener('click', toggleAngleMode);

// Toolbar & History controls
themeToggleBtn.addEventListener('click', cycleTheme);
copyBtn.addEventListener('click', copyCurrentValue);
clearHistoryBtn.addEventListener('click', clearAllHistory);
historyToggleBtn.addEventListener('click', toggleMobileHistory);
shortcutsToggleBtn.addEventListener('click', () => toggleShortcuts());
shortcutsCloseBtn.addEventListener('click', () => toggleShortcuts(false));

// Full Keyboard Support
document.addEventListener('keydown', (event) => {
  if (event.ctrlKey || event.metaKey || event.altKey) return;

  const activeTag = document.activeElement ? document.activeElement.tagName : '';
  const isInteractiveFocus =
    activeTag === 'LI' ||
    (activeTag === 'BUTTON' && !keypadEl.contains(document.activeElement));
  if (isInteractiveFocus && (event.key === 'Enter' || event.key === ' ')) {
    return;
  }

  const key = event.key;
  const lower = key.toLowerCase();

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
  } else if (key === '^') {
    event.preventDefault();
    flashButtonForKey('^');
    handlePower();
  } else if (key === '!') {
    event.preventDefault();
    flashButtonForKey('!');
    handlePostfix('!');
  } else if (key === '(' || key === ')') {
    event.preventDefault();
    flashButtonForKey(key);
    handleBracket(key);
  } else if (key === '%') {
    event.preventDefault();
    flashButtonForKey('%');
    handlePostfix('%');
  } else if (lower === 'r') {
    event.preventDefault();
    flashButtonForKey('r');
    handleFunc('√(');
  } else if (lower === 'q') {
    event.preventDefault();
    flashButtonForKey('q');
    handleFunc('∛(');
  } else if (lower === 's') {
    event.preventDefault();
    flashButtonForKey('s');
    handlePostfix('²');
  } else if (lower === 'l') {
    event.preventDefault();
    flashButtonForKey('l');
    handleFunc('log(');
  } else if (lower === 'n') {
    event.preventDefault();
    flashButtonForKey('n');
    handleFunc('ln(');
  } else if (lower === 'p') {
    event.preventDefault();
    flashButtonForKey('p');
    handleConstant('π');
  } else if (lower === 'e') {
    event.preventDefault();
    flashButtonForKey('e');
    handleConstant('e');
  } else if (lower === 'd') {
    event.preventDefault();
    flashButtonForKey('d');
    toggleAngleMode();
  } else if (lower === 'f') {
    event.preventDefault();
    flashButtonForKey('f');
    handleToggleSD();
  } else if (key === 'ArrowLeft') {
    event.preventDefault();
    flashButtonForKey('ArrowLeft');
    moveCursorLeft();
  } else if (key === 'ArrowRight') {
    event.preventDefault();
    flashButtonForKey('ArrowRight');
    moveCursorRight();
  } else if (key === 'ArrowUp') {
    event.preventDefault();
    flashButtonForKey('ArrowUp');
    replayHistoryStep('prev');
  } else if (key === 'ArrowDown') {
    event.preventDefault();
    flashButtonForKey('ArrowDown');
    replayHistoryStep('next');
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
    if (!modeMenu.hidden && key === 'Escape') {
      toggleModeMenu(false);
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
   11. Initialize SmartCalc fx-991EX
   -------------------------------------------------------------------------- */
applyTheme(state.theme);
renderDisplay();
renderHistory();
