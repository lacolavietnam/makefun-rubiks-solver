// Rubik's Cube solver entry for make.fun rubiks-cube-solver-01.
// Kociemba two-phase search with total-length iterative deepening
// (min2phase-style): a greedy two-phase solution first, then a bounded
// search for strictly shorter solutions, on both the cube and its
// inverse, all cut off by node counts -- never by the clock -- so two
// runs on the same input write byte-identical outputs.
//
// Cubie model, facelet tables and the six basic turns follow cubejs
// 1.3.2 (MIT, Copyright (c) 2013-2017 Petri Lehtinen, Copyright (c)
// 2018 Ludovic Fernandez), the same source as the contest's checker.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
// BASIC[f]: cubie permutation/orientation of one clockwise quarter
// turn of face f (U, R, F, D, L, B). Corners URF UFL ULB UBR DFR DLF
// DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

/** Parse a 54-char facelet string into a cubie state, or null. */
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j; c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j; c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

const IDENTITY = {
  cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
};
/** Cubie product: state s followed by move/state m. */
function mul(s, m) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = s.cp[m.cp[i]]; co[i] = (s.co[m.cp[i]] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = s.ep[m.ep[i]]; eo[i] = (s.eo[m.ep[i]] + m.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
function invertCubie(c) {
  const r = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  for (let i = 0; i < 8; i++) { r.cp[c.cp[i]] = i; r.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[c.ep[i]] = i; r.eo[c.ep[i]] = c.eo[i]; }
  return r;
}
function isIdentity(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
// MC[m], m = face*3 + p (p: 0 quarter, 1 half, 2 counter-quarter).
const MC = [];
for (let f = 0; f < 6; f++) {
  let cur = IDENTITY;
  for (let p = 0; p < 3; p++) { cur = mul(cur, BASIC[f]); MC.push(cur); }
}

// ---------- coordinates ----------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function twistCoord(co) { let r = 0; for (let i = 0; i < 7; i++) r = r * 3 + co[i]; return r; }
function twistRep(coord) {
  const co = new Array(8).fill(0); let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = coord % 3; coord = (coord / 3) | 0; sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3; return co;
}
function flipCoord(eo) { let r = 0; for (let i = 0; i < 11; i++) r = r * 2 + eo[i]; return r; }
function flipRep(coord) {
  const eo = new Array(12).fill(0); let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = coord % 2; coord = (coord / 2) | 0; sum += eo[i]; }
  eo[11] = (2 - (sum % 2)) % 2; return eo;
}
function rankPerm(p) {
  let r = 0; const n = p.length;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++; r += c * FACT[n - 1 - i]; }
  return r;
}
function unrankPerm(rank, n, offset) {
  const elems = []; for (let i = 0; i < n; i++) elems.push(i + (offset || 0));
  const out = [];
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i], k = (rank / f) | 0; rank %= f; out.push(elems.splice(k, 1)[0]); }
  return out;
}
// UD-slice coordinate: which 4 of the 12 edge positions hold slice edges.
const COMBOS = [], COMBO_IDX = {};
for (let a = 0; a < 9; a++) for (let b = a + 1; b < 10; b++) for (let c = b + 1; c < 11; c++) for (let d = c + 1; d < 12; d++) {
  COMBO_IDX[a + ',' + b + ',' + c + ',' + d] = COMBOS.length; COMBOS.push([a, b, c, d]);
}
function sliceCoord(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return COMBO_IDX[pos.join(',')];
}
function sliceRepEp(coord) {
  const ep = new Array(12).fill(-1);
  COMBOS[coord].forEach((p, k) => { ep[p] = 8 + k; });
  let n = 0; for (let i = 0; i < 12; i++) if (ep[i] < 0) ep[i] = n++;
  return ep;
}
const GOAL_SLICE = COMBO_IDX['8,9,10,11'];

// ---------- move and pruning tables (generated at startup) ----------
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // phase-2 moves as MC indices
let twistMove, flipMove, sliceMove, cornMoveP2, udMoveP2, slicePermMoveP2;
let sliceFlipPrune, sliceTwistPrune, cornSlicePrune, udSlicePrune;

function bfsPrune(start, size, step, nMoves) {
  const dist = new Int16Array(size).fill(-1);
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  dist[start] = 0; queue[tail++] = start;
  while (head < tail) {
    const idx = queue[head++], d = dist[idx] + 1;
    for (let m = 0; m < nMoves; m++) {
      const n = step(idx, m);
      if (dist[n] === -1) { dist[n] = d; queue[tail++] = n; }
    }
  }
  return dist;
}

function buildTables() {
  if (twistMove) return;
  twistMove = new Uint16Array(2187 * 18);
  for (let c = 0; c < 2187; c++) {
    const co = twistRep(c);
    for (let m = 0; m < 18; m++) { const mc = MC[m], nc = []; for (let i = 0; i < 8; i++) nc.push((co[mc.cp[i]] + mc.co[i]) % 3); twistMove[c * 18 + m] = twistCoord(nc); }
  }
  flipMove = new Uint16Array(2048 * 18);
  for (let c = 0; c < 2048; c++) {
    const eo = flipRep(c);
    for (let m = 0; m < 18; m++) { const mc = MC[m], ne = []; for (let i = 0; i < 12; i++) ne.push((eo[mc.ep[i]] + mc.eo[i]) % 2); flipMove[c * 18 + m] = flipCoord(ne); }
  }
  sliceMove = new Uint16Array(495 * 18);
  for (let c = 0; c < 495; c++) {
    const ep = sliceRepEp(c);
    for (let m = 0; m < 18; m++) { const mc = MC[m], ne = []; for (let i = 0; i < 12; i++) ne.push(ep[mc.ep[i]]); sliceMove[c * 18 + m] = sliceCoord(ne); }
  }
  cornMoveP2 = new Uint16Array(40320 * 10);
  for (let c = 0; c < 40320; c++) {
    const cp = unrankPerm(c, 8, 0);
    for (let k = 0; k < 10; k++) { const mc = MC[P2[k]], np = []; for (let i = 0; i < 8; i++) np.push(cp[mc.cp[i]]); cornMoveP2[c * 10 + k] = rankPerm(np); }
  }
  udMoveP2 = new Uint16Array(40320 * 10);
  for (let c = 0; c < 40320; c++) {
    const ep = unrankPerm(c, 8, 0).concat([8, 9, 10, 11]);
    for (let k = 0; k < 10; k++) { const mc = MC[P2[k]], ne = []; for (let i = 0; i < 12; i++) ne.push(ep[mc.ep[i]]); udMoveP2[c * 10 + k] = rankPerm(ne.slice(0, 8)); }
  }
  slicePermMoveP2 = new Uint16Array(24 * 10);
  for (let c = 0; c < 24; c++) {
    const ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(unrankPerm(c, 4, 8));
    for (let k = 0; k < 10; k++) { const mc = MC[P2[k]], ne = []; for (let i = 0; i < 12; i++) ne.push(ep[mc.ep[i]]); slicePermMoveP2[c * 10 + k] = rankPerm(ne.slice(8).map((x) => x - 8)); }
  }
  sliceFlipPrune = bfsPrune(GOAL_SLICE * 2048, 495 * 2048, (idx, m) => {
    const s = (idx / 2048) | 0, f = idx - s * 2048;
    return sliceMove[s * 18 + m] * 2048 + flipMove[f * 18 + m];
  }, 18);
  sliceTwistPrune = bfsPrune(GOAL_SLICE * 2187, 495 * 2187, (idx, m) => {
    const s = (idx / 2187) | 0, t = idx - s * 2187;
    return sliceMove[s * 18 + m] * 2187 + twistMove[t * 18 + m];
  }, 18);
  cornSlicePrune = bfsPrune(0, 40320 * 24, (idx, k) => {
    const c = (idx / 24) | 0, sp = idx - c * 24;
    return cornMoveP2[c * 10 + k] * 24 + slicePermMoveP2[sp * 10 + k];
  }, 10);
  udSlicePrune = bfsPrune(0, 40320 * 24, (idx, k) => {
    const u = (idx / 24) | 0, sp = idx - u * 24;
    return udMoveP2[u * 10 + k] * 24 + slicePermMoveP2[sp * 10 + k];
  }, 10);
}

// ---------- search ----------
// All search limits are node counts, never time, so runs are
// deterministic: the same input always explores the same nodes.
let nodes = 0;
let nodeLimit = Infinity;
let aborted = false;

function phase1H(twist, flip, slice) {
  const a = sliceFlipPrune[slice * 2048 + flip];
  const b = sliceTwistPrune[slice * 2187 + twist];
  return a > b ? a : b;
}
function phase2Coords(cub) {
  return {
    corn: rankPerm(cub.cp),
    ud: rankPerm(cub.ep.slice(0, 8)),
    sp: rankPerm(cub.ep.slice(8).map((x) => x - 8)),
  };
}
function applyPath(cub, path) {
  let c = cub;
  for (const m of path) c = mul(c, MC[m]);
  return c;
}

// Phase 2: IDA* over the 10 subgroup moves. On success `p2sol` holds
// the move list. lastFace/lastAxis prune redundant turns.
const p2sol = [];
function dfs2(corn, ud, sp, remaining, lastFace, lastAxis) {
  if (corn === 0 && ud === 0 && sp === 0) return true;
  if (remaining === 0 || aborted) return false;
  if (++nodes > nodeLimit) { aborted = true; return false; }
  const a = cornSlicePrune[corn * 24 + sp];
  const b = udSlicePrune[ud * 24 + sp];
  if ((a > b ? a : b) > remaining) return false;
  for (let k = 0; k < 10; k++) {
    const m = P2[k], face = (m / 3) | 0, axis = face % 3;
    if (face === lastFace || (axis === lastAxis && face < lastFace)) continue;
    p2sol.push(m);
    if (dfs2(cornMoveP2[corn * 10 + k], udMoveP2[ud * 10 + k], slicePermMoveP2[sp * 10 + k], remaining - 1, face, axis)) return true;
    p2sol.pop();
    if (aborted) return false;
  }
  return false;
}
/** Shortest phase-2 completion of a G1 cubie state with length <= maxLen, or null. */
function solvePhase2(cub, maxLen) {
  const { corn, ud, sp } = phase2Coords(cub);
  const a = cornSlicePrune[corn * 24 + sp];
  const b = udSlicePrune[ud * 24 + sp];
  const h = a > b ? a : b;
  for (let limit = h; limit <= maxLen; limit++) {
    p2sol.length = 0;
    if (dfs2(corn, ud, sp, limit, -1, -1)) return p2sol.slice();
    if (aborted) return null;
  }
  return null;
}

// Phase 1 for the greedy solver: first G1 state whose phase-2
// completion fits maxP2 wins (prototype-style two-phase).
let greedySol = null;
function dfs1First(twist, flip, slice, remaining, path, lastFace, lastAxis, cub, maxP2) {
  const h = phase1H(twist, flip, slice);
  if (h === 0) {
    const rest = solvePhase2(applyPath(cub, path), maxP2);
    if (rest) { greedySol = path.concat(rest); return true; }
    return false;
  }
  if (remaining === 0 || h > remaining || aborted) return false;
  if (++nodes > nodeLimit) { aborted = true; return false; }
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0, axis = face % 3;
    if (face === lastFace || (axis === lastAxis && face < lastFace)) continue;
    path.push(m);
    if (dfs1First(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], remaining - 1, path, face, axis, cub, maxP2)) return true;
    path.pop();
    if (aborted) return false;
  }
  return false;
}
function greedySolve(cub) {
  if (isIdentity(cub)) return [];
  const twist = twistCoord(cub.co), flip = flipCoord(cub.eo), slice = sliceCoord(cub.ep);
  const h1 = phase1H(twist, flip, slice);
  greedySol = null;
  for (let d1 = h1; d1 <= 20 && !greedySol; d1++) {
    dfs1First(twist, flip, slice, d1, [], -1, -1, cub, 26 - d1);
  }
  return greedySol;
}

// Improvement search: enumerate phase-1 prefixes by increasing depth;
// at every G1 state try to complete within `target` total moves.
let foundSol = null;
function dfs1Enum(twist, flip, slice, remaining, path, lastFace, lastAxis, cub, target) {
  const h = phase1H(twist, flip, slice);
  if (h === 0) {
    const rest = solvePhase2(applyPath(cub, path), target - path.length);
    if (rest) { foundSol = mergeMoves(path.concat(rest)); return true; }
    return false;
  }
  if (remaining === 0 || h > remaining || aborted) return false;
  if (++nodes > nodeLimit) { aborted = true; return false; }
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0, axis = face % 3;
    if (face === lastFace || (axis === lastAxis && face < lastFace)) continue;
    path.push(m);
    if (dfs1Enum(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], remaining - 1, path, face, axis, cub, target)) return true;
    path.pop();
    if (aborted) return false;
  }
  return false;
}
function findWithin(cub, target) {
  const twist = twistCoord(cub.co), flip = flipCoord(cub.eo), slice = sliceCoord(cub.ep);
  const h1 = phase1H(twist, flip, slice);
  foundSol = null;
  for (let d1 = h1; d1 <= target && !foundSol && !aborted; d1++) {
    dfs1Enum(twist, flip, slice, d1, [], -1, -1, cub, target);
  }
  return foundSol;
}

function mergeMoves(moves) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0, p = (m % 3) + 1;
    const last = out[out.length - 1];
    if (last && ((last / 3) | 0) === f) {
      const q = ((last % 3) + 1 + p) % 4;
      out.pop();
      if (q !== 0) out.push(f * 3 + (q - 1));
    } else out.push(m);
  }
  return out;
}
function invertMoves(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i];
    out.push(((m / 3) | 0) * 3 + ((2 - (m % 3)) % 3));
  }
  return out;
}
function verify(cub, moves) {
  return isIdentity(applyPath(cub, moves));
}

const BUDGET_FWD = 1500000;
const BUDGET_INV = 1500000;

function improve(cub, budget) {
  let best = greedySolve(cub);
  if (!best) return null;
  best = mergeMoves(best);
  if (!verify(cub, best)) return null;
  nodes = 0; nodeLimit = budget; aborted = false;
  const twist = twistCoord(cub.co), flip = flipCoord(cub.eo), slice = sliceCoord(cub.ep);
  const lb = phase1H(twist, flip, slice);
  let target = best.length - 1;
  while (target >= lb && target >= 12 && !aborted) {
    const res = findWithin(cub, target);
    if (!res) break;
    if (res.length < best.length && verify(cub, res)) { best = res; target = best.length - 1; }
    else break;
  }
  nodeLimit = Infinity; aborted = false;
  return best;
}

function solveCube(cub) {
  if (isIdentity(cub)) return [];
  let best = improve(cub, BUDGET_FWD);
  const inv = improve(invertCubie(cub), BUDGET_INV);
  if (inv) {
    const cand = mergeMoves(invertMoves(inv));
    if (verify(cub, cand) && (!best || cand.length < best.length)) best = cand;
  }
  if (!best) best = greedySolve(cub);
  return best ? mergeMoves(best) : null;
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------- main ----------
buildTables();
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const cub = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  let text = '\n';
  if (cub !== null) {
    const sol = solveCube(cub);
    if (sol !== null && verify(cub, sol)) text = sol.map(moveName).join(' ') + '\n';
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), text);
}
