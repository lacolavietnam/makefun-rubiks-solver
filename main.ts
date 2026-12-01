// Rubik's Cube solver entry for make.fun rubiks-cube-solver-01 (v5).
// Kociemba two-phase search with total-length iterative deepening
// (min2phase-style), run over six configurations of the cube: the three
// choices of phase-1 axis (the cube rotated so a different axis pair is
// the U/D pair) times the cube and its inverse. A greedy two-phase
// solution first, then a bounded search for strictly shorter solutions,
// all cut off by node counts -- never by the clock -- so two runs on the
// same input write byte-identical outputs.
//
// v5 keeps v4's search core and its hard worst case, but spends the
// time v4 left unused. V4 capped every cube at 5.5M nodes (55M for the
// set, ~25 s measured) to stay structurally clear of the 60 s wall
// after v3's timeout; the budget curve showed the improvement pass is
// where the points are (5M -> 727,974 on the practice set, 6M ->
// 740,829), so v5 solves in two passes. Pass 1 is exactly v4, cube by
// cube, so every cube is guaranteed a v4-quality solution. Pass 2 then
// spends what a set-level node pool (SET_NODES) still holds on extra
// improvement for the cubes with the most headroom, shortest best
// first. The pool bounds the whole run's search however the draw
// falls: 60M nodes + ~1.5 s of table building is ~28 s on this
// machine, inside the 60 s wall with room for a slower grader.
//
// The search core keeps the cubie state in flat arrays that are updated
// in place along the DFS path (apply / undo by the inverse move), so
// the hot loops allocate nothing.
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
// Inverse move index: quarter <-> counter-quarter, half is its own inverse.
const INV_MOVE = [];
for (let m = 0; m < 18; m++) INV_MOVE.push(((m / 3) | 0) * 3 + ((5 - (m % 3)) % 3));

// ---------- whole-cube rotations (for the three phase-1 axes) ----------
// Sticker geometry in a right-handed frame (x = R, y = U, z = F). For
// each face: outward normal, and the 3D directions of increasing
// facelet column / row in the Kociemba net layout.
const FACE_NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const FACE_RIGHT = [[1, 0, 0], [0, 0, -1], [1, 0, 0], [1, 0, 0], [0, 0, 1], [-1, 0, 0]];
const FACE_DOWN = [[0, 0, 1], [0, -1, 0], [0, -1, 0], [0, 0, -1], [0, -1, 0], [0, -1, 0]];
const STICKER_POS = [], STICKER_NRM = [], STICKER_INDEX = {};
for (let f = 0; f < 6; f++) {
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    const p = [0, 1, 2].map((k) => FACE_NORMAL[f][k] + FACE_RIGHT[f][k] * (c - 1) + FACE_DOWN[f][k] * (r - 1));
    STICKER_POS.push(p); STICKER_NRM.push(FACE_NORMAL[f]);
    STICKER_INDEX[p.join(',') + '|' + FACE_NORMAL[f].join(',')] = f * 9 + r * 3 + c;
  }
}
// Rotation about the R axis (+90 deg) and about the F axis (+90 deg).
const ROT_MATS = [
  null, // identity
  (v) => [v[0], -v[2], v[1]],
  (v) => [-v[1], v[0], v[2]],
];
const ROTS = [null]; // per rotation: {perm, rename, invMoveMap}
for (let ri = 1; ri <= 2; ri++) {
  const R = ROT_MATS[ri];
  const perm = new Array(54), rename = new Array(6);
  for (let f = 0; f < 6; f++) {
    const n = R(FACE_NORMAL[f]);
    for (let g = 0; g < 6; g++) if (FACE_NORMAL[g][0] === n[0] && FACE_NORMAL[g][1] === n[1] && FACE_NORMAL[g][2] === n[2]) rename[f] = g;
  }
  for (let i = 0; i < 54; i++) {
    const p = R(STICKER_POS[i]), n = R(STICKER_NRM[i]);
    perm[i] = STICKER_INDEX[p.join(',') + '|' + n.join(',')];
  }
  // Calibrate the move map empirically: rotating the cube that a single
  // move m makes from solved gives the cube that moveMap[m] makes.
  const moveMap = new Array(18), invMoveMap = new Array(18);
  const byString = {};
  for (let m = 0; m < 18; m++) byString[toFacelets(mul(IDENTITY, MC[m]))] = m;
  for (let m = 0; m < 18; m++) {
    const s = toFacelets(mul(IDENTITY, MC[m]));
    const out = new Array(54);
    for (let i = 0; i < 54; i++) out[perm[i]] = FACES[rename[FACES.indexOf(s[i])]];
    moveMap[m] = byString[out.join('')];
    invMoveMap[moveMap[m]] = m;
  }
  ROTS.push({ perm, rename, invMoveMap });
}
function rotateFacelets(s, rot) {
  if (!rot) return s;
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[rot.perm[i]] = FACES[rot.rename[FACES.indexOf(s[i])]];
  return out.join('');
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

// ---------- fast in-place search core ----------
// The cubie state lives in four flat arrays; DFS applies a move in
// place and undoes it with the inverse move. No allocation in the loop.
const S_CP = new Int8Array(8), S_CO = new Int8Array(8), S_EP = new Int8Array(12), S_EO = new Int8Array(12);
const T_CP = new Int8Array(8), T_CO = new Int8Array(8), T_EP = new Int8Array(12), T_EO = new Int8Array(12);
function loadState(cub) {
  for (let i = 0; i < 8; i++) { S_CP[i] = cub.cp[i]; S_CO[i] = cub.co[i]; }
  for (let i = 0; i < 12; i++) { S_EP[i] = cub.ep[i]; S_EO[i] = cub.eo[i]; }
}
function applyMove(m) {
  const mc = MC[m], mcp = mc.cp, mco = mc.co, mep = mc.ep, meo = mc.eo;
  for (let i = 0; i < 8; i++) { const j = mcp[i]; T_CP[i] = S_CP[j]; T_CO[i] = (S_CO[j] + mco[i]) % 3; }
  for (let i = 0; i < 12; i++) { const j = mep[i]; T_EP[i] = S_EP[j]; T_EO[i] = (S_EO[j] + meo[i]) & 1; }
  S_CP.set(T_CP); S_CO.set(T_CO); S_EP.set(T_EP); S_EO.set(T_EO);
}
// Phase-2 coordinates of the current (G1) state, allocation-free.
function rankFirst8(a, off) {
  let r = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0; const v = a[off + i];
    for (let j = i + 1; j < 8; j++) if (a[off + j] < v) c++;
    r += c * FACT[7 - i];
  }
  return r;
}
function phase2CoordsFast() {
  const corn = rankFirst8(S_CP, 0);
  const ud = rankFirst8(S_EP, 0);
  let sp = 0;
  for (let i = 0; i < 4; i++) {
    let c = 0; const v = S_EP[8 + i] - 8;
    for (let j = i + 1; j < 4; j++) if (S_EP[8 + j] - 8 < v) c++;
    sp += c * FACT[3 - i];
  }
  return [corn, ud, sp];
}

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

// Phase 2: IDA* over the 10 subgroup moves. Children are evaluated
// in the parent and tried in increasing heuristic order. Scratch is
// kept per remaining-depth level so recursion cannot clobber it.
const p2sol = [];
const C2_K = new Int8Array(28 * 10), C2_H = new Int8Array(28 * 10);
const C2_C = new Int32Array(28 * 10), C2_U = new Int32Array(28 * 10), C2_S = new Int32Array(28 * 10);
function dfs2(corn, ud, sp, remaining, lastFace, lastAxis, hIn) {
  if (corn === 0 && ud === 0 && sp === 0) return true;
  if (remaining === 0 || aborted) return false;
  if (++nodes > nodeLimit) { aborted = true; return false; }
  if (hIn > remaining) return false;
  const base = remaining * 10;
  let nc = 0;
  for (let k = 0; k < 10; k++) {
    const m = P2[k], face = (m / 3) | 0, axis = face % 3;
    if (face === lastFace || (axis === lastAxis && face < lastFace)) continue;
    const c2 = cornMoveP2[corn * 10 + k], u2 = udMoveP2[ud * 10 + k], s2 = slicePermMoveP2[sp * 10 + k];
    const a = cornSlicePrune[c2 * 24 + s2];
    const b = udSlicePrune[u2 * 24 + s2];
    const hh = a > b ? a : b;
    if (hh > remaining - 1) continue;
    // insertion into the ordered child list
    let j = nc++;
    while (j > 0 && C2_H[base + j - 1] > hh) { C2_K[base + j] = C2_K[base + j - 1]; C2_H[base + j] = C2_H[base + j - 1]; C2_C[base + j] = C2_C[base + j - 1]; C2_U[base + j] = C2_U[base + j - 1]; C2_S[base + j] = C2_S[base + j - 1]; j--; }
    C2_K[base + j] = k; C2_H[base + j] = hh; C2_C[base + j] = c2; C2_U[base + j] = u2; C2_S[base + j] = s2;
  }
  for (let j = 0; j < nc; j++) {
    const k = C2_K[base + j];
    p2sol.push(P2[k]);
    if (dfs2(C2_C[base + j], C2_U[base + j], C2_S[base + j], remaining - 1, (P2[k] / 3) | 0, ((P2[k] / 3) | 0) % 3, C2_H[base + j])) return true;
    p2sol.pop();
    if (aborted) return false;
  }
  return false;
}
/** Shortest phase-2 completion of the current G1 state with length <= maxLen, or null. */
function solvePhase2Here(maxLen) {
  const [corn, ud, sp] = phase2CoordsFast();
  const a = cornSlicePrune[corn * 24 + sp];
  const b = udSlicePrune[ud * 24 + sp];
  const h = a > b ? a : b;
  for (let limit = h; limit <= maxLen; limit++) {
    p2sol.length = 0;
    if (dfs2(corn, ud, sp, limit, -1, -1, h)) return p2sol.slice();
    if (aborted) return null;
  }
  return null;
}

// Phase 1 DFS. Coordinates are tracked incrementally along the path;
// the cubie state is materialized only at G1 nodes (a small fraction),
// by replaying the path onto the root state.
const pathArr = new Int16Array(32);
let CUR_CUB = null;
let foundSol = null;
const C1_M = new Int8Array(32 * 18), C1_H = new Int8Array(32 * 18);
const C1_T = new Int32Array(32 * 18), C1_F = new Int32Array(32 * 18), C1_S = new Int32Array(32 * 18);
function dfs1(twist, flip, slice, remaining, depth, lastFace, lastAxis, targetHere, greedy, h) {
  if (h === 0) {
    loadState(CUR_CUB);
    for (let i = 0; i < depth; i++) applyMove(pathArr[i]);
    // Greedy mode mirrors the classic two-phase: at phase-1 depth
    // bound d1 (= depth + remaining), allow 26 - d1 phase-2 moves.
    const rest = solvePhase2Here(greedy ? 26 - depth - remaining : targetHere - depth);
    if (rest) {
      foundSol = Array.from(pathArr.subarray(0, depth)).concat(rest);
      return true;
    }
    return false;
  }
  if (remaining === 0 || h > remaining || aborted) return false;
  if (++nodes > nodeLimit) { aborted = true; return false; }
  const tb = twist * 18, fb = flip * 18, sb = slice * 18;
  const base = depth * 18;
  let nc = 0;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0, axis = face % 3;
    if (face === lastFace || (axis === lastAxis && face < lastFace)) continue;
    const nt = twistMove[tb + m], nf = flipMove[fb + m], ns = sliceMove[sb + m];
    const a = sliceFlipPrune[ns * 2048 + nf];
    const b = sliceTwistPrune[ns * 2187 + nt];
    const hh = a > b ? a : b;
    if (hh > remaining - 1) continue;
    let j = nc++;
    while (j > 0 && C1_H[base + j - 1] > hh) { C1_M[base + j] = C1_M[base + j - 1]; C1_H[base + j] = C1_H[base + j - 1]; C1_T[base + j] = C1_T[base + j - 1]; C1_F[base + j] = C1_F[base + j - 1]; C1_S[base + j] = C1_S[base + j - 1]; j--; }
    C1_M[base + j] = m; C1_H[base + j] = hh; C1_T[base + j] = nt; C1_F[base + j] = nf; C1_S[base + j] = ns;
  }
  for (let j = 0; j < nc; j++) {
    const m = C1_M[base + j];
    pathArr[depth] = m;
    if (dfs1(C1_T[base + j], C1_F[base + j], C1_S[base + j], remaining - 1, depth + 1, (m / 3) | 0, ((m / 3) | 0) % 3, targetHere, greedy, C1_H[base + j])) return true;
    if (aborted) return false;
  }
  return false;
}
function searchFirst(cub, maxTotal, greedy) {
  CUR_CUB = cub;
  const twist = twistCoord(cub.co), flip = flipCoord(cub.eo), slice = sliceCoord(cub.ep);
  const h1 = phase1H(twist, flip, slice);
  foundSol = null;
  for (let d1 = h1; d1 <= maxTotal && !foundSol && !aborted; d1++) {
    dfs1(twist, flip, slice, d1, 0, -1, -1, maxTotal, greedy, h1);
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
function applyPath(cub, path) {
  let c = cub;
  for (const m of path) c = mul(c, MC[m]);
  return c;
}
function verify(cub, moves) {
  return isIdentity(applyPath(cub, moves));
}

// ---------- per-cube solve over six configurations ----------
// Budgets are node counts. Pass 1 reproduces v4 exactly: greedy per
// configuration, then one improvement pass, all under a hard per-cube
// cap TOTAL_NODES. Pass 2 (in main) re-enters the improvement pass
// for the cubes that still have headroom, funded by the set-level
// pool: the whole run's search is bounded by SET_NODES on any draw,
// not just the ones tested, and at the ~2.3M nodes/s this core
// sustains that pool costs at most ~27 s plus ~1.5 s of table
// building -- inside the 60 s wall with room for a slower machine.
const GREEDY_NODES = 500000;    // per configuration
const IMPROVE_NODES = 5000000;  // pass-1 improvement budget per cube
const CHUNK_NODES = 833334;     // pass-1 share per configuration
const CHUNK2_NODES = 1250000;   // pass-2 share per configuration
const TOTAL_NODES = 5500000;    // pass-1 per-cube cap, both phases
const SET_NODES = 60000000;     // hard cap on the whole run's search
const PASS2_BUDGET = 5000000;   // max pass-2 budget for one cube

let setSpent = 0; // nodes spent so far in this run, all cubes/passes

// A cube's solving state: the six configurations with their greedy
// bests and phase-1 lower bounds, the overall best, and the nodes
// this cube has consumed. Kept between the two passes.
function buildState(cub, facelets) {
  const configs = [];
  for (let ri = 0; ri <= 2; ri++) {
    const rot = ROTS[ri];
    const rc = ri === 0 ? cub : fromFacelets(rotateFacelets(facelets, rot));
    if (!rc) continue;
    for (const inv of [false, true]) {
      configs.push({ cub: inv ? invertCubie(rc) : rc, rot, inv, best: null });
    }
  }
  const st = { cub, configs, best: null, spent: 0 };
  // Phase-1 lower bound per configuration: no solution of length
  // below it exists in that configuration.
  for (const cfg of configs) {
    cfg.lb = phase1H(twistCoord(cfg.cub.co), flipCoord(cfg.cub.eo), sliceCoord(cfg.cub.ep));
  }
  return st;
}
function toOriginal(cfg, sol) {
  let s = sol;
  if (cfg.inv) s = invertMoves(s);
  if (cfg.rot) s = s.map((m) => cfg.rot.invMoveMap[m]);
  return mergeMoves(s);
}

// One improvement pass over the state's configurations with the
// given node budget: best greedy first, equal shares of `chunk`,
// and the unspent share of a configuration that proves its best
// optimal rolls on to the next. Returns the nodes consumed. The
// chunk size sets where searches abort, so a pass with a different
// chunk explores a different frontier than the pass before it.
function improvePass(st, budget, chunk) {
  const order = st.configs.filter((c) => c.best).sort((a, b) => a.best.length - b.best.length);
  let carry = 0;
  let spent = 0;
  for (const cfg of order) {
    if (st.best.length <= 11 || spent >= budget) break;
    let target = Math.min(st.best.length, cfg.best.length) - 1;
    if (target < 11 || target < cfg.lb) continue;
    const share = Math.min(chunk + carry, budget - spent);
    nodes = 0; nodeLimit = share; aborted = false;
    while (target >= 11 && target >= cfg.lb && !aborted) {
      const sol = searchFirst(cfg.cub, target, false);
      if (!sol) break;
      const cand = toOriginal(cfg, mergeMoves(sol));
      if (verify(st.cub, cand) && cand.length < cfg.best.length) {
        cfg.best = cand;
        if (cand.length < st.best.length) st.best = cand;
        target = Math.min(st.best.length, cfg.best.length) - 1;
      } else break;
    }
    nodeLimit = Infinity; aborted = false;
    spent += nodes;
    carry = Math.max(0, share - nodes);
  }
  st.spent += spent;
  setSpent += spent;
  return spent;
}

// Pass 1 for one cube: v4's solve, unchanged. Greedy per
// configuration under the per-cube cap, a bounded paranoia fallback
// if no configuration answers, then the improvement pass.
function solveFirstPass(st) {
  const cub = st.cub;
  if (isIdentity(cub)) { st.best = []; return; }
  for (const cfg of st.configs) {
    if (st.spent >= TOTAL_NODES) break;
    nodes = 0; nodeLimit = Math.min(GREEDY_NODES, TOTAL_NODES - st.spent); aborted = false;
    const sol = searchFirst(cfg.cub, 20, true);
    nodeLimit = Infinity; aborted = false;
    st.spent += nodes;
    setSpent += nodes;
    if (sol) {
      const cand = toOriginal(cfg, mergeMoves(sol));
      if (verify(cub, cand)) {
        cfg.best = cand;
        if (!st.best || cand.length < st.best.length) st.best = cand;
      }
    }
  }
  if (!st.best) {
    // Paranoia fallback: greedy on the plain cube with whatever of
    // the cube's node cap remains. Bounded like everything else: an
    // unanswered instance loses only its own points, while a timeout
    // loses the whole set's.
    nodes = 0; nodeLimit = Math.max(0, TOTAL_NODES - st.spent); aborted = false;
    const sol = searchFirst(cub, 20, true);
    nodeLimit = Infinity; aborted = false;
    st.spent += nodes;
    setSpent += nodes;
    if (sol) st.best = mergeMoves(sol);
    return;
  }
  improvePass(st, Math.min(IMPROVE_NODES, TOTAL_NODES - st.spent), CHUNK_NODES);
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------- main ----------
// Pass 1 solves every cube exactly as v4 did. Pass 2 then spends
// whatever the set pool has left on extra improvement, shortest
// best first among the cubes that still have headroom (a best of 17+
// is at least the scramble length, so a shorter solution is worth
// real points and plausibly exists), before anything is written.
// Pass 2 uses a larger per-configuration share (1.25M vs 833k): a
// search that aborts at one share size never reaches the frontier a
// differently-sized share reaches, and single-cube experiments found
// cubes that only the 1.25M share cracks (and vice versa) -- the
// second pass explores ground the first pass structurally skipped,
// while never giving anything back.
buildTables();
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const states = [];
for (const id of ids) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cub = fromFacelets(facelets);
  const st = cub !== null ? buildState(cub, facelets) : null;
  if (st) solveFirstPass(st);
  states.push({ id, cub, st });
}
const headroom = states
  .filter((e) => e.st && e.st.best && e.st.best.length >= 17)
  .sort((a, b) => a.st.best.length - b.st.best.length);
// Pass 2 order: the middle band first (best 18-19), then the 20+
// cubes, then the 17s. Every cube's par is at most 16, so a best of
// 18-19 guarantees at least 2-3 moves of headroom, while its target
// length (17-18) is still shallow enough for a 5M pass to explore
// meaningfully; the 20+ cubes promise more headroom but their
// target-19 searches are an order of magnitude larger (v3's 7M
// passes left them untouched), and a best of 17 is at most 2 above
// par and often already optimal. Within a band, smallest first.
const band = (len) => (len >= 18 && len <= 19 ? 0 : len >= 20 ? 1 : 2);
headroom.sort((a, b) => band(a.st.best.length) - band(b.st.best.length) || a.st.best.length - b.st.best.length);
for (const e of headroom) {
  const left = SET_NODES - setSpent;
  if (left <= 0) break;
  improvePass(e.st, Math.min(PASS2_BUDGET, left), CHUNK2_NODES);
}
for (const e of states) {
  let text = '\n';
  if (e.cub !== null && e.st.best !== null && verify(e.cub, e.st.best)) {
    text = e.st.best.map(moveName).join(' ') + '\n';
  }
  mkdirSync(join(O, e.id), { recursive: true });
  writeFileSync(join(O, e.id, 'solution.txt'), text);
}
