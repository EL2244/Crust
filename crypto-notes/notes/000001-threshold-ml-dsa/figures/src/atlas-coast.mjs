// Coasts for the chart: a signed distance to a union of shapes, roughened by noise and cut at a level.
import { createHash } from "node:crypto";
// A value in [-1, 1) for each triple, from SHA-256.
const known = new Map();
const hash = (i, j, s) => { const key = i + " " + j + " " + s; if (!known.has(key)) known.set(key, createHash("sha256").update(key).digest().readUInt32BE(0) / 2 ** 31 - 1); return known.get(key); };
const noise = (x, y, s) => { const i = Math.floor(x), j = Math.floor(y), a = x - i, b = y - j, p = a * a * (3 - 2 * a), q = b * b * (3 - 2 * b);
  return (hash(i, j, s) * (1 - p) + hash(i + 1, j, s) * p) * (1 - q) + (hash(i, j + 1, s) * (1 - p) + hash(i + 1, j + 1, s) * p) * q; };
const rough = (x, y, w, s) => 0.6 * noise(x / w, y / w, s) + 0.3 * noise(x / w * 2.3, y / w * 2.3, s + 1) + 0.16 * noise(x / w * 5.1, y / w * 5.1, s + 2);
const chance = (i, s) => (hash(i, s, 7) + 1) / 2;
// Exact squared distance from each cell to the nearest 1: two sweeps along each row, then a search up and down each column.
function distance(src, nx, ny) {
  const g = new Float64Array(nx * ny), d = new Float64Array(nx * ny);
  for (let r = 0; r < nx * ny; r += nx) { let s = Infinity; for (let p = r; p < r + nx; p++) g[p] = s = src[p] ? 0 : s + 1;
    s = Infinity; for (let p = r + nx - 1; p >= r; p--) { s = src[p] ? 0 : s + 1; g[p] = Math.min(g[p], s) ** 2; } }
  for (let j = 0, p = 0; j < ny; j++) for (let i = 0; i < nx; i++, p++) { let b = g[p];
    for (let k = 1; k * k < b && (k <= j || j + k < ny); k++) b = Math.min(b, k <= j ? k * k + g[p - k * nx] : b, j + k < ny ? k * k + g[p + k * nx] : b); d[p] = b; }
  return d; }
function field(rects, discs, pad, step, soft) {
  const x0 = Math.min(...rects.map((r) => r[0])) - pad, y0 = Math.min(...rects.map((r) => r[1])) - pad;
  const nx = Math.ceil((Math.max(...rects.map((r) => r[2])) + pad - x0) / step) + 1, ny = Math.ceil((Math.max(...rects.map((r) => r[3])) + pad - y0) / step) + 1, M = new Uint8Array(nx * ny);
  for (const r of rects) for (let j = Math.ceil((r[1] - y0) / step - 0.01); j <= (r[3] - y0) / step + 0.01; j++) for (let i = Math.ceil((r[0] - x0) / step - 0.01); i <= (r[2] - x0) / step + 0.01; i++) M[j * nx + i] = 1;
  for (const [cx, cy, r] of discs) for (let j = Math.ceil((cy - r - y0) / step); j <= (cy + r - y0) / step; j++) for (let i = Math.ceil((cx - r - x0) / step); i <= (cx + r - x0) / step; i++) if ((x0 + i * step - cx) ** 2 + (y0 + j * step - cy) ** 2 <= r * r) M[j * nx + i] = 1;
  const out = distance(M, nx, ny), inn = distance(M.map((m) => 1 - m), nx, ny); let F = Float64Array.from(M, (m, k) => (m ? Math.sqrt(inn[k]) - 0.5 : 0.5 - Math.sqrt(out[k])) * step);
  const k = Math.round(soft / step);
  for (let rep = 0; rep < 2 && k > 0; rep++) for (const [n, m, a, b] of [[nx, ny, 1, nx], [ny, nx, nx, 1]]) { const G = new Float64Array(F.length);
    for (let r = 0; r < m; r++) for (let q = 0; q < n; q++) { let s = 0; for (let e = -k; e <= k; e++) s += F[r * b + Math.min(n - 1, Math.max(0, q + e)) * a]; G[r * b + q * a] = s / (2 * k + 1); } F = G; }
  return { F, nx, ny, x0, y0, step };
}
function thin(pts, eps) { const keep = new Uint8Array(pts.length), st = [[0, pts.length - 1]]; keep[0] = keep[pts.length - 1] = 1;
  while (st.length) { const [a, b] = st.pop(); let m = -1, best = eps; const [ax, ay] = pts[a], dx = pts[b][0] - ax, dy = pts[b][1] - ay, L = Math.hypot(dx, dy);
    for (let i = a + 1; i < b; i++) { const d = L ? Math.abs((pts[i][0] - ax) * dy - (pts[i][1] - ay) * dx) / L : Math.hypot(pts[i][0] - ax, pts[i][1] - ay); if (d > best) { best = d; m = i; } }
    if (m >= 0) { keep[m] = 1; st.push([a, m], [m, b]); } }
  return pts.filter((_, i) => keep[i]); }
function cut({ F, nx, ny, x0, y0, step }, level, amp, wave, seed) {
  const V = F.map((f, k) => { const i = k % nx, j = (k - i) / nx; return i === 0 || j === 0 || i === nx - 1 || j === ny - 1 ? -1 : f - level + amp * rough(x0 + i * step, y0 + j * step, wave, seed); });
  const next = new Map(), link = (a, b) => { (next.get(a) || next.set(a, []).get(a)).push(b); (next.get(b) || next.set(b, []).get(b)).push(a); };
  for (let j = 0; j < ny - 1; j++) for (let i = 0; i < nx - 1; i++) { const k = j * nx + i, a = V[k] > 0, b = V[k + 1] > 0, c = V[k + nx + 1] > 0, d = V[k + nx] > 0, e = [];
    if (a !== b) e.push(2 * k); if (b !== c) e.push(2 * (k + 1) + 1); if (c !== d) e.push(2 * (k + nx)); if (d !== a) e.push(2 * k + 1);
    if (e.length === 2) link(e[0], e[1]); else if (e.length === 4) { link(e[0], e[1]); link(e[2], e[3]); } }
  const at = (e) => { const k = e >> 1, i = k % nx, j = (k - i) / nx, o = e & 1 ? k + nx : k + 1, t = V[k] / (V[k] - V[o]); return e & 1 ? [x0 + i * step, y0 + (j + t) * step] : [x0 + (i + t) * step, y0 + j * step]; };
  const seen = new Set(), loops = [];
  for (const s of next.keys()) { if (seen.has(s)) continue; const loop = []; let p = -1, c = s; while (!seen.has(c)) { seen.add(c); loop.push(at(c)); const n = next.get(c), q = n[0] === p || seen.has(n[0]) ? n[1] : n[0]; p = c; c = q; } if (loop.length > 8) loops.push(loop); }
  return loops;
}
const memo = new Map();
// The outline of rectangles [left, top, right, bottom], moved inward by each of levels (outward if negative), as closed loops.
export function coast(rects, o = {}) {
  const { levels = [4], amp = 2, wave = 40, soft = 6, seed = 1, step = 2, eps = 0.4, discs = [] } = o, key = JSON.stringify([rects, o]);
  if (!memo.has(key)) { const f = field(rects, discs, Math.max(0, -Math.min(...levels)) + amp + 3 * soft + 14 + Math.max(0, ...discs.map((d) => d[2])), step, soft);
    memo.set(key, levels.map((l) => cut(f, l, amp, wave, seed).map((loop) => thin([...loop, loop[0]], eps).slice(0, -1)))); }
  return memo.get(key);
}
// A whiteout of sea ice: a rectangle with broken corners and cracked sides.
export function whiteout([l, t, r, b], k, s) { let i = 0; const c = (a, z) => k * (a + (z - a) * chance(i++, s)), m = Math.min(1, (b - t) / (60 * k)), pts = [];
  const side = (x0, y0, x1, y1, nx, ny) => { const L = Math.hypot(x1 - x0, y1 - y0), a = c(6, 15) * m, z = c(6, 15) * m, n = Math.max(1, Math.round((L - a - z) / (46 * k)));
    for (let j = 0; j <= n; j++) { const u = (a + (L - a - z) * j / n) / L, d = c(2, 5); pts.push([x0 + (x1 - x0) * u + nx * d, y0 + (y1 - y0) * u + ny * d]); } };
  side(l, t, r, t, 0, 1); side(r, t, r, b, -1, 0); side(r, b, l, b, 0, -1); side(l, b, l, t, 1, 0); return [pts]; }
const n = (x) => +x.toFixed(1);
export const smooth = (loops) => loops.map((L) => { const m = (a, b) => n((a[0] + b[0]) / 2) + " " + n((a[1] + b[1]) / 2); return "M" + m(L[L.length - 1], L[0]) + L.map((p, i) => "Q" + n(p[0]) + " " + n(p[1]) + " " + m(p, L[(i + 1) % L.length])).join("") + "Z"; }).join("");
export const angular = (loops) => loops.map((L) => "M" + L.map((p) => n(p[0]) + " " + n(p[1])).join("L") + "Z").join("");
// Short strokes along a line, on its left side (side = 1) or its right side (side = -1): the sign of a cliff or a price floor.
export function ticks(line, every, len, side) { let d = "", run = every / 2;
  for (let i = 0; i + 1 < line.length; i++) { const [ax, ay] = line[i], dx = line[i + 1][0] - ax, dy = line[i + 1][1] - ay, L = Math.hypot(dx, dy); if (!L) continue;
    for (; run <= L; run += every) d += "M" + n(ax + dx * run / L) + " " + n(ay + dy * run / L) + "l" + n(side * dy / L * len) + " " + n(-side * dx / L * len); run -= L; }
  return d; }
export const inward = (L) => (L.reduce((s, p, i) => s + p[0] * L[(i + 1) % L.length][1] - L[(i + 1) % L.length][0] * p[1], 0) > 0 ? -1 : 1);
