import { figure } from "./kit.mjs";
import { plot } from "./charts.mjs";
const T = String.raw;

// What is left of one coefficient of the second key part after L responses, at the root with the largest sum.
const spent = (L) => 49 * L + 127 * Math.sqrt(L);
const left = (s, y) => (L) => 1 / Math.sqrt(1 / s ** 2 + spent(L) / y ** 2);
const line = (g, a, b) => Array.from({ length: 81 }, (_, i) => { const L = a * (b / a) ** (i / 80); return [L, g(L)]; });
const life = (B) => ((-127 + Math.sqrt(127 ** 2 + 196 * B)) / 98) ** 2;

export default figure({ alt: "The uncertainty left in one coefficient of a share falls as responses accumulate. A key retires while that uncertainty is still three times the width of a standard ML-DSA-65 secret. Larger groups leave each signer less noise, so their curves fall sooner." }, (f) => {
  // T, width of the share, width of the nonce, budget (specs/nilas.md)
  const rows = [[17, 52.78, 2575.2, 115500], [128, 28.62, 909.8, 13600]], lines = [], points = [];
  for (const [t, s, y, B] of rows) { const g = left(s, y), L = life(B);
    lines.push({ points: line(g, 1, L), family: "budget", sw: 2.6 }, { points: line(g, L, 1e8).filter((p) => p[1] > 0.05), color: "ink3", dash: "5 4", sw: 1.6 });
    points.push({ x: L, y: g(L), family: "short" }); }
  const p = plot(f, { x: 20, y: 10, w: 600, h: 370, left: 50, lines, points,
    X: { min: 1, max: 1e8, log: true, label: "responses under one key", format: (v) => v < 1000 ? String(v) : T`$10^{` + Math.round(Math.log10(v)) + "}$" },
    Y: { min: 0.05, max: 200, log: true, label: T`deviation left in a coefficient of $\mathbf{s}_2^{(i)}$`, ticks: [0.1, 1, 10, 100] },
    bands: [{ y0: 0.05, y1: 0.13, barred: true, label: "rounding gives the share", fx: 0.26 }] });
  f.line([p.area.l, p.py(2.58)], [p.area.r, p.py(2.58)], { stroke: "stock", sw: 1.8 });
  f.text(p.area.r - 6, p.py(2.58) - 6, "a standard ML-DSA-65 secret: 2.6", { size: 15, tone: "stock", v: "bottom", anchor: "end" });
  f.line([p.area.l, p.py(7.5)], [p.area.r, p.py(7.5)], { stroke: "ink", sw: 1.2, dash: "2 4" });
  f.text(p.area.r - 6, p.py(7.5) - 6, "the key retires: 7.5", { size: 15, weight: 600, v: "bottom", anchor: "end" });
  rows.forEach(([t, s, y], i) => { const L = [1.1e5, 2.5e5][i];
    f.text(p.px(L), p.py(left(s, y)(L)), T`$T = ` + t + "$", { size: 15, weight: 600, tone: "budget", anchor: "middle", halo: true }); });
});
