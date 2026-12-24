import { figure, SIZE } from "./kit.mjs";
import { plot, bytes } from "./charts.mjs";
const T = String.raw;

// The model of code/calc/bounds/squares.py at 17 signers, standard key. The price with a free nonce is that of code/calc/obstacles/third_engine.py.
const N = [1280, 1536], t = 17, B = [0.0080, 0.0424];
const parts = (g1, g2) => { const r = (g) => (1 + t / g) * (1 + 1 / g);
  return [81 * (N[0] * Math.log2(1 + g1) + N[1] * Math.log2(1 + g2)) / 8, 2816 * 158 / 8 / (0.93 * Math.exp(-9 * Math.sqrt(B[0] ** 2 * r(g1) + B[1] ** 2 * r(g2))))]; };
const best = (g2) => Array.from({ length: 301 }, (_, i) => parts(10 ** (i / 100 - 1.5), g2)).reduce((a, b) => (a[0] + a[1] <= b[0] + b[1] ? a : b));
const signs = (g) => best(g)[0], tie = (g) => best(g)[1];
const on = (fn, a, b) => Array.from({ length: 121 }, (_, i) => { const g = a * (b / a) ** (i / 120); return [g, fn(g)]; });

export default figure({ alt: "Bytes that a party sends for a signature at 17 of 25, against the ratio of nonce to honest noise in the second part of the nonce, with the best ratio for the first part. The cost of signs rises with the ratio and the cost of attempts falls, so their sum is least near ratio 13, at 0.195 megabytes. Unaided Moulin lies eighteen times higher. A point for the same engine with a free nonce, which counts MACs and checks, lies three and a half times higher. At other prices, packed Moulin comes near the bound with cheaper signs, and Graupel passes under it with no uploaded signs." }, (f) => {
  const p = plot(f, { x: 16, y: 14, w: 490, h: 430, X: { min: 1, max: 300, log: true, ticks: [1, 3, 10, 30, 100, 300], label: T`$\Gamma_2$: nonce variance over honest noise variance, second part` },
    Y: { min: 1e4, max: 1e7, log: true, format: bytes, label: "bytes sent by a party for one signature" },
    lines: [{ points: on(signs, 1, 300), color: "ink2", dash: "5 4", sw: 1.6, label: "signs", at: 30, dx: 6, dy: 14, anchor: "start" },
      { points: on(tie, 1, 300), color: "ink2", dash: "2 4", sw: 1.6, label: "attempts", at: 116, dy: 16 }],
    points: [{ x: 90, y: 3.44e6, family: "moulin", label: "Unaided Moulin", hollow: true, side: "left" }, { x: 90, y: 6.8e5, family: "moulin", label: "with a free nonce", hollow: true, side: "left" }] });
  const cx = p.area.r + 24; f.line([cx - 12, p.area.t], [cx - 12, p.area.b], { stroke: "rule", sw: 1 });
  f.note(cx - 4, p.area.t + 2, "at other prices", { v: "top" });
  for (const [v, s, fam] of [[1.30e6, "majority", "moulin"], [3.63e5, "packed", "moulin"], [20494, "Graupel", "graupel"]]) { f.marker(cx + 4, p.py(v), fam, { r: 6.5, hollow: true, edge: "bg" }); f.text(cx + 16, p.py(v), s, { size: SIZE.small, weight: 600, tone: fam }); }
  const sum = on((g) => signs(g) + tie(g), 1, 300).map(([x, y]) => [p.px(x), p.py(y)]);
  f.poly([[p.area.l, p.area.b], ...sum, [p.area.r, p.area.b]], { fill: f.hatch(), sw: 0, opacity: 0.4, layer: "back" });
  f.poly(sum, { open: true, stroke: "ink", sw: 2.6 });
  f.circle(p.px(12.6), p.py(1.95e5), 4.5, { fill: "ink" });
  f.text(p.px(12.6), p.py(1.95e5) - 12, "0.195 MB", { size: SIZE.small, weight: 700, anchor: "middle", v: "bottom", halo: true });
  f.note(p.px(30), p.py(1.9e4), "under the model's cost, at unaided Moulin's prices", { anchor: "middle", halo: true, width: 200 });
});
