import { figure } from "./kit.mjs";
import { plot, bytes } from "./charts.mjs";
// Glaze: part 2 of code/calc/variants/glaze_costs.py. Rime: the table ESTIMATES_65 of code/calc/rime/bytes.py. Moulin: code/calc/moulin/costs.py.
export default figure({ alt: "Bytes per party and later signature against the number of signers. What Glaze sends lies below Rime from five signers on and below unaided Moulin up to fourteen." }, (f) => {
  const G = [[5, 104e3, "5 of 7"], [6, 131e3], [7, 165e3, "7 of 10"], [8, 229e3], [9, 311e3, "9 of 13"], [11, 624e3, "11 of 15"], [13, 1659e3, "13 of 19"], [14, 2492e3, "14 of 20"]];
  const D = [[5, 269e3], [6, 354e3], [7, 450e3], [8, 581e3], [9, 737e3], [11, 1216e3], [13, 2451e3], [14, 3398e3]];
  const R = [[3, 30.3e3], [4, 64.3e3], [5, 155.5e3], [6, 619.5e3], [7, 1475.3e3]];
  const p = plot(f, { x: 20, y: 16, w: 600, h: 400,
    X: { min: 2, max: 18, ticks: [3, 5, 7, 9, 11, 13, 15, 17], label: "signers $T$, all but one corrupt" },
    Y: { min: 2e4, max: 1e7, log: true, format: bytes, label: "bytes per party and later signature" },
    lines: [
      { points: R, family: "rime", sw: 2.5, label: "Rime with estimates", at: 1, dx: 12, dy: 22, anchor: "start" },
      { points: [[3, 3.32e6], [7, 3.35e6], [17, 3.44e6]], family: "moulin", sw: 2.5, label: "Unaided Moulin", at: 0, dx: 6, dy: -14, anchor: "start" },
      { points: D, color: "ink3", dash: "5 4", sw: 1.8 },
      { points: G.map(([x, y]) => [x, y]), color: "ink", sw: 2.5 },
    ],
    points: G.map(([x, y, label]) => ({ x, y, family: "joint", hollow: true, label, side: "right", dy: 10 })) });
  f.text(p.px(11.1), p.py(1.7e6), "Glaze, received", { size: 15, color: "ink2", anchor: "end", halo: true });
  f.text(p.px(12.4), p.py(2.9e5), "Glaze, sent", { size: 15, weight: 600, anchor: "start", halo: true });
});
