import { figure } from "./kit.mjs";
import { plot } from "./charts.mjs";
// level in gates that the whole bound reaches, kB sent at 17 of 25 (code/calc/variants/sets_*_costs.py, sets_machinery_levels.py)
const KEM = 253.1, ROWS = {
  Frazil: [[147.4, 12], [203.1, 22], [KEM, 23], 266.2, "3 rounds"],
  Serac: [[147.7, 27], [203.5, 38], [KEM, 44], 266.7, "7 to 8 rounds"],
  Yedoma: [[147.6, 31], [203.2, 46], [KEM, 46], 266.2, "19 to 23 rounds"] };
export default figure({ alt: "Bytes sent per signer and signature at 17 of 25 against the level in bits that the whole bound reaches. From ML-DSA-44 to ML-DSA-65 and ML-DSA-87 Frazil sends 12, 22 and 23 kB, Serac 27, 38 and 44, and Yedoma 31, 46 and 46. On ML-DSA-87 the bound stops 14 bits short of the standard key, where ML-KEM-1024 binds, and comes within a bit of it if pair keys are carried by hand." }, (f) => {
  const p = plot(f, { x: 20, y: 16, w: 600, h: 400,
    X: { min: 135, max: 280, ticks: [148, 204, 253, 267], label: "level of the whole bound, in bits (gates)" },
    Y: { min: 0, max: 60, ticks: [0, 10, 20, 30, 40, 50], format: (t) => t + " kB", label: "bytes sent per signer and signature" },
    bands: [{ x0: KEM, x1: 267, label: "" }],
    lines: Object.values(ROWS).flatMap((r) => [{ points: r.slice(0, 3), family: "moulin", sw: 2.4 }, { points: [r[2], [r[3], r[2][1]]], family: "moulin", sw: 1.6, dash: "4 3" }]) });
  for (const r of Object.values(ROWS)) { for (const [x, y] of r.slice(0, 3)) f.marker(p.px(x), p.py(y), "moulin", { r: 6, hollow: true, edge: "bg" });
    f.circle(p.px(r[3]), p.py(r[2][1]), 3.5, { fill: "bg", stroke: "ink", sw: 1.6, layer: "top" }); }
  const put = (x, y, s, o) => f.text(p.px(x), p.py(y), s, { size: 15, weight: 600, halo: true, tone: "shared", ...o });
  put(228, 18.6, "Frazil, 3 rounds", { anchor: "middle" });
  put(230, 36.4, "Serac, 7 to 8 rounds", { anchor: "middle" });
  put(251, 49.6, "Yedoma, all online, 19 to 23 rounds", { anchor: "end" });
  for (const [x, s, a] of [[148, "ML-DSA-44", "middle"], [204, "ML-DSA-65", "middle"], [267, "ML-DSA-87", "middle"]]) f.text(p.px(x), p.py(57), s, { size: 15, weight: 600, anchor: a, halo: true });
  f.note(p.px(251), p.py(6), "ML-KEM-1024 binds here", { anchor: "end" });
});
