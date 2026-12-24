import fs from "node:fs";
import { figure } from "./kit.mjs";
import { plot, curve } from "./charts.mjs";

// Measured by code/experiments/leak-demo (results/): log2 of the responses seen, and the error on s2.
const seen = [[10,11.281],[11.5,6.723],[13,3.954],[14.5,2.398],[16,1.427],[17.5,0.843],[19,0.501],[20.5,0.292],[22.5,0.149]];
const withheld = [[12.228,5.865],[12.717,5.058],[13.708,4.045],[14.703,3.381],[15.687,3.031],[16.688,2.855],[17.689,2.769],[18.688,2.714],[19.688,2.685],[20.687,2.655],[21.688,2.652],[22.687,2.653],[23.186,2.65]];
const life = JSON.parse(fs.readFileSync(new URL("./data/designs.json", import.meta.url))).life;
const error = (width, t) => (x) => width / Math.sqrt(49 * t * 2 ** x);

export default figure({ alt: "The error of the averaged estimate of s2 against the number of responses, on log axes. It reaches the cost of a fresh key near 2^23 and the key itself near 2^30 for an observer, and stays at the size of the key under rejection." }, (f) => {
  const p = plot(f, { x: 20, y: 18, w: 600, h: 470, left: 56,
    X: { min: 6, max: 32, ticks: [8, 12, 16, 20, 24, 28, 32], format: (t) => "$2^{" + t + "}$", label: "responses shown under one key" },
    Y: { min: 0.05, max: 1500, log: true, ticks: [0.1, 1, 10, 100], label: "error of the mean on a coefficient of $\\mathbf{s}_2$" },
    bands: [{ y1: 0.14, barred: true, label: "rounding gives the key", fx: 0.24, fy: 0.5 }, { y0: 0.14, y1: 1.2, tone: "budget", label: "as cheap as a fresh key (heuristic)", fx: 0.2, fy: 0.62, width: 190 }],
    lines: [{ points: curve(error(24500, 1), 8.5, 32), color: "ink2", label: "observer, deviation 24,500", at: 26, anchor: "start", dx: 10, dy: -8 },
      { points: curve(error(10500, 17), 6, 25.6), color: "ink3", dash: "4 4", sw: 1.5, },
      { points: withheld, color: "ink", sw: 2.5, label: "with rejection", anchor: "start", dx: 8, dy: -4 }],
    points: [...seen.map(([x, y]) => ({ x, y, family: "short" })),
      { x: 23.1, y: error(24500, 1)(23.1), family: "published", hollow: true, label: "$2^{23}$", side: "right", dx: 0, dy: -11 },
      { x: 29.7, y: error(24500, 1)(29.7), family: "published", hollow: true, label: "$2^{30}$", side: "above", dx: 12 }] });
  for (const [x, name] of [[Math.log2(life.nilas.value), "Nilas"], [Math.log2(life.talus.value), "TALUS"]]) {
    f.line([p.px(x), p.area.t + 24], [p.px(x), p.area.t + 56], { stroke: "ink2", sw: 1.5 });
    f.text(p.px(x), p.area.t + 12, name, { size: 14, anchor: "middle", halo: true });
  }
  f.text(p.px(6.3), p.py(2.6), "16 insiders of 17, deviation 10,500", { size: 14, weight: 600, width: 130, halo: true });
  f.note(p.px(14.6), p.area.t + 44, "caps on a key's life", { size: 14 });
  f.legend(20, p.b + 12, 600, [["hollow", "estimated ($2^{23}$) and proved ($2^{30}$); filled marks are measured"]]);
});
