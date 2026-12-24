// Data: python3 code/calc/rime/hints.py figures/src/data/rime-hints.json
import fs from "node:fs";
import { figure } from "./kit.mjs";
import { plot, numberline } from "./charts.mjs";
const T = String.raw, D = JSON.parse(fs.readFileSync(new URL("./data/rime-hints.json", import.meta.url)));

export default figure({ alt: "Top: coefficients of the commitment among the cells of high bits, before and after a public offset moves them away from the edges. Bottom: the number of hints that an attempt needs, for a standard signer, for Rime with steering and for Rime without it, against the limit of 55." }, (f) => {
  const before = [0.24, 0.56, 0.93, 1.4, 2.05, 2.62, 2.95, 3.4, 4.09, 4.6], after = [0.36, 0.7, 1.3, 1.62, 2.26, 2.7, 3.07, 3.55, 4.3, 4.72];
  const row = (y, xs, label) => { f.text(20, y, label, { size: 15 });
    const l = numberline(f, { x: 118, y, w: 502, min: 0, max: 5, h: 28 });
    for (let e = 1; e < 5; e++) f.line([l.px(e), y - 14], [l.px(e), y + 14], { stroke: "ink2", sw: 1.3 });
    for (let e = 0; e <= 5; e++) f.rect(Math.max(l.px(e - 0.12), l.px(0)), y - 14, Math.min(l.px(e + 0.12), l.px(5)) - Math.max(l.px(e - 0.12), l.px(0)), 28, { fill: "rule", r: 0, layer: "back" });
    for (const x of xs) { const near = Math.abs(x - Math.round(x)) < 0.12; f.circle(l.px(x), y, 5.5, { fill: near ? "ink" : "public", stroke: "bg", sw: 1.5, layer: "top" }); } return l; };
  f.text(20, 24, T`**Coefficients among the cells of** $\mathsf{HighBits}$`, { size: 15, weight: 500 });
  const l = row(62, before, T`$\mathbf{w}$`); row(106, after, T`$\mathbf{w} + \mathbf{A}\mathbf{u}$`);
  f.note(l.px(1), 136, "near an edge, noise costs a hint", { anchor: "start", size: 14 }); f.arrow([l.px(1) - 6, 136], [l.px(1) - 6, 121], { color: "ink3", gap: 0, sw: 1.2 });
  f.line([20, 160], [620, 160], { stroke: "rule", sw: 1 });

  const steps = (d) => d.histogram.flatMap((v, i) => i < 18 || i > 92 ? [] : [[i - 0.5, v / d.attempts], [i + 0.5, v / d.attempts]]);
  const p = plot(f, { x: 20, y: 176, w: 600, h: 300, left: 4, X: { min: 18, max: 92, ticks: [20, 30, 40, 50, 60, 70, 80, 90], label: "hints that one attempt needs" }, Y: { min: 0, max: 0.098, ticks: [], label: "**Share of attempts**" },
    bands: [{ x0: 55.5, barred: false }],
    lines: [{ points: steps(D.stock), family: "stock", area: true, sw: 1.6 }, { points: steps(D.plain), family: "rime", sw: 1.6, dash: "4 3" }, { points: steps(D.steered), family: "rime", area: true, sw: 2.2 }] });
  f.line([p.px(55.5), p.area.t], [p.px(55.5), p.area.b], { stroke: "ink", sw: 2, layer: "top" });
  f.text(p.px(55.5) + 8, p.area.t + 10, "the verifier refuses more than 55", { size: 15, weight: 600 });
  const tag = (x, y, s, d, tone, anchor) => f.text(p.px(x), p.py(y), s + "\n" + (100 * d.within).toFixed(d.within > 0.99 ? 1 : 0) + "% fit", { size: 15, weight: 600, tone, anchor });
  tag(31, 0.062, "standard signer", D.stock, "stock", "end"); tag(54.5, 0.086, "Rime, steered", D.steered, "rime", "end"); tag(D.plain.mean + 8, 0.052, "Rime, no steering", D.plain, "rime", "start");
});
