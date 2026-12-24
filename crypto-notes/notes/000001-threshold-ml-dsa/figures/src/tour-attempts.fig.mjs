import fs from "node:fs";
import { figure } from "./kit.mjs";
import { plot, curve } from "./charts.mjs";
const T = String.raw, D = JSON.parse(fs.readFileSync(new URL("./data/attempts.json", import.meta.url)));

export default figure({ alt: "Attempts for one pass against the number of signers. Mithril passes a hundred at six signers, and Rime, which serves up to five, would at seven. The bound for key-independent simulation on unchecked inputs reaches 66, 1,500 and 60,000 at 9, 13 and 17. The attack on the mean forces fewer than two, the gap is open, and one joint nonce needs under two." }, (f) => {
  const rime = (s) => s.rows.map(([t, v, l]) => [t, Math.exp(t * l / (64 * v))]), mithril = D.mithril.rows.map(([t, r, r2]) => [t, (r2 / r) ** (2816 * t)]);
  // The curves pass through the computed rows, and the logarithm is linear in T^1.5 between two rows.
  const C = D.curves.rows, col = (k) => curve((t) => { const i = Math.max(1, C.findIndex((r) => r[0] >= t - 1e-9)), [a, b] = [C[i - 1], C[i]], s = (t ** 1.5 - a[0] ** 1.5) / (b[0] ** 1.5 - a[0] ** 1.5); return Math.exp(Math.log(a[k]) * (1 - s) + Math.log(b[k]) * s); }, 2, 17);
  const bound = col(1), attack = col(4), joint = D.joint.rows.map(([t, p]) => [t, 1 / p]);
  const stock = rime(D.rimeStock);
  const p = plot(f, { x: 20, y: 12, w: 600, h: 500, left: 66,
    X: { min: 1.5, max: 17.6, ticks: [2, 3, 5, 7, 9, 13, 17], label: T`signers $T$, all but one corrupt` },
    Y: { min: 0.45, max: 1e5, log: true, ticks: [1, 10, 100, 1e3, 1e4, 1e5], format: (v) => v.toLocaleString("en-US"), label: "attempts for one pass" },
    lines: [{ points: attack, color: "ink2", dash: "5 4", sw: 1.8 }, { points: bound, color: "ink", sw: 2.6 }, { points: mithril, color: "ink3", sw: 1.5 },
      { points: stock.filter(([t]) => t <= 5), family: "rime", sw: 2.6 }, { points: stock.filter(([t]) => t >= 5), family: "rime", sw: 1.8, dash: "1.5 4.5" }, { points: joint, family: "moulin", sw: 2.6 }],
    points: [...mithril.map(([x, y]) => ({ x, y, family: "published" })), ...stock.map(([x, y]) => ({ x, y, family: "rime", hollow: true }))] });
  const at = ([x, y]) => [p.px(x), p.py(y)];
  f.poly([...bound.map(at), ...attack.slice().reverse().map(at)], { fill: f.hatch(), sw: 0, opacity: 0.22, layer: "back" });
  for (const [t, y] of D.bound.rows) { f.circle(p.px(t), p.py(y), 5, { fill: "ink", stroke: "bg", sw: 1.5, layer: "top" }); f.text(p.px(t) - 10, p.py(y) - 8, y.toLocaleString("en-US"), { size: 15, weight: 600, anchor: "end", halo: true }); }
  const tag = (x, y, s, o) => f.text(p.px(x), p.py(y), s, { size: 15, weight: 600, halo: true, ...o });
  tag(13.2, 11000, "the lower bound: key-free proofs\nneed this many, on local nonces and\nunchecked inputs, at fixed widths", { anchor: "end" });
  tag(13.6, 40, "open: no such proof,\nand no known attack", { anchor: "middle", weight: 500 });
  tag(5.7, 150, "Mithril", { anchor: "end", weight: 400, color: "ink2" });
  tag(6.9, 620, "Rime, which serves up to five", { tone: "rime", anchor: "middle" });
  tag(17.3, 2.7, "one joint nonce (Moulin)", { tone: "moulin", anchor: "end" });
  tag(17.3, 0.72, "the attack on the mean forces fewer than two", { anchor: "end", weight: 400, color: "ink2" });
});
