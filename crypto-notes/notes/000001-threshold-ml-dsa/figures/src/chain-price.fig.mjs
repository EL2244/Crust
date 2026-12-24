import { figure, SIZE } from "./kit.mjs";
import { plot } from "./charts.mjs";

// 25 validators, f = 8, a credit of two lists for each announcement: min(f, 2f / (a - f)) lists.
const F = 8, drawn = (a) => a <= F ? F : Math.min(F, 2 * F / (a - F)), A = Array.from({ length: 2 * F + 1 }, (_, a) => a);

export default figure({ alt: "The lists that eight cheaters draw from a holder through the wrapper fall from eight to two as the holder hears more validators announce." }, (f) => {
  const p = plot(f, { x: 20, y: 14, w: 600, h: 330, left: 44, X: { min: 0, max: 16, ticks: [0, 4, 8, 12, 16], label: "other validators that the holder has heard announce" },
    Y: { min: 0, max: 10, ticks: [0, 2, 4, 6, 8, 10], label: "lists that eight cheaters draw for each announcement" },
    bands: [{ x0: 0, x1: F }],
    lines: [{ points: [[0, F], [16, F]], color: "ink2", dash: "4 3", sw: 1.5 }, { points: A.map((a) => [a, drawn(a)]), family: "list", sw: 2.6 }] });
  for (const a of A) f.circle(p.px(a), p.py(drawn(a)), 3.6, { fill: "bg", stroke: "stock", sw: 1.6, layer: "top" });
  f.note(p.px(4), p.py(4.4), "it may be the only honest\nholder, so it serves free", { anchor: "middle", size: SIZE.min, halo: "panel" });
  f.text(p.px(15.9), p.py(F) - 14, "no charge", { anchor: "end", size: SIZE.small, color: "ink2" });
  f.note(p.px(15.9), p.py(0.9), "a calm view: two lists", { anchor: "end", size: SIZE.min, halo: true });
});
