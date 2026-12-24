// Data: python3 code/calc/rime/release_cost.py figures/src/data/rime-release.json
import fs from "node:fs";
import { figure } from "./kit.mjs";
import { plot } from "./charts.mjs";
const T = String.raw, D = JSON.parse(fs.readFileSync(new URL("./data/rime-release.json", import.meta.url)));
const worst = (Math.round(D.bits_at_bound / 1000) * 1000).toLocaleString("en-US");

export default figure({ alt: "Bits of security lost over 2^64 sessions against the length of the shift, on a logarithmic scale. Real shifts cluster where the loss is negligible. The worst admissible shift would cost " + worst + " bits. The proved mean over challenges costs " + D.bits_proved.toFixed(1) + " bit." }, (f) => {
  const [x0, x1] = [D.curve[0][0], D.curve[D.curve.length - 1][0]], lo = 1e-9, hi = 1e7, top = Math.max(...D.histogram), bw = (x1 - x0) / D.histogram.length;
  const fmt = (v) => (v === 1 ? "1" : "$10^{" + Math.round(Math.log10(v)) + "}$"), X = { min: x0, max: x1, ticks: D.ticks };
  const p = plot(f, { x: 20, y: 14, w: 600, h: 330, left: 52, bottom: 6, X: { ...X, format: () => "", label: "" },
    Y: { min: lo, max: hi, log: true, ticks: [1e-6, 1e-3, 1, 1e3, 1e6], format: fmt, label: T`**Bits lost** over $2^{64}$ sessions, if every release is paid at length $\nu$` },
    lines: [{ points: D.curve.filter((c) => c[1] >= lo && c[1] <= hi), color: "ink", sw: 2.2 }] });
  const h = plot(f, { x: 20, y: p.b - 14, w: 600, h: 160, left: 52, X: { ...X, format: (v) => v.toFixed(2), label: T`length $\nu$ of the shift, in deviations of the nonce` }, Y: { min: 0, max: 1.04, ticks: [], label: "" },
    lines: [{ points: D.histogram.flatMap((v, i) => [[x0 + i * bw, v / top], [x0 + (i + 1) * bw, v / top]]), family: "secret", area: true, sw: 1.6 }] });
  const [a, b] = [D.mean - 3 * D.deviation, D.mean + 3 * D.deviation];
  f.rect(p.px(a), p.area.t, p.px(b) - p.px(a), h.area.b - p.area.t, { fill: f.tone("secret").fill, r: 0, layer: "back", opacity: 0.6 });
  f.text(p.px(b) + 10, h.area.cy - 6, "where shifts fall, over\nshares and challenges", { size: 15, weight: 600, tone: "secret" });
  f.line([p.area.l, p.py(D.bits_proved)], [p.area.r, p.py(D.bits_proved)], { stroke: "public", sw: 2.2, dash: "6 4" });
  f.text(p.px(D.bound) - 12, p.py(D.bits_proved) + 18, "the proved mean: " + D.bits_proved.toFixed(1) + " bit", { size: 15, weight: 600, tone: "public", anchor: "end", halo: true });
  f.line([p.px(D.bound), h.area.b], [p.px(D.bound), p.py(D.bits_at_bound)], { stroke: "ink2", sw: 1.4, dash: "2 4" });
  f.circle(p.px(D.bound), p.py(D.bits_at_bound), 6.5, { fill: "ink", stroke: "bg", sw: 1.5, layer: "top" });
  f.text(p.px(D.bound) - 16, p.py(D.bits_at_bound) - 16, "the worst case: " + worst + " bits", { size: 15, weight: 600, anchor: "end", halo: true });
});
