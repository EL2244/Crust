import { figure } from "./kit.mjs";
import { plot, curve } from "./charts.mjs";
const T = String.raw;

// The first signer at 3 of 5: M = 2.505, level 0.332, and the logarithm of the blurred acceptance ratio has deviation 0.12.
export default figure({ alt: "The secret acceptance ratio of an attempt lies almost always above a public level. A committed coin says on which side of the level the attempt falls, and a private coin decides the move. Under the level the signer has no excuse: it responds, or rarely abstains. Above the level it responds or opens the committed coin as an excuse." }, (f) => {
  const level = 0.332, mean = 1 / 2.505, s = 0.12, m = Math.log(mean) - s * s / 2, dens = (a) => Math.exp(-((Math.log(a) - m) ** 2) / (2 * s * s)) / a * Math.exp(m);
  const p = plot(f, { x: 20, y: 14, w: 600, h: 200, left: 4, bottom: 30, X: { min: 0, max: 1, ticks: [], label: "" }, Y: { min: 0, max: 1.12, ticks: [], label: T`**Secret:** the chance $\alpha$ with which this attempt may be accepted` },
    lines: [{ points: curve(dens, 0.02, 1, 300), family: "secret", area: true }] });
  f.poly([[p.px(0.2), p.py(0)], ...curve(dens, 0.2, level, 60).map((t) => [p.px(t[0]), p.py(t[1])]), [p.px(level), p.py(0)]], { fill: "ink", sw: 0, opacity: 0.55 });
  f.text(p.px(0.475), p.py(0.72), T`mean $1/M$`, { size: 15, weight: 600, tone: "secret" });
  f.note(p.px(0.0), p.py(0.5), T`$\alpha$ under the level:
the source of abstentions`); f.arrow([p.px(0.2), p.py(0.3)], [p.px(0.285), p.py(0.09)], { color: "ink3" });
  const y = p.area.b + 64, h = 150, thin = 0.09, up = (mean - level) / (1 - level);
  f.text(20, y - 34, "**Two coins:** across, the committed one; up, the private one", { size: 15, weight: 500 });
  const cell = (a, b, lo, hi, tone, s, o = {}) => { const y0 = y + h * (1 - hi), hh = h * (hi - lo);
    f.rect(p.px(a), y0, p.px(b) - p.px(a), hh, { fill: o.fill ?? f.tone(tone).fill, stroke: tone, sw: 1.4, r: 0 });
    if (s) f.text(p.px((a + b) / 2), y0 + hh / 2, s, { size: 15, weight: 600, tone, anchor: "middle" }); };
  cell(0, level, 0, 1 - thin, "public", "respond"); cell(0, level, 1 - thin, 1, "obstacle", "", { fill: "ink" });
  cell(level, 1, 0, 1.6 * up, "public", "respond"); cell(level, 1, 1.6 * up, 1, "stock", "excuse: open the committed coin");
  f.line([p.px(level), p.area.t + 8], [p.px(level), p.area.b + 6], { stroke: "ink", sw: 2, dash: "1 5", layer: "top" });
  f.line([p.px(level), y - 10], [p.px(level), y + h + 8], { stroke: "ink", sw: 2, dash: "1 5", layer: "top" });
  f.text(p.px(level) - 8, p.area.t + 16, "public level", { size: 15, weight: 600, anchor: "end" });
  f.brace([p.px(0), y + h + 4], [p.px(level) - 3, y + h + 4], "no excuse exists"); f.brace([p.px(level) + 3, y + h + 4], [p.px(1), y + h + 4], "a cheater can always excuse itself");
  const yl = y + h + 66; f.rect(24, yl - 8, 12, 16, { fill: "ink", r: 1 }); f.note(44, yl, "abstain, with no proof: rare, and counted");
  f.note(24, yl + 26, T`Green area: $1/M$. Thin bands are drawn thicker.`);
});
