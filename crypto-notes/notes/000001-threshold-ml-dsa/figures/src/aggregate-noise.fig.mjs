import { figure } from "./kit.mjs";
import { numberline } from "./charts.mjs";

export default figure({ alt: "The phase on a number line with steps of Lambda. With digits counted from zero, the ranges of neighbouring digits overlap. With digits centred, the ranges are disjoint." }, (f) => {
  const x = 30, w = 580, min = -0.88, max = 2.88, W = 0.814, lo = -W / 2;
  const ticks = (l, y) => [0, 1, 2].forEach((d) => { f.line([l.px(d), y - 15], [l.px(d), y + 15], { stroke: "ink", sw: 1.6, layer: "top" });
    f.text(l.px(d), y + 20, ["$\\Lambda(x-1)$", "$\\Lambda x$", "$\\Lambda(x+1)$"][d], { size: 15, anchor: "middle", v: "top" }); });
  const bar = (l, a, b, y, tone) => f.rect(l.px(a), y - 6, l.px(b) - l.px(a), 12, { fill: f.tone(tone).fill, stroke: f.tone(tone).line, sw: 1.3, r: 3 });

  f.text(x - 10, 30, "Digits counted from zero", { weight: 600 });
  const y1 = 128, a = numberline(f, { x, y: y1, w, min, max });
  [0, 1, 2].forEach((d) => bar(a, d - W, d + W, y1 - 66 + 16 * d, d === 1 ? "secret" : "stock"));
  [[1 - W, W], [2 - W, 1 + W]].forEach(([s, t]) => f.rect(a.px(s), y1 - 9, a.px(t) - a.px(s), 18, { fill: f.hatch(), stroke: "ink3", sw: 1, r: 2, opacity: 0.7 }));
  ticks(a, y1);
  f.text(a.px(1 - W) - 10, y1 - 46, "$\\pm 0.81\\Lambda$", { size: 15, tone: "secret", anchor: "end" });
  f.note(a.px(1.43), y1 + 20, "ambiguous", { anchor: "middle", v: "top" });

  f.text(x - 10, 206, "Digits centred on the middle of their range", { weight: 600 });
  const y2 = 296, b = numberline(f, { x, y: y2, w, min, max });
  [0, 1, 2].forEach((d) => bar(b, d + lo, d + lo + W, y2, d === 1 ? "secret" : "stock"));
  ticks(b, y2);
  f.brace([b.px(1 + lo), y2 - 18], [b.px(1 + lo + W), y2 - 18], "every witness: within $\\pm 0.41\\Lambda$", { flip: true, tone: "secret" });
  const h = 1 + lo + W / 2; f.circle(b.px(h), y2, 4.5, { fill: "ink", stroke: "bg", sw: 1.5, layer: "top" });
  f.arrow([b.px(1.5), y2 + 54], [b.px(h) + 5, y2 + 4], { bend: 0.12 });
  f.note(b.px(1.5) - 70, y2 + 56, "honest signatures spread over $0.01\\Lambda$", { v: "top" });
});
