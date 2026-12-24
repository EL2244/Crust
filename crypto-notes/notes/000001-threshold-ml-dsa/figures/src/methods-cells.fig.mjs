import { figure } from "./kit.mjs";
import { numberline } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "One coefficient on a line of rounding cells, for the signer and for the verifier." }, (f) => {
  const X = 30, W = 580, o = { x: X, w: W, min: 0.2, max: 2.8, cells: 1, h: 34 };
  f.note(X, 30, "signer", { weight: 600 });
  const a = numberline(f, { ...o, y: 84, marks: [{ at: 1.72, role: "secret" }, { at: 1.82, role: "secret" }] });
  for (const b of [1, 2]) f.rect(a.px(b - 0.12), 84 - 17, a.px(0.24) - a.px(0), 34, { fill: f.hatch(), r: 0, opacity: 0.7 });
  f.text(a.px(1.72) + 4, 84 + 23, T`$\mathbf{w}$`, { anchor: "end", v: "top", size: 15 });
  f.text(a.px(1.82) - 6, 84 + 23, T`$\mathbf{w} - c\mathbf{s}_2$`, { v: "top", size: 15 });
  f.note(a.px(1.0), 84 + 23, T`reject within $\beta$ of a border`, { anchor: "middle", v: "top" });
  f.brace([a.px(1), 84 - 19], [a.px(2), 84 - 19], T`cell $\mathbf{w}_1$, of width $2\gamma_2$`, { flip: true, tone: "public" });
  f.note(X, 164, "verifier", { weight: 600 });
  const b = numberline(f, { ...o, y: 226, marks: [{ at: 1.82, role: "secret" }, { at: 2.14, role: "public" }] });
  for (const [u, v] of [[0.5, 1], [2, 2.5]]) f.rect(b.px(u), 226 - 17, b.px(v) - b.px(u), 34, { fill: f.tone("public").fill, r: 0, layer: "back" });
  f.note(b.px(0.75), 226 - 22, "reach of a hint", { anchor: "middle", v: "bottom", tone: "public" });
  f.note(b.px(2.5), 226 - 22, "reach", { anchor: "end", v: "bottom", tone: "public" });
  f.arrow([b.px(1.82) + 4, 226 - 7], [b.px(2.14) - 3, 226 - 8], { bend: -0.45, tone: "budget", sw: 2 });
  f.text(b.px(1.98), 226 - 30, T`$+ c\mathbf{t}_0$`, { anchor: "middle", v: "bottom", tone: "budget", size: 16 });
  f.text(b.px(2.14) + 8, 226 + 23, T`$\mathbf{A}\mathbf{z} - c2^{13}\mathbf{t}_1$`, { v: "top", size: 15 });
  f.arrow([b.px(2.14), 226 + 6], [b.px(1.5), 226 + 17], { via: [[b.px(2.14), 226 + 44], [b.px(1.5), 226 + 44]], tone: "public", sw: 2 });
  f.text(b.px(1.5) - 12, 226 + 38, "hint bit: one cell back", { anchor: "end", tone: "public", size: 15, weight: 600 });
});
