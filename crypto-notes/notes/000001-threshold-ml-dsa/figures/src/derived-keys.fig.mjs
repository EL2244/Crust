import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Two bars run up to the bound of the forgery problem, 724,481. The error bar is full. The response bar stops at 524,091 and leaves 200,390 free, where the shift fits." }, (f) => {
  const x = 24, w = 592, s = w / 724481, h = 34;
  const seg = (a, b, y, tone, label, o = {}) => { f.rect(x + a * s, y, (b - a) * s, h, { fill: o.empty ? "bg" : f.tone(tone).fill, stroke: o.empty ? "ink3" : f.tone(tone).line, dash: o.empty ? "4 3" : undefined, r: 3 }); if (label) f.text(x + (a + b) / 2 * s, y + h / 2, label, { anchor: "middle" }); };
  f.text(x, 40, T`error: $2\gamma_2\mathbf{w}_1 - (\mathbf{A}\mathbf{z} - c\mathbf{t})$`, {});
  seg(0, 523777, 58, "stock", "reach of a hint: 523,777");
  seg(523777, 724481, 58, "public", T`$c\mathbf{t}_0$: 200,704`);
  f.text(x, 128, T`response: $\mathbf{z}$`, {});
  seg(0, 524091, 146, "stock", "verifier's bound: 524,091");
  seg(524091, 724481, 146, "public", "free: 200,390", { empty: true });
  f.line([x + w, 30], [x + w, 196], { stroke: "ink", sw: 2.4 });
  f.text(x + w, 16, T`$\zeta$ = 724,481`, { anchor: "end" });
  const px = x + 524091 * s;
  f.rect(px, 146, 4, h, { fill: "public", r: 1, layer: "top" });
  f.arrow([px - 40, 226], [px + 2, 184], { bend: -0.15, tone: "public" });
  f.text(px - 46, 230, T`shift $c\mathbf{g}_1$: at most 196 per generation`, { anchor: "end", tone: "public" });
});
