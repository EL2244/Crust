import { figure, OBSTACLE as O } from "./kit.mjs";
import { numberline } from "./charts.mjs";
const T = String.raw;

// One cell of high bits has width 2 gamma_2 = 523,776. The term c t0 has deviation 2^13 sqrt(49/12).
const CELL = 523776, CT0 = 8192 * Math.sqrt(49 / 12), ZP = 11000, hints = (s) => 1536 * Math.sqrt(2 / Math.PI) * s / CELL;

export default figure({ alt: "In the standard, w stays secret and the verifier's value lands in a narrow bell around it. With a second nonce, w is public and the bell is a little wider. Of 55 hints, the low bits of the public key use 39 on average and the second nonce about 8 more." }, (f) => {
  const x = 20, w = 600, at = 0.955;
  const row = (y, s, role, name, lands) => {
    const L = numberline(f, { x, y, w, min: -0.12, max: 1.42, cells: 1, h: 30 }), sd = s / CELL, H = 62 * CT0 / s, top = y - 15;
    const pt = (v) => [L.px(v), top - H * Math.exp(-((v - at) ** 2) / (2 * sd * sd))], span = (a, b) => Array.from({ length: 61 }, (_, i) => pt(a + (b - a) * i / 60));
    f.poly([[L.px(at - 4 * sd), top], ...span(at - 4 * sd, at + 4 * sd), [L.px(at + 4 * sd), top]], { fill: f.tone("stock").fill, stroke: "ink2", sw: 1.3 });
    f.poly([[L.px(1), top], ...span(1, at + 4 * sd), [L.px(at + 4 * sd), top]], { fill: "budget", stroke: "budget", sw: 1 });
    f.line([L.px(1), top - 46], [L.px(1), y + 15], { stroke: "ink", sw: 1.6 });
    f.circle(L.px(at), y, 7.5, { fill: role, stroke: "bg", sw: 2, layer: "top" });
    f.text(L.px(at) + 6, y + 22, name, { tone: role, anchor: "end", v: "top", weight: 600, size: 16 });
    f.text(L.px(at - 2 * sd) - 10, top - 34, lands, { anchor: "end", size: 15, color: "ink2" });
    return L;
  };
  const h1 = f.head(x, 22, "the standard"); f.note(h1.r + 12, 23, T`a secret test hides $c\mathbf{s}_2$`);
  const A = row(118, CT0, "secret", T`$\mathbf{w} = \mathbf{A}\mathbf{y}$ stays secret`, T`the verifier lands at $\mathbf{w} - c\mathbf{s}_2 + c\mathbf{t}_0$`);
  f.text(A.px(0.03), 118 - 1, T`one cell of $\mathbf{w}_1$`, { size: 15, color: "ink2", halo: true });
  f.text(A.px(1) + 34, 118 - 40, "past the edge:\none hint", { size: 15, weight: 600, tone: "budget" });
  const h2 = f.head(x, 196, "a second nonce"); f.note(h2.r + 12, 197, T`$\mathbf{y}'$ hides $c\mathbf{s}_2$, as $\mathbf{z}' = \mathbf{y}' + c\mathbf{s}_2$`);
  row(292, Math.hypot(CT0, ZP), "public", T`$\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'$ opens whole`, T`it lands at $\mathbf{w} - \mathbf{z}' + c\mathbf{t}_0$`);

  // The 55 hints, one box each.
  const y = 410, k = w / 55, a = Math.round(hints(CT0)), b = Math.round(hints(Math.hypot(CT0, ZP)));
  f.head(x, y - 30, "55 hints for 1,536 coefficients");
  for (let i = 0; i < 55; i++) f.rect(x + i * k + 1, y - 10, k - 2.5, 24, i < a ? { fill: "budget", r: 2 } : i < b ? { fill: "public", r: 2 } : { stroke: "ink3", sw: 1, r: 2 });
  f.brace([x + 1, y + 20], [x + a * k - 2, y], T`$c\mathbf{t}_0$ alone: ` + a + " on average");
  f.brace([x + a * k + 1, y + 20], [x + b * k - 2, y], T`$\mathbf{z}'$: ` + (b - a) + " more", { tone: "public" });
  f.brace([x + b * k + 1, y + 20], [x + w - 2, y], "spare");
});
