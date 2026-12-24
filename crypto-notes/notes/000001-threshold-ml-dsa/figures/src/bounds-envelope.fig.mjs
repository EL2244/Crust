import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "One coefficient of a response under the two key parts that shift it farthest left and right. The common part of the two distributions is all that a test can show. The shift is the same for one signer and for one of three, but the piece is narrower, so the common part is a smaller share." }, (f) => {
  const cx = [170, 480], d = 20;
  f.head(cx[0], 26, "one signer", { anchor: "middle" }); f.head(cx[1], 26, "one of three signers", { anchor: "middle" });
  const axis = (x, y) => f.line([x - 140, y], [x + 140, y], { stroke: "ink3", sw: 1 });
  const shift = (x, y) => { f.arrow([x, y], [x + d + 6, y], { gap: 0, color: "secret", sw: 1.6 }); f.arrow([x, y], [x - d - 6, y], { gap: 0, color: "secret", sw: 1.6 }); };
  // Boxes of equal area.
  const y1 = 190;
  [[114, 42], [38, 126]].forEach(([a, h], i) => { const x = cx[i];
    for (const s of [-1, 1]) f.rect(x - a + s * d, y1 - h, 2 * a, h, { fill: f.tone("secret").fill, r: 0, layer: "back" });
    f.rect(x - a + d, y1 - h, 2 * (a - d), h, { fill: "public", opacity: 0.55, r: 0 });
    for (const s of [-1, 1]) f.rect(x - a + s * d, y1 - h, 2 * a, h, { stroke: "secret", r: 0, dash: s < 0 ? "5 3" : undefined });
    axis(x, y1); shift(x, y1 + 14); });
  f.text(cx[0], y1 + 44, T`keeps $1 - \beta/\gamma_1$ per coefficient`, { anchor: "middle", tone: "public", weight: 600 });
  f.text(cx[1], y1 + 44, T`keeps $1 - 3\beta/\gamma_1$ per coefficient`, { anchor: "middle", tone: "public", weight: 600 });
  f.note(cx[0], y1 - 70, "shown under every key part", { anchor: "middle", tone: "public" });
  f.line([cx[0], y1 - 57], [cx[0], y1 - 43], { stroke: "public", sw: 1, layer: "top" });
  // Bells of equal area.
  const y2 = 410;
  [[40, 72], [23.1, 125]].forEach(([s, h], i) => { const x = cx[i], g = (t, m) => y2 - h * Math.exp(-((t - m) ** 2) / (2 * s * s));
    const xs = Array.from({ length: 141 }, (_, k) => -140 + 2 * k);
    for (const m of [-d, d]) f.poly([[x - 140, y2], ...xs.map((t) => [x + t, g(t, m)]), [x + 140, y2]], { fill: f.tone("secret").fill, sw: 0, layer: "back" });
    f.poly([[x - 140, y2], ...xs.map((t) => [x + t, Math.max(g(t, -d), g(t, d))]), [x + 140, y2]], { fill: "public", opacity: 0.55, sw: 0 });
    for (const m of [-d, d]) f.poly(xs.map((t) => [x + t, g(t, m)]), { open: true, stroke: "secret", dash: m < 0 ? "5 3" : undefined });
    axis(x, y2); shift(x, y2 + 14); });
  f.text(cx[0], y2 + 44, T`keeps about $e^{-L b_0}$ in all`, { anchor: "middle", tone: "public", weight: 600 });
  f.text(cx[1], y2 + 44, T`keeps about $e^{-L b_0\sqrt{3}}$ in all`, { anchor: "middle", tone: "public", weight: 600 });
  f.note(cx[0] + 46, y1 + 15, T`shift $c\mathbf{u}$`, { tone: "secret" }); f.note(cx[1] + 46, y1 + 15, "the same shift", { tone: "secret" });
});
