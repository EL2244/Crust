import { figure, OBSTACLE as O } from "./kit.mjs";
import { plot, curve } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "One signer's test keeps the part of its shifted nonce density that lies under a centred density divided by M. Below, three signers each accept or reject fourteen attempts, and the one attempt that all three accept gives the signature." }, (f) => {
  const nu = 0.46, M = 2.3, g = (m) => (t) => Math.exp(-((t - m) ** 2) / 2), kept = (t) => Math.min(g(nu)(t), g(0)(t) / M);
  const p = plot(f, { x: 20, y: 14, w: 600, h: 250, left: 4, bottom: 46, X: { min: -4, max: 4.4, ticks: [], label: T`response, along the direction of $c\mathbf{s}^{(i)}$` }, Y: { min: 0, max: 1.12, ticks: [], label: "**One signer, one attempt**" },
    lines: [{ points: curve(g(nu), -4, 4.4), family: "secret", area: true }, { points: curve(kept, -4, 4.4, 240), family: "public", area: true }, { points: curve((t) => g(0)(t) / M, -4, -1.5), family: "public", dash: "3 4", sw: 1.5 }] });
  f.text(p.px(1.3), p.py(0.86), T`before the test: shifted by $c\mathbf{s}^{(i)}$`, { size: 15, weight: 600, tone: "secret" });
  f.text(p.px(0), p.py(0.19), T`kept: centred,
mass $1/M$`, { size: 15, weight: 600, tone: "public", anchor: "middle" });
  f.line([p.px(0), p.py(0)], [p.px(0), p.py(0) + 6], { stroke: "ink3" }); f.note(p.px(0), p.py(0) + 16, "0", { size: 14, anchor: "middle" });
  f.line([p.px(0), p.py(0.95)], [p.px(0), p.py(1.1)], { stroke: "ink3", sw: 1.2 });
  f.text(p.px(0.5), p.py(0.68), "rejected", { size: 15, tone: "secret", anchor: "middle" });
  f.line([p.px(nu), p.py(1.0)], [p.px(nu), p.py(1.09)], { stroke: "secret", sw: 1.5 }); f.arrow([p.px(0), p.py(1.06)], [p.px(nu), p.py(1.06)], { tone: "secret", gap: 0 });
  f.text(p.px(0) - 8, p.py(1.06), T`$\nu$`, { anchor: "end", tone: "secret" });
  f.note(p.px(-3.95), p.py(0.36), "clipped here:\nthe test's error"); f.arrow([p.px(-3.0), p.py(0.25)], [p.px(-2.4), p.py(0.05)], { color: "ink3" });

  const y0 = p.b + 34, bits = ["10110010010010", "01100100110100", "11001010010001"], x0 = 112, cw = 36, rh = 38;
  f.line([20, y0 - 14], [620, y0 - 14], { stroke: "rule", sw: 1 });
  f.text(20, y0 + 10, T`**A session:** $K$ attempts side by side`, { size: 15, weight: 500 });
  const top = y0 + 36, full = [...bits[0]].map((_, j) => bits.every((r) => r[j] === "1"));
  full.forEach((on, j) => on && f.rect(x0 + cw * j + 1, top - 3, cw - 2, 3 * rh + 6, { fill: f.tone("public").fill, stroke: "public", sw: 2.2, r: 8, layer: "back" }));
  bits.forEach((row, i) => { const cy = top + rh * (i + 0.5); f.note(20, cy, "signer"); f.party(86, cy, String(i + 1), { r: 13 });
    [...row].forEach((b, j) => { const cx = x0 + cw * (j + 0.5);
      if (b === "1") f.circle(cx, cy, 10, { fill: "public", opacity: full[j] ? 1 : 0.5 });
      else for (const s of [1, -1]) f.line([cx - 5, cy - 5 * s], [cx + 5, cy + 5 * s], { stroke: "ink3", sw: 1.8 }); }); });
  const j = full.indexOf(true), yb = top + 3 * rh + 22;
  f.text(x0 + cw * (j + 0.5), yb, T`all accept, with chance $M^{-T}$: a signature`, { size: 15, weight: 600, tone: "public", anchor: "middle" });
});
