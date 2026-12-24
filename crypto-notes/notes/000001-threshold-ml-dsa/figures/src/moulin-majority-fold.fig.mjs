import { figure } from "./kit.mjs";
import { curve } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "A claim on 2.3 million products is cut into 2,048 pieces and evaluated at a random point, which leaves 1,131 products. A second fold leaves one product, which opens. A false claim makes two polynomials differ, and they agree at few points." }, (f) => {
  const cell = (x, y, w, h, tone, o = {}) => f.rect(x, y, w, h, { fill: f.tone(tone).fill, stroke: tone, sw: 1, r: 2, ...o });
  // stage 1: pieces as rows
  const gx = [64, 226], gw = 132, rh = 15, gap = 7, top = 52, rows = 6;
  f.text(20, 24, T`$\langle \vec{\mathsf{x}}, \vec{\mathsf{y}} \rangle = \mathsf{z}$`, { weight: 600 });
  f.text(150, 24, "2.3 million products", { size: 15, color: "ink2" });
  for (let i = 0; i < rows; i++) for (const x of gx) cell(x, top + i * (rh + gap), gw, rh, "shared");
  f.text(gx[0] + gw + 15, top + (rows * (rh + gap) - gap) / 2, T`$\cdot$`, { anchor: "middle", size: 22 });
  f.text(42, top + (rows * (rh + gap) - gap) / 2, "2,048 pieces", { anchor: "middle", rotate: -90, size: 14, color: "ink2" });
  const yc = top + 4 * (rh + gap) - gap / 2;
  f.line([gx[0] - 6, yc], [gx[1] + gw + 6, yc], { stroke: "public", sw: 2.25 });
  f.text(gx[1] + gw + 12, yc, T`$\gamma'$`, { tone: "public" });
  // stage 2: one row, cut into cells
  const y2 = top + rows * (rh + gap) + 52;
  f.arrow([gx[0] + gw + 15, top + rows * (rh + gap) + 2], [gx[0] + gw + 15, y2 - 6], { label: "1,131 products", side: "right", size: 15 });
  const cw = gw / 7;
  for (const x of gx) for (let j = 0; j < 7; j++) cell(x + j * cw + 1, y2, cw - 3, 22, "shared", j ? {} : { dash: "3 2", fill: "bg" });
  for (const x of gx) f.line([x + 4.94 * cw, y2 - 5], [x + 4.94 * cw, y2 + 27], { stroke: "public", sw: 2.25 });
  f.text(gx[1] + gw + 12, y2 + 11, T`$\gamma''$`, { tone: "public" });
  f.note(gx[0], y2 + 32, "random pair", { v: "top", size: 14 });
  // stage 3
  const y3 = y2 + 96;
  f.arrow([gx[0] + gw + 15, y2 + 30], [gx[0] + gw + 15, y3 - 20], { label: "1 product", side: "right", size: 15 });
  f.value(gx[0] + gw + 15, y3, T`$\mathsf{x}\cdot\mathsf{y} = \mathsf{z}$ ?`, "public");
  // right: why a lie survives a fold
  const x0 = 420, w = 200, t = 14, H = y3 + 22 - t;
  f.panel(x0, t, w, H);
  f.text(x0 + w / 2, t + 24, "a false claim stays false", { anchor: "middle", weight: 600, size: 15 });
  const X = (s) => x0 + 16 + s * (w - 32), Y = (v) => t + 168 - v * 46;
  const g = (s) => Math.sin(5.2 * s + 0.4) * 0.9, d = (s) => 9 * (s - 0.2) * (s - 0.52) * (s - 0.95) * -3.4;
  f.poly(curve(g, 0, 1).map(([s, v]) => [X(s), Y(v)]), { open: true, stroke: "shared", sw: 2.25 });
  f.poly(curve((s) => g(s) + d(s), 0.13, 1).map(([s, v]) => [X(s), Y(v)]), { open: true, stroke: "ink2", sw: 1.75, dash: "5 4" });
  for (const s of [0.2, 0.52, 0.95]) f.circle(X(s), Y(g(s)), 4, { fill: "panel", stroke: "ink", sw: 1.5, layer: "top" });
  const s0 = 0.76;
  f.line([X(s0), Y(1.25)], [X(s0), Y(-1.45)], { stroke: "public", sw: 2.25 });
  f.circle(X(s0), Y(g(s0)), 4.5, { fill: "shared", layer: "top" }); f.circle(X(s0), Y(g(s0) + d(s0)), 4.5, { fill: "ink", layer: "top" });
  f.text(X(s0), Y(1.25) - 12, T`$\gamma'$`, { tone: "public", anchor: "middle" });
  f.text(X(0.42), Y(1.18), T`true $\mathsf{H}$`, { tone: "shared", size: 14, anchor: "middle" });
  f.text(X(0.26), Y(-0.2), T`claimed`, { size: 14, anchor: "middle", color: "ink2" });
  f.text(x0 + w / 2, t + H - 46, T`4,094 crossings at most, among $2^{351}$ coins`, { anchor: "middle", size: 14, width: w - 24 });
});
