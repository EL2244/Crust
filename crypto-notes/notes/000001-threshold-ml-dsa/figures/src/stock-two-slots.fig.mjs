import { figure } from "./kit.mjs";
const T = String.raw;
export default figure({ alt: "The range of one coefficient, with narrow zones at both ends. On average, fewer than four of 2,816 coefficients lie in such zones, and a routing network moves them into secret slots." }, (f) => {
  const x0 = 40, x1 = 600, y = 56;
  f.rect(x0, y - 14, x1 - x0, 28, { fill: f.tone("public").fill, stroke: "public", r: 4 });
  f.rect(x0, y - 14, 34, 28, { fill: f.tone("secret").line, opacity: 0.45, r: 4 }); f.rect(x1 - 34, y - 14, 34, 28, { fill: f.tone("secret").line, opacity: 0.45, r: 4 });
  f.text(320, y, "passes for every challenge", { size: 14, anchor: "middle" });
  f.text(x0, y - 30, T`within $2\beta$ of the edge`, { size: 14, tone: "secret", weight: 600 }); f.text(x1, y - 30, T`within $2\beta$`, { size: 14, tone: "secret", weight: 600, anchor: "end" });
  const hot = [3, 11, 12, 21], n = 26, w = 18, yy = 128; const c = [];
  for (let i = 0; i < n; i++) c.push(f.rect(x0 + i * 21.7, yy, w, w, { fill: hot.includes(i) ? f.tone("secret").line : "panel", stroke: hot.includes(i) ? "secret" : "ink3", r: 3, opacity: hot.includes(i) ? 0.8 : 1 }));
  f.text(x0, yy - 16, "2,816 shared coefficients, on average fewer than four near", { size: 14, color: "ink2" });
  const s = []; for (let i = 0; i < 6; i++) s.push(f.rect(110 + i * 72, 226, 60, 34, { fill: i < 4 ? f.tone("shared").fill : "panel", stroke: i < 4 ? "shared" : "ink3", r: 5, dash: i < 4 ? undefined : "4 4" }));
  hot.forEach((h, i) => f.arrow(c[h].bottom, s[i].top, { tone: "shared" }));
  f.text(600, 190, "secret routing, ahead", { size: 14, anchor: "end", tone: "shared", weight: 600 });
  f.text(100, 243, "slots", { size: 14, anchor: "end" });
  f.text(320, 290, T`slot $j$: $x_j = d_j + \langle c, S_j\rangle$, linear once $c$ is public`, { size: 14, anchor: "middle" });
});
