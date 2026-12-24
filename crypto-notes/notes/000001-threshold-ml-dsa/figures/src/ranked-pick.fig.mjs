import { figure } from "./kit.mjs";
export default figure({ alt: "Three challenges as bars of heights 1.2, 0.5 and 0.8, and three columns with caps 2.0, 1.1 and 0.7. At each height the passing challenges fill the columns in order, so each covers an area equal to its height." }, (f) => {
  const y0 = 300, u = 110, W = 62, H = [1.2, 0.5, 0.8], cap = [2.0, 1.1, 0.7], tone = ["shared", "secret", "public"], Y = (h) => y0 - u * h;
  f.head(125, 22, "three challenges", { anchor: "middle" }); f.head(455, 22, "three ranks", { anchor: "middle" });
  H.forEach((h, k) => { const x = 30 + k * (W + 6); f.rect(x, Y(h), W, u * h, { fill: tone[k], opacity: 0.45, r: 2 }); f.text(x + W / 2, Y(0.22), String(h), { anchor: "middle", size: 15 }); f.note(x + W / 2, y0 + 18, "$k = " + (k + 1) + "$", { anchor: "middle" }); });
  f.note(125, y0 + 44, "height $e^{\\theta_k}$", { anchor: "middle" });
  const X = (i) => 340 + i * (W + 18), seg = [[[0, 1.2, 0]], [[0, 0.5, 1], [0.5, 0.8, 2]], [[0, 0.5, 2]]];
  cap.forEach((c, i) => { f.rect(X(i), Y(c), W, u * c, { stroke: "ink2", sw: 1.4, r: 2 });
    seg[i].forEach(([a, b, k]) => { f.rect(X(i), Y(b), W, u * (b - a), { fill: tone[k], opacity: 0.45, r: 0 }); f.text(X(i) + W / 2 + (a > 0 ? 14 : 0), Y(a > 0 ? 0.72 : 0.22), String(k + 1), { anchor: "middle", size: 16, weight: 600 }); });
    f.note(X(i) + W / 2, y0 + 18, "$i = " + (i + 1) + "$", { anchor: "middle" }); f.note(X(i) + W / 2, Y(c) - 12, "cap " + c.toFixed(1), { anchor: "middle" }); });
  f.note(X(0) + W / 2, Y(1.6), "no pick", { anchor: "middle" });
  f.line([24, Y(0.6)], [600, Y(0.6)], { stroke: "ink", sw: 1.2, dash: "5 4" }); f.circle(X(1) + 12, Y(0.6), 5, { fill: "ink" });
  f.text(286, Y(0.6) - 13, "$e^{-E}$", { anchor: "middle", size: 16 });
  f.note(455, y0 + 44, "a uniform point under the caps", { anchor: "middle" });
});
