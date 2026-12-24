import { figure } from "./kit.mjs";
export default figure({ alt: "Above: on a logarithmic scale the weight of a challenge is a straight line in its score, and a polynomial of degree 4 lies over it up to the cap. Below: six intervals with the lengths of this envelope lie on a line of length R, each with its weight shaded, and a secret point falls in the shaded part of the fourth." }, (f) => {
  const v = 0.171, a = [1.043, 1.018, 0.587, 0.169, 0.120], top = Math.log(60) + v / 2;
  const W = (x) => Math.exp(x - v / 2), P = (x) => a[0] + a[1] * x + a[2] * (x * x - v) + a[3] * (x ** 3 - 3 * v * x) + a[4] * (x ** 4 - 6 * v * x * x + 3 * v * v);
  const x0 = 92, x1 = 600, y0 = 232, y1 = 26, X = (x) => x0 + (x1 - x0) * (x + 2.5) / 7.2, Y = (w) => y0 - (y0 - y1) * (Math.log10(w) + 1.2) / 3.3;
  const pts = (g, s, t) => Array.from({ length: 121 }, (_, i) => { const x = s + (t - s) * i / 120; return [X(x), Y(g(x))]; });
  f.rect(X(-2 * Math.sqrt(v)), y1, X(2 * Math.sqrt(v)) - X(-2 * Math.sqrt(v)), y0 - y1, { fill: "panel", r: 0, layer: "back" });
  f.note(X(0), y1 + 14, "most scores", { anchor: "middle" });
  f.poly([...pts(P, -2.5, top), ...pts(W, -2.5, top).reverse()], { fill: "shared", opacity: 0.2, sw: 0 });
  f.line([x0, y0], [x1, y0], { stroke: "ink3", sw: 1.2 }); f.line([x0, y0], [x0, y1], { stroke: "ink3", sw: 1.2 });
  for (const w of [0.1, 1, 10, 100]) { f.line([x0 - 5, Y(w)], [x0, Y(w)], { stroke: "ink3", sw: 1.2 }); f.note(x0 - 10, Y(w), String(w), { anchor: "end" }); }
  for (const x of [-2, 0, 2, 4]) { f.line([X(x), y0], [X(x), y0 + 5], { stroke: "ink3", sw: 1.2 }); f.note(X(x), y0 + 18, String(x).replace("-", "−"), { anchor: "middle" }); }
  f.note(X(1), y0 + 42, "score, in nats", { anchor: "middle" });
  f.poly(pts(W, -2.5, 4.6), { open: true, stroke: "shared", sw: 2.4 });
  f.poly(pts(P, -2.5, 4.6), { open: true, stroke: "ink", sw: 1.8, dash: "6 4" });
  f.line([X(top), y0], [X(top), Y(60)], { stroke: "ink2", sw: 1.1, dash: "2 3" }); f.circle(X(top), Y(60), 4, { fill: "ink" });
  f.note(X(top) - 8, y0 - 16, "cap", { anchor: "end" });
  f.text(X(2.55), Y(3.1), "weight $W$", { tone: "shared", size: 16 });
  f.text(X(-2.38), Y(6.2), "envelope $P$", { size: 16 });

  const y = 372, h = 40, L = 40, u = 58, S = [[0.62, 0.82], [1.25, 1.42], [0.45, 0.72], [2.05, 2.4], [0.9, 1.08], [0.7, 0.9]], R = 560 / u;
  let s = 0.14;
  f.rect(L, y, u * R, h, { fill: "panel", r: 2 });
  S.forEach(([w, p], k) => { const x = L + u * s;
    f.rect(x, y, u * p, h, { fill: "shared", opacity: 0.3, r: 0 }); f.rect(x, y, u * w, h, { fill: "shared", opacity: 0.6, r: 0 });
    f.line([x, y - 4], [x, y + h + 4], { stroke: "ink", sw: 1.3 });
    if (k !== 3) f.note(x + u * p / 2, y + h + 18, "$P_" + (k + 1) + "$", { anchor: "middle" });
    else { f.brace([x, y + h + 6], [x + u * p, y + h + 6], "$P_4$"); f.text(x + u * 0.55, y + h / 2, "$W_4$", { anchor: "middle", size: 16 });
      const px = x + u * 1.45; f.arrow([px, y - 30], [px, y + h / 2 - 5], { color: "ink" }); f.circle(px, y + h / 2, 5, { fill: "ink", layer: "top" }); f.text(px, y - 42, "secret point $u$", { anchor: "middle", size: 16 }); }
    s += p; });
  f.line([L + u * s, y - 4], [L + u * s, y + h + 4], { stroke: "ink", sw: 1.3 });
  f.rect(L, y, u * R, h, { stroke: "ink2", sw: 1.3, r: 2 });
  f.note((L + u * s + L + u * R) / 2, y + h / 2, "none", { anchor: "middle" });
  f.note(L, y - 16, "0", { anchor: "middle" }); f.note(L + u * R, y - 16, "$R$", { anchor: "middle" });
  const ly = y + h + 66;
  f.rect(150, ly - 8, 22, 16, { fill: "shared", opacity: 0.7, r: 2 }); f.note(180, ly, "the response opens");
  f.rect(356, ly - 8, 22, 16, { fill: "shared", opacity: 0.3, r: 2 }); f.note(386, ly, "the exact test fails");
});
