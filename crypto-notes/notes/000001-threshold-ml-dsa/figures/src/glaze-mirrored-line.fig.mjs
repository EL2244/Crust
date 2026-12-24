import { figure } from "./kit.mjs";
export default figure({ alt: "Three rows show one line with four intervals. In the first row the sign is plus, and a coarse test moves each end by a known shift. In the second the sign is minus, and each end moves the other way. In the third row, the mean of both, each interval has its true length." }, (f) => {
  const L = 96, u = 52, h = 34, R = 9.8, S = [1.7, 3.1, 5.6, 7.0], x = [0.38, -0.3, 0.2, -0.42], Y = [58, 150, 254];
  const row = (y, sign, label) => {
    f.rect(L, y, u * R, h, { fill: "panel", r: 2 });
    let a = 0;
    S.forEach((s, k) => { const b = s + sign * x[k];
      f.rect(L + u * a, y, u * (b - a), h, { fill: "shared", opacity: k % 2 ? 0.62 : 0.34, r: 0 });
      f.line([L + u * b, y - 4], [L + u * b, y + h + 4], { stroke: "ink", sw: 1.5 });
      if (sign) f.arrow([L + u * s, y + h + 13], [L + u * b, y + h + 13], { color: "public" });
      else f.text(L + u * (a + b) / 2, y + h / 2, "$W_" + (k + 1) + "$", { anchor: "middle", size: 16 });
      a = b; });
    f.rect(L, y, u * R, h, { stroke: "ink2", sw: 1.3, r: 2 });
    f.note(L + u * (a + R) / 2, y + h / 2, "none", { anchor: "middle" });
    f.text(L - 12, y + h / 2, label, { anchor: "end", size: 16 });
  };
  for (const s of S) f.line([L + u * s, Y[0] - 14], [L + u * s, Y[2] + h + 4], { stroke: "ink3", sw: 1.1, dash: "3 4", layer: "back" });
  S.forEach((s, k) => f.note(L + u * s, Y[0] - 28, "$S_" + (k + 1) + "$", { anchor: "middle" }));
  f.note(L, Y[0] - 28, "0", { anchor: "middle" }); f.note(L + u * R, Y[0] - 28, "$R$", { anchor: "middle" });
  row(Y[0], 1, "$\\sigma = +1$"); row(Y[1], -1, "$\\sigma = -1$"); row(Y[2], 0, "mean");
  f.arrow([200, Y[2] + h + 36], [226, Y[2] + h + 36], { color: "public" }); f.note(236, Y[2] + h + 36, "a shift that the adversary knows");
});
