import { figure, SIZE } from "./kit.mjs";
import { numberline } from "./charts.mjs";

export default figure({ alt: "Two coefficients of w on a line cut into rounding intervals. The verifier's value lies a small gap away from w. For the first coefficient it stays in the interval of w and needs no hint. For the second it crosses an edge, and one hint bit carries it back." }, (f) => {
  const x = 20, w = 600, one = (y, at, gap, words) => {
    const L = numberline(f, { x, y, w, min: -0.35, max: 2.35, cells: 1, offset: 0, h: 44 });
    const a = L.px(at), b = L.px(at + gap);
    f.circle(a, y, 6.5, { fill: "public", stroke: "bg", sw: 1.5, layer: "top" });
    f.circle(b, y, 6, { fill: "bg", stroke: "ink", sw: 2, layer: "top" });
    f.arrow([a, y - 8], [b, y - 8], { bend: -0.45, color: "ink", gap: 2, sw: 1.5 });
    f.text(a + 4, y + 28, words ? "opened $w$" : "$w$", { tone: "public", anchor: "end", v: "top" });
    f.text(b - 6, y + 28, words ? "$w - z' + ct_0$, the verifier's value" : "$w - z' + ct_0$", { v: "top" });
    return L; };
  f.text(x, 26, "no edge in the gap: hint bit 0", { weight: 600, size: SIZE.small });
  const A = one(96, 0.38, 0.24, true);
  f.brace([A.px(1), 96 - 24], [A.px(2), 96], "one value of $w_1$, width $2\\gamma_2$", { flip: true });
  f.note((A.px(0.38) + A.px(0.62)) / 2, 96 - 30, "gap", { anchor: "middle", v: "bottom", color: "ink" });
  f.text(x, 196, "an edge in the gap: hint bit 1", { weight: 600, size: SIZE.small });
  const B = one(262, 0.86, 0.26, false);
  f.line([B.px(1), 262 - 30], [B.px(1), 262 + 22], { stroke: "ink", sw: 2.25 });
  f.arrow([B.px(1.5), 262 - 27], [B.px(0.5), 262 - 27], { bend: 0.17, tone: "public", sw: 2, gap: 0 });
  f.text(B.px(1.5) + 10, 262 - 36, "the hint moves the high bits back", { tone: "public", size: SIZE.small, weight: 600, width: 180, v: "bottom" });
});
