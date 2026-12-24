import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Each party's answer split into a secret top digit, revealed in its vote, and a low digit published ahead. The low digits' weighted sum gives a public carry, so the weighted top digits give the view's value modulo P, except when its low digit lies in a thin zone near 0 or G." }, (f) => {
  const x0 = 150, wt = 150, wl = 250, h = 34, y0 = 48, gap = 46;
  const sec = f.tone("secret"), pub = f.tone("public"), ob = f.tone("obstacle");
  f.text(x0 + wt / 2, 20, T`top digit $\mathsf{t}_i$`, { anchor: "middle", size: SIZE.small, weight: 600, tone: "secret" });
  f.text(x0 + wt + wl / 2, 20, T`low digit $o_i$, published ahead`, { anchor: "middle", size: SIZE.small, weight: 600, tone: "public" });
  ["party 1", "party 2", "party $T$"].forEach((s, k) => {
    const y = y0 + k * gap;
    f.text(x0 - 14, y + h / 2, s, { anchor: "end", size: SIZE.small });
    f.rect(x0, y, wt, h, { fill: sec.fill, stroke: sec.line, r: 4 });
    f.rect(x0 + wt, y, wl, h, { fill: pub.fill, stroke: pub.line, r: 4 });
    f.text(x0 + wt / 2, y + h / 2, "in its vote", { anchor: "middle", size: SIZE.min, color: "ink2" });
    f.text(x0 + wt + wl + 12, y + h / 2, T`$\times \gamma_i$`, { size: SIZE.small });
  });
  const ys = y0 + 3 * gap + 14;
  f.line([x0, ys - 12], [x0 + wt + wl, ys - 12], { stroke: "ink3" });
  const top = f.rect(x0, ys, wt, h, { fill: sec.fill, stroke: sec.line, r: 4 });
  f.text(top.cx, top.cy, T`$\sum \gamma_i \mathsf{t}_i$`, { anchor: "middle", size: SIZE.small });
  const low = f.rect(x0 + wt, ys, wl, h, { fill: pub.fill, stroke: pub.line, r: 4 });
  f.text(low.cx, low.cy, T`$L_S = \sum \gamma_i o_i$, public`, { anchor: "middle", size: SIZE.small });
  const res = f.rect(x0, ys + 86, wt, h, { fill: "panel", stroke: "ink", r: 4, sw: 2.25 });
  f.text(res.cx, res.cy, T`value mod $P$`, { anchor: "middle", size: SIZE.small, weight: 600 });
  f.arrow([top.cx, top.b + 2], [res.cx, res.t - 2], { color: "ink2" });
  f.arrow([low.cx, low.b + 2], [res.r + 4, res.cy], { via: [[low.cx, res.cy]], color: "ink2" });
  f.text(low.cx + 10, low.b + 32, T`carry $\lfloor L_S/G \rfloor$`, { size: SIZE.small });
  const yl = res.b + 64, L = 40, W = 560, Tz = 60;
  f.line([L, yl], [L + W, yl], { stroke: "ink2" });
  f.rect(L, yl - 8, Tz, 16, { fill: ob.fill, stroke: ob.line, r: 2 }); f.rect(L + W - Tz, yl - 8, Tz, 16, { fill: ob.fill, stroke: ob.line, r: 2 });
  f.text(L, yl + 22, "$0$", { anchor: "middle", size: SIZE.small }); f.text(L + W, yl + 22, "$G$", { anchor: "middle", size: SIZE.small });
  f.text(L + W / 2, yl - 24, T`the value's low digit: outside the zone, every quorum reads the same value`, { anchor: "middle", size: SIZE.small });
  f.text(L + Tz + 6, yl + 22, T`zone, width $\Gamma^\ast$`, { size: SIZE.min, color: "ink2" });
  f.text(L + W - Tz - 6, yl + 22, T`zone, width $\Gamma^\ast$`, { anchor: "end", size: SIZE.min, color: "ink2" });
});
