import { figure } from "./kit.mjs";
export default figure({ alt: "For degrees 1, 2 and 3, the reach of the alternating sum against the modulus q, and the share of the variance that the weakest of 17 parties can hide: at most 1/17, at most 2/17, and all of it for a parity once the sum reaches q." }, (f) => {
  const x0 = 166, xq = 374, b0 = 420, bw = 200, ys = [96, 166, 236], T = 17;
  f.note((x0 + xq) / 2, 26, "reach of the alternating sum", { anchor: "middle" });
  f.note(b0 + bw / 2, 26, "hidden by the weakest of 17", { anchor: "middle" });
  f.line([xq, 68], [xq, 262], { stroke: "ink", sw: 1.5, dash: "4 4", layer: "top" });
  f.text(xq, 52, "$q$", { anchor: "middle" });
  f.text(x0, 52, "$0$", { anchor: "middle" });
  const names = ["sum of pieces", "products of two", "products of three"];
  ys.forEach((y, i) => {
    const D = i + 1, len = (xq - x0) * (2 ** D * 2 ** 20) / 8380417, wraps = D === 3;
    f.text(20, y - 10, "$D = " + D + "$");
    f.note(20, y + 12, names[i]);
    f.line([x0, y + 14], [xq + 16, y + 14], { stroke: "ink3", sw: 1 });
    f.line([x0, y - 14], [x0, y + 14], { stroke: "ink3", sw: 1 });
    f.rect(x0, y - 10, wraps ? len + 4 : len, 20, { fill: f.tone("stock").fill, stroke: "stock", sw: 1.3, r: 2 });
    f.text(wraps ? x0 + len / 2 : x0 + len + 8, y, "$" + 2 ** D + "W$", { anchor: wraps ? "middle" : "start", size: 15 });
    const share = wraps ? 1 : D / T;
    if (!wraps) f.rect(b0, y - 12, bw, 24, { fill: f.hatch(), r: 2, opacity: 0.55 });
    f.rect(b0, y - 12, bw * share, 24, { fill: wraps ? f.tone("secret").fill : "secret", stroke: "secret", sw: 1.3, r: 2 });
    f.rect(b0, y - 12, bw, 24, { stroke: wraps ? "secret" : "ink2", sw: 1.3, r: 2 });
    if (wraps) f.text(b0 + bw / 2, y, "all of it, for a parity", { anchor: "middle", size: 15, tone: "secret" });
    else f.text(b0 + bw * share + 12, y, "at most " + D + "/17", { size: 15, halo: true });
  });
});
