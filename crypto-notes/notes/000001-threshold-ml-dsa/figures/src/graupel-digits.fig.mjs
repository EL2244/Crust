import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "A false report differs from the true value by delta, written in base P with four digits. The lowest nonzero digit picks the term of the lock that leads. That term is an LWE sample modulo P in its own secret. Terms to its right are integers and vanish modulo 1, and terms to its left come from other, independent secrets." }, (f) => {
  const dx0 = 24, dw = 36, mx0 = 236, cw = 96, y0 = 112, rh = 66;
  f.text(dx0 + 2 * dw, 30, T`digits of $\delta = v - v'$`, { anchor: "middle", weight: 600, size: 15 });
  f.text(mx0 + 2 * cw, 30, T`terms $P^j\,\mathbf{B}_j\mathbf{g}_j \cdot \delta/P^4$ mod 1`, { anchor: "middle", weight: 600, size: 15 });
  for (let c = 0; c < 4; c++) {
    f.text(dx0 + (c + 0.5) * dw, y0 - 44, T`$P^${3 - c}$`, { anchor: "middle", size: 15, color: "ink2" });
    f.text(mx0 + (c + 0.5) * cw, y0 - 44, T`$\mathbf{g}_${c}$`, { anchor: "middle", size: 17 });
  }
  for (let k = 0; k < 4; k++) {
    const y = y0 + k * rh, lead = 3 - k;
    for (let c = 0; c < 4; c++) {
      const x = dx0 + c * dw, t = f.tone("obstacle");
      f.rect(x + 2, y - 17, dw - 4, 34, { fill: c === lead ? "ink" : c < lead ? t.fill : "bg", stroke: c === lead ? "ink" : "ink3", sw: 1.2, r: 4 });
      f.text(x + dw / 2, y, c === lead ? T`$\delta'$` : c < lead ? T`$\ast$` : "$0$", { anchor: "middle", size: 16, color: c === lead ? "bg" : "ink2" });
      const X = mx0 + c * cw, e = f.tone("encrypted");
      if (c === lead) { f.rect(X + 3, y - 25, cw - 6, 50, { fill: e.line, stroke: e.line, r: 6 }); f.text(X + cw / 2, y, T`$\delta'\mathbf{B}_${c}\mathbf{g}_${c}/P$`, { anchor: "middle", size: 15, color: e.on }); }
      else if (c < lead) { f.rect(X + 3, y - 25, cw - 6, 50, { fill: e.fill, stroke: e.line, sw: 1, r: 6 }); f.text(X + cw / 2, y, T`$\cdots/P^${4 - c - k}$`, { anchor: "middle", size: 15, tone: "encrypted" }); }
      else { f.rect(X + 3, y - 25, cw - 6, 50, { stroke: "ink3", sw: 1, dash: "3 4", r: 6 }); f.text(X + cw / 2, y, "$0$", { anchor: "middle", size: 16, color: "ink2" }); }
    }
    f.arrow([dx0 + 4 * dw + 6, y], [mx0 - 4, y], { color: "ink3" });
  }
  const yb = y0 + 3 * rh + 44;
  f.line([dx0, yb - 10], [mx0 + 4 * cw, yb - 10], { stroke: "rule", sw: 1 });
  for (let c = 0; c < 4; c++) f.text(mx0 + (c + 0.5) * cw, yb + 8, T`digit $${3 - c}$ of $v'$`, { anchor: "middle", size: 14, color: "ink2" });
  f.text(mx0 - 10, yb + 8, T`$\mathbf{B}_j$ is hashed from`, { anchor: "end", size: 14, color: "ink2" });
  const ly = yb + 48, key = (x, o, s) => { f.rect(x, ly - 8, 22, 16, { r: 3, ...o }); return f.note(x + 30, ly, s); }, e = f.tone("encrypted");
  const k1 = key(24, { fill: e.line }, T`leads: LWE mod $P$`), k2 = key(k1.r + 22, { fill: e.fill, stroke: e.line, sw: 1 }, "other secrets"); key(k2.r + 22, { stroke: "ink3", sw: 1, dash: "3 4" }, "an integer, so it vanishes");
});
