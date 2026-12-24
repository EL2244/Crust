import { figure } from "./kit.mjs";

export default figure({ alt: "A key has an 18 by 2 matrix, a signature is a 2 by 6 matrix of digit polynomials, and their product is a digest of 107 polynomials." }, (f) => {
  const u = 15, top = 52;
  const grid = (x, y, rows, cols, tone, skip) => { const t = f.tone(tone);
    for (let i = 0; i < rows; i++) for (let j = 0; j < cols; j++) { const off = skip && skip(i, j);
      f.rect(x + j * u + 1, y + i * u + 1, u - 2, u - 2, off ? { stroke: "ink3", sw: 1, dash: "2 2", r: 2 } : { fill: t.fill, stroke: t.line, sw: 1, r: 2 }); }
    return { l: x, r: x + cols * u, t: y, b: y + rows * u, cx: x + cols * u / 2, cy: y + rows * u / 2 }; };
  const low = top + 16 * u + 10, corner = (i, j) => i === 1 && j === 5;
  f.text(42, top + 9 * u, "$\\displaystyle\\sum_j$", { anchor: "middle", size: 22 });
  const G = grid(130, top, 16, 2, "public"), G2 = grid(130, low, 2, 2, "encrypted");
  f.text(G.l - 10, G.cy, "$\\mathbf{G}_j$", { anchor: "end" }); f.text(G2.l - 10, G2.cy, "$\\mathbf{G}'_j$", { anchor: "end" });
  f.text(196, top + 9 * u, "$\\times$", { anchor: "middle", color: "ink2", size: 20 });
  const Xj = grid(228, top + 8 * u, 2, 6, "stock", corner);
  f.text(Xj.cx, Xj.t - 8, "$\\mathbf{X}_j$", { anchor: "middle", v: "bottom" });
  f.text(364, top + 9 * u, "$\\approx$", { anchor: "middle", color: "ink2", size: 20 });
  const D = grid(398, top, 16, 6, "public"), D2 = grid(398, low, 2, 6, "encrypted", corner);
  f.text(D.r + 10, D.cy, "$\\mathsf{D}$"); f.text(D2.r + 10, D2.cy, "$\\mathsf{D}'$");
  f.note(D.r + 36, D.cy, "96 cells"); f.note(D2.r + 36, D2.cy, "11 cells");
  f.note(G.cx, top - 12, "key $j$", { anchor: "middle", v: "bottom", weight: 600 });
  f.note(Xj.cx, top - 12, "signature $j$", { anchor: "middle", v: "bottom", weight: 600 });
  f.note(D.cx, top - 12, "digest", { anchor: "middle", v: "bottom", weight: 600 });
  f.note(Xj.cx, Xj.b + 10, "11 digit\npolynomials", { anchor: "middle", v: "top" });
  f.note(G.cx, G2.b + 10, "46-bit coefficients", { anchor: "middle", v: "top" });
  f.note(D.cx, D2.b + 10, "top 24 bits kept", { anchor: "middle", v: "top" });
});
