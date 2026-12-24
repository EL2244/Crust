import { figure, SIZE } from "./kit.mjs";
// The vector that the early test projects, with the anchor's part on the right. Bar heights are drawn, not computed.
const noise = (k) => { const x = Math.sin(k * 127.1 + 311.7) * 43758.5453; return x - Math.floor(x); };
export default figure({ alt: "Two rows of bars show the vector that the early test projects. Its left part is the samples less the committed shares times fresh vectors, and its right part is the anchor less the committed shares times its fixed matrix. Top: the committed shares sum to the key, and all bars are short. Bottom: they miss the key by an offset. The cheaters keep the left part short, but the right part is long, so the test fails." }, (f) => {
  const small = (x, y, s, o) => f.text(x, y, s, { size: SIZE.small, ...o }), n1 = 26, n2 = 26, u = 10.4, X1 = 40, X2 = X1 + n1 * u + 22, R = X2 + n2 * u;
  const row = (Y, head, long, verdict, tone) => { const B = Y + (long ? 150 : 96), h = 84, th = B - 26;
    f.panel(12, Y, 616, B - Y + 54); f.text(28, Y + 26, head, { weight: 600 }); f.text(612, Y + 26, verdict, { anchor: "end", weight: 600, tone });
    for (let k = 0; k < n1; k++) { const v = 5 + 15 * noise(k + Y); f.rect(X1 + k * u, B - v, 6.4, v, { fill: "secret", r: 1 }); }
    for (let k = 0; k < n2; k++) { const v = long ? 10 + (h - 10) * noise(k + 77) : 3 + 5 * noise(k + 50); f.rect(X2 + k * u, B - v, 6.4, v, { fill: long ? "ink2" : "shared", r: 1 }); }
    f.line([X1 - 10, B], [R + 4, B], { stroke: "ink3" }); f.line([X1 - 10, th], [R + 4, th], { stroke: "ink", dash: "5 4", sw: 1.4, layer: "top" });
    small(X1 - 8, th - 12, "short");
    f.brace([X1, B + 6], [X1 + n1 * u - 4, B + 6], "new samples: $\\mathsf{ct} - \\langle\\mathsf{a}, \\sigma\\rangle$");
    f.brace([X2, B + 6], [R - 4, B + 6], "anchor: $\\mathsf{t}' - \\mathsf{A}'\\sigma$"); return B; };
  row(12, "committed shares sum to $\\sigma = \\mathsf{sk}$", false, "passes", "public");
  const B = row(174, "they sum to $\\sigma = \\mathsf{sk} + \\xi$", true, "fails", "secret");
  f.note(X1 + n1 * u / 2, B - 62, "cheaters fit their samples to $\\sigma$", { anchor: "middle" });
});
