import { figure, SIZE, OBSTACLE as O } from "./kit.mjs";
export default figure({ alt: "The five steps of signing run inside one encrypted box that each party evaluates alone. Beside each step stands a lower bound and the hypothesis that fails: no party holds a nonce piece, nothing is prepared, nobody queries the hash, nobody refuses, and no rejected response opens. One decryption share leaves the box, and any T shares give a standard signature." }, (f) => {
  const x = 128, y0 = 104, dy = 66;
  const m = f.value(76, 30, "$\\mu$", "public", { w: 64 }), k = f.value(184, 30, "key", "encrypted", { w: 92 });
  f.panel(24, y0 - 36, 208, 5 * dy + 8, { tone: "encrypted" });
  const rows = [["nonce $\\mathbf{y}$", "pass rates multiply", "no local pieces", O.short], ["commitment $\\mathbf{w}_1$", "two thresholds", "nothing prepared", O.rounding],
    ["hash", "one round", "no hash query", O.hash], ["tests", "refusals", "nobody refuses", O.reject], ["release $\\mathbf{z}$", "keys leak", "rejects stay shut", O.reject]];
  f.note(342, y0 - 52, "lower bound", { anchor: "middle" }); f.note(536, y0 - 52, "why it misses", { anchor: "middle" });
  let prev = null;
  rows.forEach((r, i) => {
    const cy = y0 + i * dy, s = f.step(x, cy, r[0], { w: 160, hard: i === 4 ? undefined : r[3] });
    if (prev) f.arrow(prev.bottom, s.top, { tone: "encrypted" }); else { f.arrow(m.bottom, [76, s.t], { tone: "public" }); f.arrow(k.bottom, [184, s.t], { tone: "encrypted" }); }
    prev = s;
    f.rect(256, cy - 20, 14, 40, { fill: f.hatch(), stroke: "ink2", sw: 1, r: 2 });
    f.text(280, cy, r[1], { size: SIZE.small });
    f.arrow([432, cy], [456, cy], { color: "ink3" });
    f.text(464, cy, r[2], { size: SIZE.small, weight: 600, tone: "encrypted" });
  });
  const out = f.value(x, y0 + 5 * dy + 22, "one share", "public", { w: 130 });
  f.arrow(prev.bottom, out.top, { tone: "public" });
  const sig = f.value(400, out.cy, "standard signature", "stock", { w: 176 });
  f.arrow(out.right, sig.left, { label: "any $T$" });
});
