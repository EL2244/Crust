import { figure } from "./kit.mjs";

export default figure({ alt: "Two quorums of 17 that share 16 corrupt parties put two challenges on one prepared nonce, which gives the key. Under tied quorums, silence halves the nine other parties three times before a batch signs." }, (f) => {
  const X = 20, W = 600;

  // The tie.
  let y = 14;
  f.panel(X, y, W, 196);
  f.head(X + 18, y + 24, "Two quorums, one nonce", { size: 16 });
  const cy = y + 92;
  f.rect(X + 110, cy - 40, 250, 72, { stroke: "shared", r: 36, sw: 2 });
  f.rect(X + 240, cy - 32, 250, 72, { stroke: "shared", r: 36, sw: 2 });
  f.party(X + 160, cy - 2, "A", { r: 17 });
  f.party(X + 300, cy, "16", { r: 22, corrupt: true });
  f.party(X + 440, cy + 4, "B", { r: 17 });
  f.text(X + 62, cy - 4, "$\\mathbf{y} + c\\mathbf{s}_1$", { anchor: "middle" });
  f.text(X + 544, cy + 4, "$\\mathbf{y} + c'\\mathbf{s}_1$", { anchor: "middle" });
  f.text(X + 300, y + 164, "the difference $(c - c')\\mathbf{s}_1$ gives the key", { anchor: "middle", size: 15 });

  // The halving.
  y = 226;
  f.panel(X, y, W, 268);
  f.head(X + 18, y + 24, "Sixteen parties always run; of the other nine, eight fall silent", { size: 16 });
  const rows = [[9, 5, 4], [4, 3, 2], [2, 2, 1], [1, 1, 1]], x0 = X + 128, dx = 31;
  rows.forEach(([live, need, run], i) => { const yy = y + 66 + 46 * i;
    f.text(X + 18, yy, "batch " + (i + 1), { size: 15 });
    for (let k = 0; k < 9; k++) {
      if (k < run) f.circle(x0 + dx * k, yy, 10, { fill: "ink2" });
      else if (k < live) f.circle(x0 + dx * k, yy, 10, { stroke: "ink2", sw: 2 });
      else f.circle(x0 + dx * k, yy, 4, { fill: "ink3" }); }
    f.text(x0 + dx * 9 + 4, yy, "needs " + need + " of " + live, { size: 15 });
    f.text(X + W - 18, yy, run < need ? "blocked" : "**signs**", { size: 15, anchor: "end", color: run < need ? "ink2" : "public" }); });
  const ly = y + 244;
  f.circle(x0, ly, 7, { fill: "ink2" }); f.note(x0 + 14, ly, "runs", { size: 14 });
  f.circle(x0 + 90, ly, 7, { stroke: "ink2", sw: 2 }); f.note(x0 + 104, ly, "falls silent now", { size: 14 });
  f.circle(x0 + 250, ly, 4, { fill: "ink3" }); f.note(x0 + 262, ly, "known to be silent", { size: 14 });
});
