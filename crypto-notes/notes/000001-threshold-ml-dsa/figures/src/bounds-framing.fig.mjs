import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

// The challenge hash as a table: a row for each digest, a column for each value of w1.
export default figure({ alt: "The hash drawn as a table, twice. Signer j signed another message, so its challenge stands in the row of that message's digest. The framing party shows the aggregator a table with this value copied into the row of the listed message. The verifier reads the true table, skips this one cell, and accepts." }, (f) => {
  const S = 30, C = 7, rows = [T`$\mu_1$`, T`$\mu_2$`, T`$\mu_j$`, T`$\mu^\ast$`], own = [1, 5], col = 3, top = 150;
  const grid = (x0, patched) => {
    const cell = (r, c) => [x0 + c * S, top + r * (S + (0)) + (r === 3 ? 22 : 0)];
    rows.forEach((s, r) => { f.text(x0 - 10, cell(r, 0)[1] + S / 2, s, { anchor: "end", size: 17 });
      for (let c = 0; c < C; c++) { const [x, y] = cell(r, c); f.rect(x, y, S, S, { fill: "bg", stroke: "rule", sw: 1, r: 0, layer: "back" }); } });
    const fill = (r, c, s, o = {}) => { const [x, y] = cell(r, c); const b = f.rect(x + 1, y + 1, S - 2, S - 2, { fill: f.tone("public").fill, stroke: "public", sw: 1.5, r: 3, ...o }); if (s) f.text(b.cx, b.cy, s, { anchor: "middle", size: 16 }); return b; };
    own.forEach((c, r) => fill(r, c, T`$\tilde{c}_${r + 1}$`));
    const src = fill(3, col, T`$\tilde{c}$`);
    f.text(cell(0, col)[0] + S / 2, top - 14, T`$\mathbf{w}_1$`, { anchor: "middle", size: 16 });
    if (patched) { const b = fill(2, col, T`$\tilde{c}$`, { stroke: "ink", sw: 2.6 });
      f.arrow(src.top, b.bottom, { tone: "public", sw: 2, gap: 1 }); f.text(src.r + 8, src.t - 11, "copied", { size: SIZE.min, tone: "public", weight: 600 }); return b; }
    const [x, y] = cell(2, col), b = f.rect(x + 1, y + 1, S - 2, S - 2, { stroke: "ink", sw: 1.6, dash: "3 3", r: 3 });
    f.text(b.cx, b.b + 11, "skipped", { size: SIZE.min, anchor: "middle", weight: 600 });
    return b;
  };
  // The signer and its one signature.
  const p = f.party(60, 44, T`$j$`, { size: 17 }), sg = f.value(250, 44, T`$(\tilde{c}, \mathbf{z}, \mathbf{h})$`, "public", { size: 17 });
  f.arrow(p.right, sg.left, { label: T`signs $M^\ast$` });
  f.note(sg.r + 16, 44, T`valid for each digest whose row holds $\tilde{c}$ in column $\mathbf{w}_1$`, { width: 270 });

  f.panel(12, 88, 302, 230); f.panel(326, 88, 302, 230);
  f.text(28, 110, "What the aggregator sees", { weight: 600 }); f.text(342, 110, "What the verifier sees", { weight: 600 });
  grid(72, true); grid(386, false);

  const a = f.step(163, 372, "aggregator", { w: 150, tone: "stock" }), v = f.step(477, 372, "verifier", { w: 150, tone: "stock" });
  f.arrow([163, 318], a.top, { both: true }); f.arrow([477, 318], v.top, { both: true });
  f.arrow(a.right, v.left, { label: "aggregate", sw: 2 });
  const o = f.step(477, 440, T`accepts that $j$ signed $M_j$`, { dash: "4 3", weight: 600 });
  f.arrow(v.bottom, o.top);
  f.party(48, 372, "", { r: 15, corrupt: true }); f.note(28, 404, "The framing party runs it once, and changes one answer.", { v: "top", width: 270 });
});
