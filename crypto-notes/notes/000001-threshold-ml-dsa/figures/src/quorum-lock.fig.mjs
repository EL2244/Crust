import { figure, SIZE } from "./kit.mjs";
export default figure({ alt: "Each voter reveals one row of a polynomial in two variables that depends on its message. Five rows for one message fix the row of keys at zero. Rows for different messages do not combine, so the keys stay hidden." }, (f) => {
  const cell = 26, cols = 7, rowH = 30, top = 112;
  const grid = (x, title, votes, open) => {
    f.text(x + 24 + cols * cell / 2, 24, title, { weight: 600, anchor: "middle" });
    const ky = 66, kt = open ? "public" : "secret";
    for (let j = 0; j < cols; j++) { f.rect(x + 24 + j * cell, ky - 11, cell - 4, 22, { fill: f.tone(kt).fill, stroke: kt, sw: 1.3, r: 4, dash: open ? undefined : "3 3" }); if (!open) f.text(x + 24 + j * cell + (cell - 4) / 2, ky, "?", { size: SIZE.min, anchor: "middle", tone: kt }); else f.sign(x + 24 + j * cell + (cell - 4) / 2, ky, "public", 4.5); }
    f.text(x + 8, ky, "0", { size: SIZE.min, color: "ink2", anchor: "middle" });
    f.text(x + 30 + cols * cell, ky, open ? "keys open" : "keys shut", { size: SIZE.small, weight: 600, tone: kt });
    votes.forEach((v, i) => { const y = top + i * rowH;
      f.party(x + 8, y, String(i + 1), { r: 11, size: SIZE.min, corrupt: v === "c", idle: !v });
      for (let j = 0; j < cols; j++) { const bx = x + 24 + j * cell;
        if (v === "c") f.rect(bx, y - 11, cell - 4, 22, { fill: "ink3", r: 4, opacity: 0.8 });
        else if (v) f.rect(bx, y - 11, cell - 4, 22, { fill: v[0], r: 4, opacity: 0.85 });
        else f.rect(bx, y - 11, cell - 4, 22, { stroke: "rule", sw: 1.2, r: 4 }); }
      if (v === "c") { if (i === 0) f.note(x + 30 + cols * cell, y + rowH / 2, "corrupt"); } else if (v) f.text(x + 30 + cols * cell, y, v[1], { size: SIZE.small, tone: v[0] }); });
    if (open) f.arrow([x + 24 + cols * cell / 2 - 2, top - 13], [x + 24 + cols * cell / 2 - 2, ky + 12], { tone: "public", sw: 2.2, gap: 1 });
  };
  const m = ["public", "$M$"], n = ["budget", "$M'$"];
  grid(16, "five rows for $M$", ["c", "c", m, m, m, null, null], true);
  grid(338, "four rows for each", ["c", "c", m, m, n, n, null], false);
  f.line([321, 14], [321, top + 7 * rowH - 12], { stroke: "rule", sw: 1.5 });
});
