import { figure } from "./kit.mjs";

// The cases told in ideas/across/patterns.md. u: the pattern or its cure is used. x: it breaks or limits a form.
const COLS = [["rime", "Rime"], ["joint", "Glaze, Pingo"], ["moulin", "Moulin, Serac,\nFrazil, Yedoma"], ["graupel", "Graupel"], ["gyre", "Gyre, Nunatak"], ["short", "short keys"], ["aggregate", "aggregates"], ["seed", "chain, seeds"], ["published", "published"]];
const GROUPS = [
  ["What hides a secret", [
    ["1", "wrap, or stay short", ["", "u", "ux", "", "u", "", "u", "", "ux"], 0],
    ["2", "the carry", ["u", "u", "u", "u", "u", "u", "", "ux", "u"], 0],
    ["3", "wide noise is uniform", ["u", "", "u", "u", "x", "", "", "", ""], 0],
    ["4", "attack equals simulator", ["u", "u", "u", "", "", "ux", "", "", "u"], 1],
    ["5", "two multipliers", ["x", "ux", "ux", "x", "x", "ux", "", "", "ux"], 0]]],
  ["When it is bound", [
    ["6", "fix first, toss after", ["u", "u", "ux", "ux", "u", "u", "", "ux", ""], 1],
    ["7", "an abort is a reroll", ["x", "x", "x", "x", "x", "", "", "ux", ""], 1],
    ["8", "open only what is dead", ["u", "", "ux", "u", "u", "u", "", "", ""], 0],
    ["9", "expand, or spend a supply", ["", "ux", "ux", "ux", "", "u", "", "ux", "u"], 1]]],
  ["Who is there", [
    ["10", "list, sum or compute", ["ux", "ux", "u", "", "", "u", "", "ux", ""], 0],
    ["11", "spare parties", ["ux", "ux", "ux", "", "ux", "ux", "", "", ""], 1],
    ["12", "late looks like corrupt", ["", "", "", "", "ux", "u", "", "ux", ""], 1],
    ["13", "derive it, or forget it", ["u", "", "u", "u", "ux", "ux", "", "ux", "u"], 1]]],
  ["What a proof may plant", [
    ["14", "a standard secret inside", ["ux", "ux", "ux", "ux", "u", "u", "", "", ""], 0],
    ["15", "guess, or spread", ["ux", "u", "ux", "ux", "u", "u", "u", "", "ux"], 1],
    ["16", "the unseen accept bit", ["u", "", "ux", "u", "", "ux", "", "u", "u"], 0]]],
];

export default figure({ alt: "A grid of sixteen patterns against nine families of designs, with Serac, Frazil and Yedoma in Moulin's family and Nunatak in Gyre's. It marks where this note shows the pattern or its cure in use, where the pattern breaks or limits a form, and where a lower bound rests on it." }, (f) => {
  const x0 = 20, head = 213, cw = 39.5, top = 130, rh = 29, xs = COLS.map((_, j) => x0 + head + cw * (j + 0.5)), xb = x0 + head + cw * COLS.length + 17;
  COLS.forEach(([fam, name], j) => name.split("\n").forEach((s, i, all) => { const w = f.measure(s, { size: 15, weight: 600 }).w;
    f.text(xs[j] + 18 * (i - (all.length - 1) / 2), top - 12 - w / 2, s, { size: 15, weight: 600, anchor: "middle", rotate: -90, tone: fam === "published" ? undefined : fam }); }));
  { const w = f.measure("a bound", { size: 15, weight: 600 }).w; f.text(xb, top - 12 - w / 2, "a bound", { size: 15, weight: 600, anchor: "middle", rotate: -90 }); }
  let y = top;
  for (const [title, rows] of GROUPS) {
    const h = 30 + rh * rows.length + 4;
    f.panel(x0 - 6, y, 612, h);
    f.text(x0 + 4, y + 17, title, { size: 15, weight: 700 });
    rows.forEach(([k, name, cells, bound], i) => { const cy = y + 30 + rh * (i + 0.5);
      f.text(x0 + 21, cy, k, { size: 15, color: "ink2", anchor: "end" }); f.text(x0 + 29, cy, name, { size: 15 });
      cells.forEach((c, j) => { const fam = COLS[j][0], both = c.length === 2;
        if (c.includes("u")) f.marker(xs[j] - (both ? 8 : 0), cy, fam, { r: 5.6 });
        if (c.includes("x")) { const cx = xs[j] + (both ? 8 : 0), d = 4.2; f.line([cx - d, cy - d], [cx + d, cy + d], { stroke: "ink", sw: 2.2 }); f.line([cx - d, cy + d], [cx + d, cy - d], { stroke: "ink", sw: 2.2 }); }
        if (!c) f.circle(xs[j], cy, 1.3, { fill: "ink3", sw: 0 }); });
      if (bound) { f.rect(xb - 11, cy - 9, 22, 18, { fill: f.hatch(), r: 3, opacity: 0.75 }); f.rect(xb - 11, cy - 9, 22, 18, { stroke: "ink2", sw: 1, r: 3 }); } });
    y += h + 8;
  }
  const ly = y + 12, d = 4.6;
  f.marker(x0 + 8, ly, "moulin", { r: 6 }); f.note(x0 + 22, ly, "it or its cure is used");
  f.line([x0 + 196 - d, ly - d], [x0 + 196 + d, ly + d], { stroke: "ink", sw: 2.2 }); f.line([x0 + 196 - d, ly + d], [x0 + 196 + d, ly - d], { stroke: "ink", sw: 2.2 }); f.note(x0 + 210, ly, "breaks or limits a form");
  f.rect(x0 + 404, ly - 9, 22, 18, { fill: f.hatch(), r: 3, opacity: 0.75 }); f.rect(x0 + 404, ly - 9, 22, 18, { stroke: "ink2", sw: 1, r: 3 }); f.note(x0 + 434, ly, "a lower bound");
});
