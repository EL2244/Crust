import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "Four lines of residues around the cell centre that the hash reads. The shaded box is the reach of a hint, and ticks are edges of cells. Under 55 hints the gap must mostly stay inside one cell. With a bitmap it may fill the box, but a wide cell pushes it off centre. Finer cells centre it in the same box, and a longer key widens the box by a third." }, (f) => {
  const X = (v) => 320 + v * 300 / 780, rows = [
    ["step 0: at most 55 hints", 523.8, 523.8, 29.6, "24,500"], ["step 1: a bitmap", 523.8, 523.8, 75.7, "73,900"],
    ["step 2: three bits, 64 cells", 523.8, 130.9, 117.6, "116,400"], ["step 3b: ten dropped bits, 48 cells", 698.4, 174.6, 156.7, "156,700"]];
  rows.forEach(([name, box, cell, dev, second], i) => {
    const y = 104 + i * 104, at = cell / 2;
    f.text(20, y - 78, name, { weight: 600, size: SIZE.small });
    f.text(620, y - 78, "second width " + second, { size: SIZE.small, color: "ink2", anchor: "end" });
    f.panel(X(-box), y - 58, X(box) - X(-box), 58, { tone: "public", r: 3, opacity: i ? 1 : 0.45 });
    if (!i) f.panel(X(-cell / 2), y - 58, X(cell / 2) - X(-cell / 2), 58, { tone: "public", r: 3 });
    for (let e = cell / 2; e < 780; e += cell) for (const s of [1, -1]) f.line([X(s * e), y - 7], [X(s * e), y + 7], { stroke: "ink3", sw: 1.2 });
    f.line([20, y], [620, y], { stroke: "ink2", sw: 1.2 });
    const pts = []; for (let t = -4.2; t <= 4.2001; t += 0.1) pts.push([X(at + t * dev), y - 52 * Math.exp(-t * t / 2)]);
    f.poly(pts, { stroke: "secret", sw: 2, open: true, layer: "top" });
    f.circle(X(0), y, 5.5, { fill: "ink", stroke: "bg", sw: 1.5, layer: "top" });
    f.circle(X(at), y, 5.5, { fill: "public", stroke: "bg", sw: 1.5, layer: "top" });
  });
  f.circle(28, 452, 5.5, { fill: "ink" }); f.note(40, 452, "hashed centre");
  f.circle(176, 452, 5.5, { fill: "public" }); f.note(188, 452, "opened $w$");
  f.line([290, 452], [312, 452], { stroke: "secret", sw: 2 }); f.note(320, 452, "gap");
  f.panel(384, 444, 24, 16, { tone: "public", r: 3 }); f.note(416, 452, "reach of a hint");
});
