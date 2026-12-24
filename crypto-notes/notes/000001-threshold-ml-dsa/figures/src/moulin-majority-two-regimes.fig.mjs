import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "A run splits at the commit point. Before it a failed batch is disclosed and replayed round by round. After it no randomness opens, and a false share is a point off the polynomial." }, (f) => {
  const cx = 320, top = 16, bot = 392;
  f.panel(20, top + 24, cx - 32, bot - top - 24);
  f.panel(cx + 12, top + 24, 620 - cx - 12, bot - top - 24);
  f.line([cx, top + 24], [cx, bot], { stroke: "ink", sw: 4 });
  f.text(cx, top, "commit point", { weight: 700, anchor: "middle", v: "top" });
  f.head(34, 62, "no key share in use");
  f.head(cx + 26, 62, "key share in use");

  // Left: disclose, then replay round by round.
  const s = f.value(92, 110, "batch keys", "secret", { size: SIZE.small }), p = f.value(246, 110, "disclosed", "public", { size: SIZE.small });
  f.arrow(s.right, p.left, { tone: "public" });
  const gx = 88, gy = 178, cw = 40, rh = 36, rounds = ["2", "3", "4", "5", "6"];
  f.note(gx + 2.5 * cw - 4, gy - 26, "round", { anchor: "middle" });
  rounds.forEach((r, j) => f.note(gx + j * cw + 16, gy - 6, r, { anchor: "middle" }));
  for (let i = 0; i < 3; i++) {
    const y = gy + 8 + i * rh;
    f.party(54, y + 14, String(i + 1), { r: 14, corrupt: i === 1 });
    rounds.forEach((r, j) => {
      const bad = i === 1 && j === 2, late = j > 2, x = gx + j * cw;
      f.rect(x, y, 32, 28, { fill: bad ? f.c.obstacle.fill : late ? "bg" : f.tone("public").fill, stroke: bad ? "ink" : late ? "ink3" : "public", sw: bad ? 2.4 : 1.2, r: 4, dash: late ? "3 3" : undefined });
      if (!late) f.text(x + 16, y + 14, bad ? "$\\ne$" : "$=$", { anchor: "middle" });
    });
  }
  f.text(164, 322, "**replay** each party", { anchor: "middle" });
  f.note(164, 352, "first difference: a cheater", { anchor: "middle" });

  // Right: five shares of degree 1, one off the line.
  const x0 = cx + 44, dx = 52, ax = 288, line = (i) => 250 - 26 * i;
  f.line([x0 - 16, ax], [x0 + 4 * dx + 22, ax], { stroke: "ink3" });
  f.line([x0 - 14, line(-14 / dx)], [x0 + 4 * dx + 18, line(4 + 18 / dx)], { stroke: "shared", sw: 2.2 });
  for (let i = 0; i < 5; i++) {
    const off = i === 1, y = off ? 132 : line(i), x = x0 + i * dx;
    f.line([x, ax - 4], [x, ax + 4], { stroke: "ink3" });
    if (off) { f.line([x, y + 16], [x, line(i) - 4], { stroke: "ink2", dash: "3 4", sw: 1.4 }); f.party(x, y, "2", { r: 14, corrupt: true }); }
    else f.party(x, y, String(i + 1), { r: 14, tone: "shared" });
  }
  f.note(cx + 26, 92, "no randomness opens");
  f.text(cx + 156, 322, "**decode** the shares", { anchor: "middle" });
  f.note(cx + 156, 352, "off the polynomial: a cheater", { anchor: "middle" });
});
