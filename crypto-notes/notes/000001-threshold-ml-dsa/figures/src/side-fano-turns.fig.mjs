import { figure } from "./kit.mjs";

// Points are parties and lines are blocks. A party lacks the piece of each line through it, and the workers off a line split its piece evenly.
export default figure({ alt: "Seven parties stand on the points of the Fano plane, and its seven lines are the blocks. Workers 1, 2 and 3 form a triangle. Workers 2 and 3 are corrupt and lie on one line, so they lack its piece and worker 1 carries all of it. Worker 1 also carries half of two pieces and a third of one, and lacks three. Below, each part is a square with that side, so the area is the squared length of the share: 1.61 on the plane against 3.67 on Rime's key for 3 of 7." }, (f) => {
  const cx = 252, r = 104, cy = 46 + 2 * r, s = r * Math.sqrt(3), at = (deg, R = r) => [cx + R * Math.cos(deg * Math.PI / 180), cy - R * Math.sin(deg * Math.PI / 180)];
  const P = { 1: [cx, cy - 2 * r], 2: [cx - s, cy + r], 3: [cx + s, cy + r], 4: [cx, cy + r], 5: at(30), 6: at(150), 7: [cx, cy] };
  const lacks = { stroke: "ink3", sw: 2, dash: "6 5", cap: "butt", layer: "back" }, part = { stroke: "stock", sw: 3, layer: "back" };
  f.poly([P[1], P[2], P[3]], { fill: "panel", sw: 0, layer: "back" });
  f.line(P[1], P[2], lacks); f.line(P[1], P[3], lacks); f.line(P[1], P[4], lacks);
  f.circle(cx, cy, r, part); f.line(P[2], P[5], part); f.line(P[3], P[6], part);
  f.line(P[2], P[3], { stroke: "secret", sw: 5, layer: "back" });
  const tag = (p, t, tone = "stock", w = 30) => { f.rect(p[0] - w / 2, p[1] - 15, w, 30, { fill: f.tone(tone).fill, stroke: tone, sw: 1.4, r: 4 }); f.text(p[0], p[1], t, { size: 17, weight: 600, anchor: "middle" }); };
  tag(at(210, r * 0.52), "½"); tag(at(330, r * 0.52), "½"); tag(at(72), "⅓"); tag([cx - s / 2, cy + r], "all", "secret", 40);
  for (const i of [4, 5, 6, 7]) f.party(...P[i], String(i), { r: 13, size: 14 });
  f.party(...P[1], "1", { r: 21, size: 17, tone: "secret" }); f.party(...P[2], "2", { r: 21, size: 17, corrupt: true }); f.party(...P[3], "3", { r: 21, size: 17, corrupt: true });
  f.note(P[1][0] + 30, P[1][1] - 4, "honest worker");
  for (const i of [2, 3]) f.note(P[i][0], P[i][1] + 30, "corrupt worker", { anchor: "middle", v: "top" });
  f.text(cx, cy + r + 30, "hidden piece", { size: 15, weight: 600, tone: "secret", anchor: "middle", v: "top" });

  const lx = 424, ly = 116;
  tag([lx + 15, ly], "½"); f.note(lx + 42, ly, "the part of a piece\nthat 1 carries");
  f.line([lx, ly + 56], [lx + 30, ly + 56], lacks); f.note(lx + 42, ly + 56, "a line through 1:\n1 lacks its piece");

  const y0 = cy + r + 66, u = 72, x0 = 150, g = 1.5;
  f.line([20, y0], [620, y0], { stroke: "rule", sw: 1 });
  const sq = (x, y, a, tone, t, size = 17) => { f.rect(x + g, y + g, a - 2 * g, a - 2 * g, { fill: f.tone(tone).fill, stroke: tone, sw: 1.4, r: 3 }); if (t) f.text(x + a / 2, y + a / 2, t, { size, weight: 600, anchor: "middle" }); };
  const row = (y, name, halves, thirds, m) => { let x = x0; f.text(20, y + u / 2, name, { size: 15, weight: 600 });
    sq(x, y, u, "secret", "all"); x += u;
    for (let k = 0; k < halves; k++) sq(x + Math.floor(k / 2) * u / 2, y + (k % 2) * u / 2, u / 2, "stock", k < 2 && "½");
    x += halves / 2 * u / 2;
    for (let k = 0; k < thirds; k++) sq(x + Math.floor(k / 3) * u / 3, y + (k % 3) * u / 3, u / 3, "stock", !k && "⅓", 14);
    x += Math.ceil(thirds / 3) * u / 3; f.text(x + 14, y + u / 2, m, { size: 15 }); };
  f.note(x0, y0 + 22, "the parts of worker 1 as squares");
  row(y0 + 42, "Fano plane", 2, 1, "area $m = 1.61$");
  row(y0 + 42 + u + 14, "Rime's key\nfor 3 of 7", 8, 6, "area $m = 3.67$");
});
