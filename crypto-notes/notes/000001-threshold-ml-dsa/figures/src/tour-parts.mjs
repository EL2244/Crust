// The ring and the interval that several figures share. Values grow counterclockwise, and t = 0 lies at the bottom,
// so that the bottom of a ring unrolls onto the middle of the interval.
export function rings(f) {
  const X0 = 84, X1 = 556;
  const ring = (cx, cy, r) => {
    const at = (t, R = r) => [cx + R * Math.sin(2 * Math.PI * t), cy + R * Math.cos(2 * Math.PI * t)];
    f.circle(cx, cy, r, { stroke: "rule", sw: 10 });
    return { cx, cy, r, at,
      dot: (t, role) => { const p = at(t); f.circle(p[0], p[1], 7.5, { fill: role, stroke: "bg", sw: 2, layer: "top" }); },
      label: (t, s, d, o = {}) => { const p = at(t, r + d), k = Math.sin(2 * Math.PI * t); return f.text(p[0], p[1], s, { anchor: k > 0.3 ? "start" : k < -0.3 ? "end" : "middle", ...o }); } };
  };
  const arc = (g, a, b, stroke, o = {}) => {
    if (b - a >= 1) return f.circle(g.cx, g.cy, g.r, { stroke, sw: 10, ...o });
    f.path("M" + g.at(a) + "A" + g.r + " " + g.r + " 0 " + (b - a > 0.5 ? 1 : 0) + " 0 " + g.at(b), { stroke, sw: 10, cap: "butt", ...o });
  };
  // An arrow that follows the ring on its outer side.
  const turn = (g, a, b, color, d = 16) => {
    const R = g.r + d, e = b - 9 / (2 * Math.PI * R), p = g.at(e, R), q = g.at(b, R), ux = (q[0] - p[0]) / 9, uy = (q[1] - p[1]) / 9;
    f.path("M" + g.at(a, R) + "A" + R + " " + R + " 0 0 0 " + p, { stroke: color, sw: 1.7 });
    f.poly([q, [p[0] - uy * 4, p[1] + ux * 4], [p[0] + uy * 4, p[1] - ux * 4]], { fill: color, stroke: color, sw: 0.8 });
  };
  const box = (y, shift, role) => f.rect(X0 + shift, y - 15, X1 - X0, 30, { fill: f.tone(role).fill, stroke: role, sw: 1.3, r: 0 });
  // The interval with both ends trimmed.
  const ends = (y, d, out = 0) => {
    f.rect(X0 + d, y - 15, X1 - X0 - 2 * d, 30, { fill: f.tone("public").fill, stroke: "public", sw: 1.3, r: 0 });
    for (const x of [X0 - out, X1 - d]) { f.rect(x, y - 15, d + out, 30, { fill: f.hatch(), r: 0 }); f.rect(x, y - 15, d + out, 30, { stroke: "ink", sw: 1.3, r: 0 }); }
  };
  return { ring, arc, turn, box, ends, X0, X1 };
}
