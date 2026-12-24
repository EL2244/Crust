import { figure, SIZE } from "./kit.mjs";

// Three signers that each refuse with chance 0.4. Their arcs, laid end to end, cover the circle.
export default figure({ alt: "Three arcs of length 0.4 cover a circle. A uniform point picks who refuses, so someone always does, and the table of refusals is the same whichever signer is honest." }, (f) => {
  const cx = 140, cy = 158, len = 0.4, radii = [96, 80, 64];
  const at = (t, R) => [cx + R * Math.sin(2 * Math.PI * t), cy - R * Math.cos(2 * Math.PI * t)];
  radii.forEach((R, i) => {
    f.circle(cx, cy, R, { stroke: "rule", sw: 1.2, layer: "back" });
    const a = i * len, b = a + len;
    f.path("M" + at(a, R) + "A" + R + " " + R + " 0 0 1 " + at(b, R), { stroke: "secret", sw: 9, cap: "butt" });
  });
  const draws = [0.30, 0.62, 0.11, 0.93, 0.47, 0.74];
  const u = draws[1];
  f.line([cx, cy], at(u, 112), { stroke: "ink", sw: 1.6 });
  f.circle(cx, cy, 3, { fill: "ink" });
  { const p = at(u, 112); f.circle(p[0], p[1], 5.5, { fill: "ink", stroke: "bg", sw: 1.5, layer: "top" }); f.note(p[0] - 2, p[1] + 20, "attempt 2", { anchor: "middle" }); }
  [[0.2, 96], [0.52, 80], [0.9, 64]].forEach(([t, R], i) => { const p = at(t, R); f.party(p[0], p[1], String(i + 1), { r: 12, size: SIZE.min }); });
  f.text(cx, 22, "**refuse** if the point is in your arc", { anchor: "middle", size: SIZE.small });

  // The table of refusals that the six points give.
  const x0 = 372, y0 = 66, cw = 40, rh = 34;
  const inArc = (t, i) => { const a = i * len, b = a + len; return (t >= a && t < b) || (t + 1 >= a && t + 1 < b); };
  f.text(x0 + 3 * cw - 24, 22, "what a judge sees", { anchor: "middle", size: SIZE.small, weight: 600 });
  draws.forEach((t, j) => f.note(x0 + j * cw + 16, y0 - 14, String(j + 1), { anchor: "middle" }));
  for (let i = 0; i < 3; i++) {
    f.party(x0 - 30, y0 + i * rh + 14, String(i + 1), { r: 12, size: SIZE.min });
    draws.forEach((t, j) => { const no = inArc(t, i);
      f.rect(x0 + j * cw, y0 + i * rh, 32, 28, { fill: no ? f.tone("secret").line : "bg", stroke: no ? "secret" : "ink3", sw: 1.2, r: 4 }); });
  }
  f.note(x0 + 3 * cw - 4, y0 + 3 * rh + 12, "filled: refused. No attempt signs.", { anchor: "middle" });

  // Three worlds give this one table.
  const wy = 232;
  f.text(x0 + 3 * cw - 24, wy - 18, "in each of three worlds", { anchor: "middle", size: SIZE.small, weight: 600 });
  for (let w = 0; w < 3; w++) {
    const bx = 322 + w * 102;
    f.panel(bx, wy, 94, 44);
    for (let i = 0; i < 3; i++) f.party(bx + 18 + i * 29, wy + 22, String(i + 1), { r: 12, size: SIZE.min, corrupt: i !== w });
  }
});
