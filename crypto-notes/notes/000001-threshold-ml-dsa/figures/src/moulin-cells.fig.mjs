import { figure, SIZE } from "./kit.mjs";

// The ring is Z_P, drawn with 24 cells in place of 120. The window has its true share of the ring.
const K = 24, P = 5.8127, lo = 0.4734 / P, hi = 3.7767 / P, v = 0.135, r = 19.5 / K;
export default figure({ alt: "The residues modulo P lie on a ring that is cut into cells. The public value v and the window fix an arc, and the cells wholly inside the arc are admitted. The secret mask r lies in one cell, and the accept bit is the sum of the shared indicator bits over the admitted cells." }, (f) => {
  const cx = 320, cy = 212, R1 = 150, R0 = 124, at = (t, R) => [cx + R * Math.sin(2 * Math.PI * t), cy - R * Math.cos(2 * Math.PI * t)];
  const a = v - hi + 1, b = v - lo + 1, inside = (j) => [j, j + K].some((k) => k / K >= a && (k + 1) / K <= b), own = Math.floor(r * K);
  const arc = (t0, t1, R) => "A" + R + " " + R + " 0 " + (Math.abs(t1 - t0) > 0.5 ? 1 : 0) + " " + (t1 > t0 ? 1 : 0) + " " + at(t1, R);
  f.circle(cx, cy, R1, { stroke: "bg", sw: 0.1 });
  for (let j = 0; j < K; j++) { const t0 = j / K, t1 = (j + 1) / K, on = inside(j);
    f.path("M" + at(t0, R1) + arc(t0, t1, R1) + "L" + at(t1, R0) + arc(t1, t0, R0) + "Z",
      { fill: on ? f.tone("public").fill : f.c.panel, stroke: on ? "public" : "ink3", sw: on ? 1.2 : 0.8 }); }
  f.path("M" + at(own / K, R1) + arc(own / K, (own + 1) / K, R1) + "L" + at((own + 1) / K, R0) + arc((own + 1) / K, own / K, R0) + "Z", { stroke: "shared", sw: 2.4 });
  f.path("M" + at(a, R1 + 11) + arc(a, b, R1 + 11), { stroke: "public", sw: 3, cap: "butt" });
  for (const t of [a, b]) f.line(at(t, R0 - 5), at(t, R1 + 17), { stroke: "public", sw: 2 });
  f.text(at(a, R1 + 24)[0], at(a, R1 + 24)[1], "$v - W_{hi}$", { tone: "public", anchor: "middle", v: "top" });
  f.text(at(b, R1 + 24)[0] + 2, at(b, R1 + 24)[1], "$v - W_{lo}$", { tone: "public", anchor: "middle", v: "bottom" });
  const pv = at(v, (R0 + R1) / 2); f.circle(pv[0], pv[1], 7, { fill: "public", stroke: "bg", sw: 1.5, layer: "top" });
  f.text(at(v, R1 + 14)[0], at(v, R1 + 14)[1], "$v$, opened", { tone: "public", weight: 600 });
  const pr = at(r, (R0 + R1) / 2); f.circle(pr[0], pr[1], 7, { fill: "shared", stroke: "bg", sw: 1.5, layer: "top" });
  f.text(at(r, R1 + 24)[0], at(r, R1 + 24)[1], "$[r]$, hidden", { tone: "shared", weight: 600, anchor: "end" });
  const Ra = R0 - 20, e = v + 1 - 0.016;
  f.path("M" + at(r, Ra) + arc(r, e, Ra), { stroke: "shared", sw: 2 });
  f.arrow(at(e - 0.004, Ra), at(v + 1, Ra), { tone: "shared", gap: 0, sw: 2 });
  f.text(cx + 2, cy - 44, "$v - r = \\theta + E$", { anchor: "middle", tone: "shared" });
  f.note(at(0.635, R1 + 30)[0], at(0.635, R1 + 30)[1], "window laid back from $v$", { tone: "public", anchor: "end", width: 110 });
  f.note(at(0.3, R1 + 14)[0], at(0.3, R1 + 14)[1], "cells not admitted", { width: 100 });

  // The same cells, cut open: one shared indicator bit for each.
  const y = 452, w = 24, x0 = cx - K * w / 2, first = 8, order = Array.from({ length: K }, (_, i) => (first + i) % K);
  order.forEach((j, i) => { const on = inside(j), x = x0 + i * w;
    f.rect(x + 1, y - 14, w - 2, 28, { fill: on ? f.tone("public").fill : f.c.panel, stroke: j === own ? "shared" : on ? "public" : "ink3", sw: j === own ? 2.4 : on ? 1.1 : 0.8, r: 3 });
    f.text(x + w / 2, y, j === own ? "1" : "0", { size: SIZE.min, anchor: "middle", tone: j === own ? "shared" : undefined, color: "ink2", weight: j === own ? 700 : 400 }); });
  const ins = order.map((j, i) => (inside(j) ? i : -1)).filter((i) => i >= 0);
  f.note(x0, y - 22, "shared indicator bits of the cell of $r$", { v: "bottom", tone: "shared" });
  f.brace([x0 + ins[0] * w + 1, y + 18], [x0 + (ins[ins.length - 1] + 1) * w - 1, y + 18], "$[b]$ is the sum over admitted cells", { tone: "public" });
});
