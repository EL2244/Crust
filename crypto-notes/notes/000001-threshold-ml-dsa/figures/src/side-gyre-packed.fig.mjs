import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Five signers sit at roots of unity. Each sends one noisy point that carries three values, under a gate that opens only when all hold one view. The coordinator decodes the values and returns them as claims. Random sums of differences between values and claims then lie on a polynomial of lower degree only if the claims are true, and each signer tests this before it releases the mask." }, (f) => {
  // Nodes on a circle.
  const cx = 130, cy = 128, r = 78, at = (k, R) => [cx + R * Math.cos(2 * Math.PI * k / 8), cy - R * Math.sin(2 * Math.PI * k / 8)];
  f.circle(cx, cy, r, { stroke: "ink3", dash: "3 4", layer: "back" });
  for (let k = 0; k < 7; k++) { const p = at(k, r); f.party(p[0], p[1], String(k + 1), { r: 15, corrupt: k === 1 || k === 5, idle: k === 2 || k === 6 }); }
  f.text(cx, cy, "nodes at roots\nof unity", { size: 14, anchor: "middle", color: "ink2" });
  const pt = f.value(400, 52, "one point, three values", "encrypted");
  const g = f.gate(400, 122, "gate: one view?");
  const c = f.coordinator(400, 192, "coordinator decodes");
  f.arrow(at(0.55, r + 22), pt.left, { bend: -0.15 }); f.arrow(pt.bottom, g.top); f.arrow(g.bottom, c.top);
  const cl = f.value(560, 192, "claims", "public"); f.arrow(c.right, cl.left);
  // The check.
  const s = f.step(372, 268, "sums of value less claim, tagged"); f.arrow(cl.bottom, s.right, { via: [[cl.cx, s.cy]] });
  const panel = (x0, ok) => {
    const X = (i) => x0 + 30 + 48 * i, line = (i) => 420 - 11 * i, off = ok ? [3, -4, 2, -3, 4] : [19, -22, 18, -30, 24];
    f.panel(x0, 330, 252, 122);
    f.line([X(-0.3), line(-0.3)], [X(4.3), line(4.3)], { stroke: "shared", sw: 12, opacity: 0.25 });
    for (let i = 0; i < 5; i++) f.circle(X(i), line(i) + off[i], 5, { fill: "public", stroke: "bg", sw: 1.3, layer: "top" });
    return f.text(x0 + 126, 474, ok ? T`true claims: $\mathbf{m}$ opens` : "a false claim: refuse", { size: 15, anchor: "middle" });
  };
  panel(44, true); panel(344, false);
  f.arrow([260, s.b], [260, 328]); f.arrow([470, s.b], [470, 328]);
});
