import { figure } from "./kit.mjs";
import { ring } from "./charts.mjs";

export default figure({ alt: "A shifted sum lands next to half of the large prime, so the honest pad decides whether the centred lift wraps. The side of the wrap, read against the value that the adversary computes from the word on the wire, gives the parity of the key coefficient." }, (f) => {
  const S = { size: 15 };
  // The whole range modulo P.
  const x0 = 30, x1 = 610, mid = 320, y = 84;
  f.rect(mid, y - 13, x1 - mid, 26, { fill: "panel", r: 0, layer: "back" });
  f.line([x0, y], [x1, y], { stroke: "ink2" });
  for (const [x, s] of [[x0, "$0$"], [x1, "$P$"]]) { f.line([x, y - 13], [x, y + 13], { stroke: "ink3" }); f.text(x, y + 18, s, { ...S, anchor: "middle", v: "top" }); }
  f.line([mid, y - 13], [mid, y + 13], { stroke: "ink", sw: 2.25 });
  f.circle(x0 + 14, y, 5, { fill: "public", stroke: "bg", sw: 1.5, layer: "top" });
  f.text(x0 + 22, y + 18, "honest sum $x$", { ...S, v: "top", tone: "public" });
  f.arrow([x0 + 18, y - 8], [mid + 2, y - 15], { bend: -0.2, color: "ink", label: "$+\\ mq$", gap: 2 });
  f.note((mid + x1) / 2 + 10, y - 20, "here the lift subtracts $P$", { anchor: "middle", v: "bottom" });

  // The window of width q around P/2.
  const zl = 140, zr = 500, zy = 215;
  f.line([mid - 9, y + 13], [zl, zy - 20], { stroke: "ink3", sw: 1, dash: "3 3" }); f.line([mid + 9, y + 13], [zr, zy - 20], { stroke: "ink3", sw: 1, dash: "3 3" });
  f.rect(zl, zy - 20, mid - zl, 40, { fill: f.tone("public").fill, r: 0, layer: "back" }); f.rect(mid, zy - 20, zr - mid, 40, { fill: "panel", r: 0, layer: "back" });
  f.line([zl, zy], [zr, zy], { stroke: "ink2" }); f.line([mid, zy - 26], [mid, zy + 26], { stroke: "ink", sw: 2.25 });
  f.text(mid, zy - 30, "$P/2$", { ...S, anchor: "middle", v: "bottom" });
  f.circle(zr, zy, 5, { fill: "public", stroke: "bg", sw: 1.5, layer: "top" }); f.text(zr + 10, zy, "$x + mq - \\pi_2$", S);
  f.arrow([zr, zy - 9], [215, zy - 9], { tone: "secret", sw: 2, gap: 0 }); f.arrow([zr, zy + 9], [405, zy + 9], { tone: "secret", sw: 2, gap: 0 });
  f.text(zl - 10, zy, "less the secret pad $\\pi_1$", { ...S, anchor: "end", tone: "secret", width: 105 });
  f.text((zl + mid) / 2, zy + 28, "**pass**, if $\\pi_1 \\ge q/2$", { ...S, anchor: "middle", v: "top", tone: "public" });
  f.text((mid + zr) / 2, zy + 28, "**fail**, if $\\pi_1 \\lt q/2$", { ...S, anchor: "middle", v: "top" });

  // The pad modulo q.
  const r = ring(f, { cx: mid, cy: 395, r: 70, arcs: [{ from: 0.5, to: 1, role: "public" }], label: "$\\pi_1 \\bmod q$" });
  for (const [t, s] of [[0, "$0$"], [0.5, "$q/2$"]]) { f.line(r.at(t, 60), r.at(t, 80), { stroke: "ink", sw: 2 }); const p = r.at(t, 86); f.text(p[0], p[1], s, { ...S, anchor: "middle", v: t ? "top" : "bottom" }); }
  const a = r.at(0.7, 70), b = r.at(0.2, 70);
  f.circle(a[0], a[1], 7, { fill: "secret", stroke: "bg", sw: 1.5, layer: "top" }); f.circle(b[0], b[1], 7, { fill: "bg", stroke: "secret", sw: 2, dash: "3 2.5", layer: "top" });
  f.text(a[0] - 16, a[1], "$s$ even: near $\\bar\\pi$", { ...S, anchor: "end", tone: "secret" });
  f.text(b[0] + 16, b[1], "$s$ odd: near $\\bar\\pi + q/2$", { ...S, tone: "secret" });
  f.note(b[0] + 16, b[1] + 22, "ruled out by a pass");
});
