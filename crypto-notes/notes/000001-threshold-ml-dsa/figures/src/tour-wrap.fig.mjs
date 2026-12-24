import { figure, OBSTACLE as O } from "./kit.mjs";
import { rings } from "./tour-parts.mjs";
const T = String.raw;

export default figure({ alt: "Xi is uniform modulo q, and psi = xi + 8 c s1 is uniform too. The circle unrolls onto the interval of the response, and the arc around the cut lands on the two rejected ends. Masks keep a rejected attempt shut, and one opens on a pass." }, (f) => {
  const { ring, arc, turn, ends, X0, X1 } = rings(f);
  const cx = 320, cy = 148, r = 88, y = 330, d = 34, e = d / (X1 - X0), t0 = 0.17, t1 = t0 + e;
  const g = ring(cx, cy, r); arc(g, 0.5 + e, 1.5 - e, "public"); arc(g, 0.5 - e, 0.5 + e, "ink");
  f.line(g.at(0.5, r - 12), g.at(0.5, r + 12), { stroke: "bg", sw: 3, layer: "top" });
  f.text(cx - 6, 40, "$0$", { size: 15, anchor: "end" }); f.text(cx + 6, 40, "$q$", { size: 15 });
  f.text(cx, cy - r + 30, T`within $8\beta$: may` + "\nhave wrapped", { size: 15, anchor: "middle", v: "top", weight: 600 });
  f.text(cx, cy + 32, T`$\psi$ is uniform,` + "\nwhatever the key", { size: 15, anchor: "middle", color: "ink2" });
  turn(g, t0, t1, "ink"); g.dot(t0, "shared"); g.dot(t1, "public");
  const pa = g.at(t0, r + 26), pb = g.at(t1, r + 26), pc = g.at((t0 + t1) / 2, r + 26);
  f.value(pa[0] - 6, pa[1] + 26, T`$\xi$`, "shared", { anchor: "start", stack: false });
  f.text(pc[0] + 2, pc[1] + 3, T`$+\,8c\mathbf{s}_1$`);
  f.value(pb[0] - 2, pb[1] - 22, T`$\psi$`, "public", { anchor: "start" });
  // The cut opens, and each half of the dark arc lands on one end of the interval.
  for (const k of [-1, 1]) { const p = g.at(0.5 - k * e * 0.6, r + 8), x = k > 0 ? X1 - d / 2 : X0 + d / 2;
    f.path("M" + p + "C" + [p[0] + k * 50, 4] + " " + [x, 10] + " " + [x, y - 30], { stroke: "ink2", sw: 1.4, dash: "4 4" });
    f.poly([[x, y - 19], [x - 4, y - 29], [x + 4, y - 29]], { fill: "ink2", stroke: "ink2", sw: 0.8 }); }
  f.arrow(g.at(0, r + 8), [cx, y - 17], { label: T`cut, unroll and divide by $8$`, side: "left" });
  ends(y, d); f.text(X0 + d + 14, y, "pass: a public range check");
  const px = X0 + (0.5 + t1) * (X1 - X0);
  f.circle(px, y, 7.5, { fill: "public", stroke: "bg", sw: 2, layer: "top" }); f.text(px + 13, y, T`$\lfloor \psi/8 \rfloor$`);
  f.badge(X0 - 20, y, O.reject);
  for (const x of [X0 + d / 2, X1 - d / 2]) f.note(x, y + 22, "reject", { anchor: "middle", v: "top", weight: 600, color: "ink" });
  f.note(cx, y + 22, T`shift drawn large: $8\beta = 1{,}568$, and $q \approx 2^{23}$`, { anchor: "middle", v: "top" });

  // What an observer sees.
  const top = 400, h = 176;
  for (const [x, s] of [[20, "a rejected attempt stays shut"], [328, "on a pass the mask opens"]]) { f.panel(x, top, 292, h); f.note(x + 146, top + 22, s, { weight: 600, color: "ink", anchor: "middle" }); }
  const row = (x) => [T`$\mathbf{w}_1$`, T`$\psi$`, T`$\psi'$`].map((s, i) => f.value(x + 146 + 72 * (i - 1), top + 62, s, "public", { size: 16, w: 60 }));
  const a = row(20), m = f.value(166, top + 120, T`tied through $\mathbf{A}\mathbf{m} - \mathbf{m}'$`, "shared", { size: 16, stack: false });
  a.forEach((v) => f.line(v.bottom, [v.cx, m.t], { stroke: "ink3", sw: 1.5 }));
  f.note(166, top + 156, "an MLWE sample: it looks uniform", { anchor: "middle" });
  const b = row(328), o = f.value(342, top + 120, T`$\mathbf{m}$`, "public", { size: 16, anchor: "start" });
  const z = f.value(606, top + 120, T`$\mathbf{z} = \lfloor \psi/8 \rfloor - \mathbf{m}$`, "public", { size: 16, anchor: "end" });
  f.arrow(o.right, z.left); f.arrow(b[1].bottom, [b[1].cx, z.t]);
  f.note(474, top + 156, "anyone forms the response", { anchor: "middle" });
});
