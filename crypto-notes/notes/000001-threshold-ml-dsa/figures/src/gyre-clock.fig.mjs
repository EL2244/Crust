import { figure, OBSTACLE as O } from "./kit.mjs";
import { ring, numberline } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "A coefficient w lies in cell 5 of the sixteen rounding cells. Multiplied by 16 it goes five full times round the ring of residues and ends at x. Each turn takes away q, which is 1 modulo 16, so on a clock of sixteen hours x stands five steps behind the digit u, and the gap is the high bits." }, (f) => {
  f.badge(606, 26, O.rounding);
  const n = numberline(f, { x: 40, y: 66, w: 544, min: 0, max: 16, cells: 1, h: 30, marks: [{ at: 5.62, role: "shared", label: T`$w$` }] });
  for (const i of [0, 5, 15]) f.note(n.px(i + 0.5), 92, String(i), { anchor: "middle", v: "top", weight: i === 5 ? 700 : 400 });
  f.note(n.px(10.5), 92, T`16 cells of width $(q-1)/16$`, { anchor: "middle", v: "top" });
  const cy = 262, r = 84;
  const g = ring(f, { cx: 168, cy, r, arcs: [{ from: 0, to: 0.62, role: "shared" }], marks: [{ at: 0.62, role: "shared", label: T`$x$` }], label: T`$16w + u$`+"\n5 full turns" });
  f.text(168, cy - r - 14, "0", { anchor: "middle", v: "bottom", size: 15 });
  f.arrow([n.px(5.62), 118], [226, cy - r + 2], { label: T`$\times 16$`, side: "right" });
  const cx = 464, at = (h, R) => [cx + R * Math.sin(h * Math.PI / 8), cy - R * Math.cos(h * Math.PI / 8)];
  f.circle(cx, cy, r, { stroke: "ink3", sw: 1.5 });
  for (let h = 0; h < 16; h++) f.line(at(h, r - (h % 4 ? 6 : 11)), at(h, r), { stroke: "ink2", sw: 1.5 });
  for (const h of [0, 8, 12]) { const p = at(h, r + 14); f.note(p[0], p[1], String(h), { anchor: "middle" }); }
  f.line([cx, cy], at(9, r - 16), { stroke: "shared", sw: 3 }); f.line([cx, cy], at(4, r - 16), { stroke: "shared", sw: 3 });
  f.circle(cx, cy, 4, { fill: "ink" });
  const a = at(9, r + 30), b = at(4, r + 12);
  f.text(a[0] - 4, a[1] - 8, T`$u = 9$`, { anchor: "end", size: 15 }); f.text(b[0], b[1], T`$x \equiv 4$`, { size: 15 });
  const p = at(8.7, 40), q = at(4.3, 40);
  f.path("M" + p + "A40 40 0 0 0 " + q, { stroke: "public", sw: 3 });
  const l = at(6.5, 58); f.text(l[0], l[1], T`$5$`, { anchor: "middle", tone: "public", weight: 700 });
  f.note(168, cy + r + 34, T`mod $q$: $x = 16w + u - 5q$`, { anchor: "middle", v: "top" });
  f.note(cx, cy + r + 34, T`mod 16: $w_1 = u - x = 5$`, { anchor: "middle", v: "top" });
});
