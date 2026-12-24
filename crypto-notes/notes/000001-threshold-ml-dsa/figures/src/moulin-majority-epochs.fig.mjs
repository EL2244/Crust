import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Two epochs. Consensus finalizes blocks. Committee A reshares the key to committee B and erases at its last block. B repairs a late party and signs this block under the same key." }, (f) => {
  const x0 = 116, x1 = 628, d = 20.5, e0 = 138, e1 = e0 + 10 * d, e2 = e1 + 10 * d, yb = 58, yA = 136, yB = 218, yC = 296, h = 40;
  for (const [y, s] of [[yb, "final blocks"], [yA, "signers of A"], [yB, "signers of B"], [yC, "client"]]) f.note(14, y, s, { weight: 600, width: 100 });
  for (const y of [yA, yB]) f.rect(x0, y - 30, x1 - x0, 60, { fill: "panel", r: 8, layer: "back" });
  f.note((e0 + e1) / 2 + 10, 20, "A votes", { anchor: "middle", weight: 600 });
  f.note((e1 + e2) / 2 + 10, 20, "B votes", { anchor: "middle", weight: 600 });
  for (const e of [e0, e1, e2]) f.line([e + d / 2, 10], [e + d / 2, yC - 26], { stroke: "ink3", sw: 1, dash: "2 5", layer: "back" });
  for (let i = 0; i <= 23; i++) { const x = e0 + i * d, last = i % 10 === 0;
    f.rect(x - 7, yb - 9, 14, 18, { fill: last ? "ink" : f.tone("stock").fill, stroke: last ? "ink" : "stock", sw: 1, r: 3 }); }
  f.note(e0 + 16, yb + 24, "last block names B", { size: SIZE.min });
  const o = { h, size: SIZE.small, tone: "shared" };
  const rs = f.step(e0 + 62, yA, "reshare", { ...o, w: 88 }), er = f.step(e1 + 58, yA, "erase", { ...o, w: 70 });
  f.text(e1 + 146, yA, "may leave", { size: SIZE.small, color: "ink2", anchor: "middle" });
  const st = f.step(e0 + 62, yB, "store", { ...o, w: 88 }), rp = f.step(e1 - 50, yB, "repair", { ...o, w: 88, dash: "4 3" }), pb = f.step(e1 + 67, yB, "prepare", { ...o, w: 88 }), sb = f.step(e1 + 160, yB, "sign", { ...o, w: 58 });
  f.arrow(rs.bottom, st.top, { tone: "shared" });
  f.arrow([e1, yb + 10], [er.l, yA], { via: [[e1, yA]], color: "ink", r: 6 });
  f.arrow([e1, yA - 8], [pb.l, yB], { via: [[e1, yB]], color: "ink", r: 6 });
  f.arrow([pb.r, yB], [sb.l, yB], { tone: "shared" });
  const c1 = f.value(sb.cx, yC, T`$\mathsf{sig}$`, "public");
  f.value(e0 + 62, yC, T`one $\mathsf{pk}$`, "public");
  f.arrow(sb.bottom, c1.top, { tone: "public" });
});
