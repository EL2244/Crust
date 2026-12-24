import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "A timeline of one resharing: fresh keys, deal, store and echo, sign a report, erase. A read counts against the old committee until the erasure and against the new one from the drawing of its keys." }, (f) => {
  const x0 = 112, x1 = 622, yo = 50, yn = 140, yl = 226, h = 46;
  for (const [y, s] of [[yo, "old committee"], [yn, "new committee"]]) { f.rect(x0, y - 34, x1 - x0, 68, { fill: "panel", r: 8, layer: "back" }); f.note(14, y, s, { weight: 600, width: 92 }); }
  const o = { h, size: SIZE.small };
  const keys = f.step(208, yn, "fresh keys", { ...o, w: 76, tone: "secret" }), deal = f.step(262, yo, "deal", { ...o, w: 70, tone: "shared" });
  const st = f.step(326, yn, "store, echo", { ...o, w: 80, tone: "shared" }), rp = f.step(432, yn, "sign report", { ...o, w: 82, tone: "public" });
  const er = f.step(506, yo, "erase all", { ...o, w: 76, tone: "secret", dash: "4 3" });
  f.arrow(keys.top, deal.left, { via: [[keys.cx, yo]], r: 8 });
  f.arrow(deal.right, st.top, { via: [[st.cx, yo]], tone: "shared", r: 8 });
  f.arrow(st.right, rp.left);
  f.arrow(rp.right, er.bottom, { via: [[er.cx, yn]], tone: "public", r: 8 });
  f.note(14, yl, "a read counts against", { weight: 600, width: 92 });
  const a = keys.l, b = er.r;
  f.line([x0, yl - 12], [b, yl - 12], { stroke: "ink2", sw: 7, cap: "butt" }); f.line([a, yl + 12], [x1, yl + 12], { stroke: "ink", sw: 7, cap: "butt" });
  f.text(b + 10, yl - 12, "old", { size: SIZE.small, weight: 600, color: "ink2" });
  f.text(a - 10, yl + 12, "new", { size: SIZE.small, weight: 600, anchor: "end" });
  for (const x of [a, b]) f.line([x, yo - 38], [x, yl + 22], { stroke: "ink3", sw: 1, dash: "2 5", layer: "back" });
  f.brace([a, yl + 26], [b, yl + 26], "both");
});
