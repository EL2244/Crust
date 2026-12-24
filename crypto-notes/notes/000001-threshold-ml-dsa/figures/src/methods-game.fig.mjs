import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "The adversary, the honest parties, the log and the winning condition." }, (f) => {
  const A = f.rect(30, 20, 400, 210, { fill: f.c.obstacle.fill, stroke: "ink", sw: 2.25, r: 12, layer: "back" });
  f.head(48, 44, "adversary");
  const c = f.coordinator(230, 100, "coordinator and network");
  f.party(90, 180, "4", { corrupt: true }); f.party(140, 180, "5", { corrupt: true });
  f.note(172, 180, "corrupt parties");
  f.note(412, 44, "requests, order, committees", { anchor: "end" });
  const ys = [60, 125, 190], ps = ys.map((y, i) => f.party(520, y, String(i + 1), { tone: "secret" }));
  ps.forEach((p) => f.arrow([A.r, p.cy], p.left, { both: true }));
  f.note(548, 125, "honest\nparties");
  const H = f.step(110, 290, T`oracle $H$`, { tone: "public" }); f.arrow([110, A.b], H.top, { both: true });
  const s = f.value(300, 290, T`$(m, \mathsf{sig})$`, "public"); f.arrow([300, A.b], s.top);
  const L = f.step(520, 290, "log of approvals\nand releases", { size: 15 }); f.arrow(ps[2].bottom, L.top, { dash: true });
  const v = f.gate(300, 370, "FIPS 204 Verify accepts?", { tone: "stock", size: 15 }); f.arrow(s.bottom, v.top);
  const e = f.gate(520, 370, "not excused?", { size: 15 }); f.arrow(L.bottom, e.top); f.arrow(v.right, e.left);
  f.arrow(e.bottom, [e.cx, 424]); f.text(e.cx, 438, "forgery", { anchor: "middle", weight: 600 });
});
