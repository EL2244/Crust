// What the two plots of bytes against corrupt parties share.
import fs from "node:fs";
import { SIZE } from "./kit.mjs";
import { plot, bytes } from "./charts.mjs";

export const S = JSON.parse(fs.readFileSync(new URL("./data/frontier.json", import.meta.url))).series;
const XMAX = 140;
export const xy = (pts) => pts.map((p) => [p.f, p.value]), end = (pts) => pts[pts.length - 1], flat = (v) => [[0.8, v], [XMAX, v]];
// With corrupt parties on the axis, the honest-majority form and the form with helpers share one curve.
export const join = (...ks) => ks.flatMap((k) => S[k]).sort((a, b) => a.f - b.f).filter((p, i, a) => !i || p.f !== a[i - 1].f);
export const line = (pts, family, o = {}) => ({ points: xy(pts), family, sw: 2.2, ...o });
export const dots = (pts, family) => pts.map((p) => ({ x: p.f, y: p.value, family, hollow: p.how !== "measured" }));
export const point = (d) => ({ f: d.f, ...d.bytes }), MORE = { dash: "7 4" }, SHORT = { dash: "1.5 4.5" };

export function plane(f, h, min, max, lines, points) {
  const p = plot(f, { x: 20, y: 18, w: 470, h, left: 60, lines: [{ points: flat(S.frost[0].value), color: "ink2", sw: 1.6 }, { points: flat(S.list[0].value), family: "list", sw: 1.8 }, ...lines], points,
    X: { min: 0.8, max: XMAX, log: true, ticks: [1, 2, 4, 8, 16, 33, 66, 127], label: "corrupt parties tolerated, $f$" },
    Y: { min, max, log: true, format: bytes, label: "bytes sent by a party for one signature" } });
  // The lower bound for local rejection: a strip of hatching under the curve.
  const fl = S["floor-local"].map((q) => [p.px(q.f), p.py(q.value)]);
  f.poly([...fl, ...fl.map((q) => [q[0] + 15, q[1] + 5]).reverse()], { fill: f.hatch(), sw: 0, opacity: 0.5, layer: "back" });
  f.poly(fl, { open: true, stroke: "ink", sw: 1.8 });
  // Labels stand at the right edge, level with the end of each line. They keep their order and are pushed apart where lines end close together.
  const edge = p.area.r + 10, tag = (y, s, tone, sub) => { f.text(edge, y, s, { size: SIZE.small, weight: tone ? 600 : 400, tone, color: "ink2" }); if (sub) f.text(edge, y + 17, sub, { size: SIZE.min, color: "ink2" }); };
  const lead = (q, y) => f.line([p.px(q.f) + 9, p.py(q.value)], [edge - 4, y], { stroke: "ink3", sw: 1, dash: "1 4", layer: "back" });
  const tags = [[S["moulin-unaided"], "Unaided Moulin", "moulin", "lattice MPC"], [S.graupel, "Graupel", "graupel", "seconds of FHE"], [S.nilas, "Nilas", "short", "short-lived keys"]].map((t) => ({ t, q: end(t[0]), y: p.py(end(t[0]).value) }));
  const yList = p.py(S.list[0].value) + 8;
  for (let i = tags.length - 1; i >= 0; i--) tags[i].y = Math.min(tags[i].y, (i + 1 < tags.length ? tags[i + 1].y : yList) - 40);
  for (const g of tags) { lead(g.q, g.y); tag(g.y, g.t[1], g.t[2], g.t[3]); }
  tag(p.py(S.frost[0].value), "FROST", undefined, "classical");
  tag(yList, "plain list", "list", "no group key");
  const near = (q, s, dx, dy, o = {}) => f.text(p.px(q.f) + dx, p.py(q.value) + dy, s, { size: SIZE.small, color: "ink2", halo: true, ...o });
  near(end(S["floor-local"]), "lower bound for local\nnonces, in bytes", 24, 8, { color: "ink" });
  const ring = (q, family) => { const x = p.px(q.f), y = p.py(q.value); f.circle(x, y, 10.5, { fill: "bg", stroke: family, sw: 1.3, layer: "top" }); f.marker(x, y, family, { r: 5.5, hollow: q.how !== "measured" }); };
  const g = f.legend(20, p.b + 14, 600, [["filled", "measured, most at the design's pass rate"], ["hollow", "computed, estimated or cited"], ["hatch", "beyond the bound, on fresh pieces"]]);
  [[20, undefined, "$f + 1$ parties suffice"], [214, MORE.dash, "needs an honest majority"], [440, SHORT.dash, "to a weaker goal"]].forEach(([x, dash, s]) => { f.line([x, g.b + 16], [x + 30, g.b + 16], { stroke: "ink2", sw: 2.2, dash }); f.text(x + 38, g.b + 16, s, { size: SIZE.small, color: "ink2" }); });
  return { ...p, edge, near, lead, ring, foot: g.b + 40 };
}
