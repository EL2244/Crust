// What the charts of prices share: the rows of data/designs.json, and how numbers, rungs and lower bounds are drawn.
import fs from "node:fs";
const J = JSON.parse(fs.readFileSync(new URL("./data/designs.json", import.meta.url)));
export const D = J.designs, PUBLISHED = J.published, B = { ...J.bounds, nilasLife: J.life.nilas.value };
// Seconds of work at 17 of 25 on streams from AES, scaled from runs to the designs' pass rates.
export const SEED_S = { frazil: Math.round(D.frazil.work.value / 1e3), yedoma: Math.round(D.yedoma.work.value / 1e3) };
export const EXTRA = { "serac-work": D.serac.work.value };
export const GLAZE = { unaided: "glaze-lasting-levers", helped: "glaze-dealt-check" };
const sig = (v, k = 2) => String(+(+v).toPrecision(k));
// The rounding of the text: two digits, but three below 1 kB and from 100 to 300 kB, three for a final 5 from 10 to 25 kB and from 1 to 10 MB, and whole megabytes from 100 MB.
export const bytes = (v) => (v < 1e3 ? sig(v, 3) + " B" : v < 3e5 ? sig(v / 1e3, v >= 1e5 || (v >= 1e4 && v < 2.5e4 && Math.round(v / 100) % 10 === 5) ? 3 : 2) + " kB" : v >= 1e8 ? Math.round(v / 1e6) + " MB" : v >= 1e7 ? sig(v / 1e6) + " MB" : (v / 1e6 + 1e-9).toFixed(v < 1e6 || Math.round(v / 1e4 - 0.1) % 10 === 5 ? 2 : 1) + " MB");
export const time = (v) => (v < 100 ? sig(v, v < 1 ? 1 : 2) + " ms" : v < 36e5 ? sig(v / 1e3) + " s" : sig(v / 864e5, 1) + " days");
export const rounds = (d) => (d.rounds ? sig(d.rounds.value, d.rounds.value < 10 ? 1 : 2) : "–");
// Two rungs, core and machinery. A tick after them says that the proof leaves SHAKE alone.
export function rungs(f, cx, cy, g, o = {}) {
  if (g.core === "classical") return f.text(cx, cy, "–", { size: 14, anchor: "middle", color: "ink3" });
  const t = f.text(cx - 9, cy, g.core, { size: 14, anchor: "end", weight: 600, color: o.color }); f.text(cx - 4.5, cy, "/", { size: 14, anchor: "middle", color: "ink3" }); f.labels[f.labels.length - 1].free = true;
  f.text(cx, cy, g.machinery ?? "–", { size: 14, weight: 600, color: o.color });
  if (g.hash === "plain") plain(f, cx + 27, cy);
  return t;
}
export const plain = (f, x, y) => f.path("M" + (x - 4.5) + " " + y + "l3.2 3.6l6.2 -7.6", { stroke: "public", sw: 2.2, layer: "top" });
// A lower bound. A theorem on protocols has a solid frame; a bound on proofs or an estimate of an attack has a dashed one.
export function wall(f, x, y, w, h, firm, o = {}) {
  f.rect(x, y, w, h, { fill: "bg", r: o.r ?? 1.5 }); f.rect(x, y, w, h, { fill: f.hatch(), r: o.r ?? 1.5, opacity: firm ? 1 : 0.5 });
  f.rect(x, y, w, h, { stroke: firm ? "ink" : "ink2", sw: firm ? 1.6 : 1.3, r: o.r ?? 1.5, dash: firm ? undefined : "3 2.5" });
}
