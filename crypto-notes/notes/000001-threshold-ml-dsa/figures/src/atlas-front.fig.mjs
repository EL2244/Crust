// The chart zoomed out to one screen: the land of one long-term key, and three islands.
import fs from "node:fs";
import { figure } from "./kit.mjs";
import { VERB, patterns, paint, ice } from "./atlas-marks.mjs";
import { coast, smooth, ticks, inward } from "./atlas-coast.mjs";
const { rows: D } = JSON.parse(fs.readFileSync(new URL("./data/front.json", import.meta.url)));
const kB = (v) => (v < 1e3 ? v + " B" : v < 1e6 && v < 3e5 ? +(v / 1e3).toPrecision(v >= 1e5 || Math.round(v / 100) % 10 === 5 ? 3 : 2) + " kB" : +(v / 1e6).toPrecision(2) + " MB");
const NEAR = { 1: 1, 2: 1, 3: 0.5, "4a": 0.5, "4b": 0.25 };
// A row has a verb, a label, a height and four cells. An entry is [row of the data, name, remark], a name in stars is published work, and a plain string is a remark.
const ROWS = [
  { id: "skip", verb: "skip", label: "", h: 50 },
  { id: "few", verb: "split", label: "3 of 5 sign", h: 76, cells: [["*ML-DSaaS*"], null, null, [["rime", "Rime"], "*Mithril*, *Pebble*"]] },
  { id: "many", verb: "split", label: "many sign", h: 84, cells: ["idea", [[null, "Rime"], "looser tests,", "a weaker goal"], "idea", "barred"] },
  { id: "pieces", verb: "hide", label: "local, checked", h: 76, cells: ["idea", [["pingo", "Pingo"]], [["pingo-helped", "Pingo", "all 25 take part"]], [["glaze", "Glaze", "at 7 of 10; MB at 17"]]] },
  { id: "shares", verb: "hide", label: "joint, in MPC", h: 112, cells: [[["frazil-outside", "Frazil", "helpers hold the\nkey, send 21 kB"], "*Trilithium*"], [["frazil", "Frazil"], ["yedoma", "Yedoma"], ["moulin-majority", "Moulin"], "*Quorus*, *Beskar*"], [["moulin-helped", "Moulin"]], [["moulin-unaided", "Moulin"], ["moulin-blocks", "in blocks"], "*Triptych*, *SHIELD*"]] },
  { id: "cipher", verb: "hide", label: "joint, under FHE", h: 62, cells: [null, null, null, [["graupel", "Graupel"], "*THED*"]] },
  { id: "open", verb: "publish", label: "joint, in MPC", h: 84, cells: [[["gyre-outside", "Gyre", "helpers send\n0.84 MB each"]], [["nunatak-cores", "Nunatak", "on seeds"], ["gyre", "Gyre"]], [["gyre-helped", "Gyre"]], "idea"] },
];
const HEAD = [["an outsider", "16 corrupt, helpers"], ["a majority", "17 sign, 8 corrupt"], ["other key holders", "13 sign, 12 corrupt"], ["nobody", "17 sign, 16 corrupt"]];
const GLOSS = { skip: "there is no test", split: "each its own part", hide: "nobody sees", publish: "everybody sees" };
const NAME = { skip: "Skip", split: "Split", hide: "Hide", publish: "Open" };
const alt = "The design space: rows skip, split, hide or open the rejection test; columns are the trust assumption (outsider, majority, other key holders, none). Separate regions hold schemes with separate keys, modified verifiers or short-lived keys.";

export default figure({ w: 830, pad: 6, alt }, (f) => {
  const X = [146, 284, 430, 570, 732, 806], band = 11, top = 104, L = { layer: "back" }, Y = {}, sea = f.c.seed.fill; let y = top;
  ROWS.forEach((r, i) => { if (i && r.verb !== ROWS[i - 1].verb) y += band; Y[r.id] = [y, (y += r.h)]; });
  const end = y, isle = [end + 58, end + 134], foot = isle[1] + 18, box = (id, j, k = j) => [X[j], Y[id][0], X[k + 1], Y[id][1]], mid = (p) => (p[0] + p[1]) / 2;
  patterns(f); f.rect(6, 6, 818, foot - 6, { fill: sea, r: 0, ...L });
  const shore = (rects, seed, levels = [-3, -8, -13]) => { const c = coast(rects, { levels, amp: 4.6, wave: 60, soft: 9, seed, step: 2.5 });
    c.slice(1).forEach((l, i) => f.path(smooth(l), { stroke: "seed", sw: 0.9, opacity: 0.45 - 0.2 * i, ...L })); f.path(smooth(c[0]), { fill: ice(f), sw: 0, ...L }); f.path(smooth(c[0]), { stroke: "ink2", sw: 1.2, ...L }); };
  const ground = (rects, look, tone) => { const rough = /attack|proofs/.test(look), c = coast(rects, { levels: [3.5], amp: 2.6, wave: rough ? 24 : 52, soft: 6, seed: 11 + Math.round(rects[0][0] + 3 * rects[0][1]), step: 2 })[0];
    paint(f, smooth(c), look, tone); if (look === "attack") for (const l of c) f.path(ticks([...l, l[0]], 6.5, 5, inward(l)), { stroke: "ink", sw: 1.3, cap: "butt", opacity: 0.85, ...L }); };
  shore([[X[0], top, X[4], end], [X[4], top, X[5], Y.skip[1]], [X[4], Y.many[0], X[5], end]], 3);
  ground([[X[0], ...[Y.skip[0]], X[5], Y.skip[1]]], "attack");
  for (const verb of ["split", "hide", "publish"]) { const rs = ROWS.filter((r) => r.verb === verb), held = [], pale = [];
    for (const r of rs) r.cells.forEach((c, j) => (c === "barred" ? ((b) => { ground([[b[0], b[1], b[2], b[3] - 30]], "proofs"); ground([[b[0], b[3] - 30, b[2], b[3]]], "idea", VERB[verb]); f.text((b[0] + b[2]) / 2, b[3] - 15, "weaker goals", { size: 14, color: "ink2", anchor: "middle" }); })(box(r.id, j)) : (c === "idea" ? pale : held).push(box(r.id, j))));
    ground(held, "held", VERB[verb]); for (const b of pale) { ground([b], "idea", VERB[verb]); f.text((b[0] + b[2]) / 2, (b[1] + b[3]) / 2, "ideas", { size: 14, color: "ink2", anchor: "middle" }); } }
  ground([[X[4], Y.many[0], X[5], end]], "open");

  const dot = (x, cy, part, tone) => { const c = tone ? f.tone(tone).line : "ink2", r = 5.6; f.circle(x, cy, r, { fill: part === 1 ? c : ice(f), stroke: c, sw: 1.5, layer: "top" });
    if (part < 1) f.path("M" + x + " " + cy + "V" + (cy - r) + "A" + r + " " + r + " 0 0 1 " + (part === 0.5 ? x + " " + (cy + r) : x + r + " " + cy) + "Z", { fill: c, sw: 0, layer: "top" }); };
  const write = (b, list, tone, x = b[0] + 12) => { const rows = list.flatMap((e) => (typeof e === "string" ? [{ s: e, soft: !e.startsWith("*") }] : [{ e, s: "**" + e[1] + "**" + (e[0] ? " " + kB(D[e[0]].bytes) : "") }, ...(e[2] ? e[2].split("\n").map((s) => ({ s, soft: true })) : [])]));
    rows.forEach((r, i) => { const cy = (b[1] + b[3]) / 2 + (i - (rows.length - 1) / 2) * 21.5;
      if (r.e) dot(x + 5.6, cy, r.e[0] ? NEAR[D[r.e[0]].rung] : 0.5, tone); f.text(x + 18, cy, r.s, { size: r.e ? 15.5 : 14, color: r.soft ? "ink2" : "ink" }); }); };
  for (const r of ROWS) r.cells?.forEach((c, j) => Array.isArray(c) && write(box(r.id, j), c, VERB[r.verb]));
  const serves = (id, from, s) => { const cy = mid(Y[id]), t = f.text((X[from] + X[3]) / 2 - 20, cy, s, { size: 14, color: "ink2", anchor: "middle" }); f.line([t.r + 8, cy], [X[3] + 4, cy], { stroke: "ink3", sw: 1.4, dash: "0.1 4.5" }); };
  serves("few", 1, "Rime serves here too"); serves("cipher", 0, "Graupel serves here too");

  const sign = (x, cy, s, o = {}) => f.text(x, cy, s, { size: 15, anchor: "middle", halo: ice(f), ...o });
  sign(X[2] - 30, mid(Y.skip), "**The key leaks:** responses average out"); sign(X[4] - 4, mid(Y.skip), "*let the key end*", { size: 14 });
  sign((X[3] + X[4]) / 2, mid(Y.many) - 15, "thousands of\nattempts a pass", { size: 14, leading: 1.15 });
  { const cx = (X[4] + X[5]) / 2, cy = (Y.many[0] + end) / 2 - 20, r = 19;
    f.poly(Array.from({ length: 16 }, (_, i) => { const R = i % 2 ? r * 0.3 : i % 4 ? r * 0.62 : r, a = -Math.PI / 2 + i * Math.PI / 8; return [cx + R * Math.cos(a), cy - 30 + R * Math.sin(a)]; }), { fill: "ink", stroke: "ink", sw: 0.6, layer: "top" });
    f.text(cx, cy + 8, "**empty**", { size: 16, anchor: "middle" }); f.text(cx, cy + 24, "a few kB\nand ms", { size: 14, anchor: "middle", v: "top", leading: 1.25 });
    f.text(cx, 56, "FROST's", { size: 17, weight: 600, anchor: "middle" }); f.text(cx, 77, "corner", { size: 17, weight: 600, anchor: "middle" }); }

  f.text(14, 26, "**One long-term key**", { size: 18 });
  f.text((X[0] + X[4]) / 2 + 40, 27, "Besides one honest signer, a design relies on", { size: 15, color: "ink2", anchor: "middle" });
  HEAD.forEach(([a, b], j) => { const x = (X[j] + X[j + 1]) / 2; f.text(x, 56, a, { size: 17, weight: 600, anchor: "middle" }); f.text(x, 78, b, { size: 14, color: "ink2", anchor: "middle" }); });
  f.text(14, 78, "The test, the nonce", { size: 14, color: "ink2" });
  ROWS.forEach((r, i) => { const first = !i || ROWS[i - 1].verb !== r.verb, [a, b] = Y[r.id];
    if (first) { const t = f.text(14, a + 12, NAME[r.verb], { size: 19, weight: 700, tone: VERB[r.verb] }); const g = f.text(14, t.b + 1, GLOSS[r.verb], { size: 14, tone: VERB[r.verb], v: "top" }); if (r.label) f.text(X[0] - 22, g.b + 12, r.label, { size: 14, color: "ink2", anchor: "end" }); } else f.text(X[0] - 22, (a + b) / 2, r.label, { size: 14, color: "ink2", anchor: "end" }); });

  const I = [[28, 304], [336, 556], [590, 796]].map(([a, b]) => [a, isle[0], b, isle[1]]);
  [["held", "stock", "Separate keys"], ["published", "stock", "A verifier of its own"], ["held", "budget", "Keys that end"]].forEach(([look, tone, name], i) => { shore([I[i]], 5 + i, [-3, -7.5]); ground([I[i]], look, tone); f.text(I[i][0] + 6, isle[0] - 22, name, { size: 16, weight: 600 }); });
  write(I[0], [["list", "a list"], ["moraine-flat", "Moraine"], "*Geode*, *Zhang-Zhang*"], "stock", I[0][0] + 12);
  f.text(I[0][0] + 128, mid(isle) - 21.5, "from each signer", { size: 14, color: "ink2" }); f.text(I[0][0] + 150, mid(isle), "in all, for 683", { size: 14, color: "ink2" });
  f.text((I[1][0] + I[1][2]) / 2, mid(isle), "*threshold Raccoon*, *Ringtail*\nroom to drown the shift", { size: 14, anchor: "middle", leading: 1.45 });
  write(I[2], [["nilas", "Nilas"], ["freshet", "Freshet"], "*TALUS*"], "budget", I[2][0] + 16);
  f.arrow([X[5] - 20, mid(Y.skip)], [I[2][2] + 4, mid(isle)], { via: [[817, mid(Y.skip)], [817, mid(isle)]], tone: "budget", sw: 2.2, dash: "0.1 5.5", gap: 0, r: 6 });
  f.rect(6, 6, 818, foot - 6, { stroke: "ink2", sw: 1.2, r: 0 });

  let x = 10; const k1 = foot + 20, k2 = k1 + 25, sw = (look, x0) => paint(f, "M" + x0 + " " + (k1 - 7) + "h26v14h-26Z", look, "shared", { layer: "mid", k: 0.7 });
  for (const [look, s] of [["attack", "barred by an attack"], ["proofs", "barred for key-free proofs"], ["open", "no design, no bound"], ["idea", "ideas, not priced"]]) { sw(look, x); x = f.text(x + 31, k1, s, { size: 14 }).r + 12; }
  f.text(x, k1, "*published*", { size: 14 });
  x = f.text(10, k2, "Rests on", { size: 14, weight: 600 }).r + 14;
  for (const [p, s] of [[1, "the standards and ML-DSA's own problems"], [0.5, "other studied problems or sizes"], [0.25, "no known reduction"]]) { dot(x, k2, p); x = f.text(x + 11, k2, s, { size: 14 }).r + 20; }
});
