// The planes of the atlas, from data/atlas.json: main designs and published schemes. Prices at sizes that a cell does not print come from data/planes-small.json.
import fs from "node:fs";
import { SEED_S, bytes } from "./designs.mjs";
const read = (p) => JSON.parse(fs.readFileSync(new URL(p, import.meta.url), "utf8"));
const A = read("./data/atlas.json"), PARENT = new Map(read("../../map/data.json").schemes.map((s) => [s.id, s.parent])), SMALL = read("./data/planes-small.json");
// Pingo for helpers on stock pieces stands a rung nearer than the form that the map prices, on the same terms (proofs/glaze-helpers-whole.md).
{ const c = A.cells.find((x) => x.id === "lasting.one.few.helped"), e = c.entries.find((x) => x.scheme === "pingo-wider-check"), id = "pingo-helpers-stock";
  c.entries.push({ ...e, scheme: id, far: "2", best: false, bytes: SMALL.rows.find((r) => r.scheme === id).value }); PARENT.set(id, e.scheme); }
const ENTRIES = A.cells.flatMap((c) => c.entries ?? []).filter((e) => !e.idea);

// Rung 1 has two bands: the proof leaves the signature's hash alone, or it programs the hash.
export const RUNG_TEXT = { "1h": "**any hash:** the standards, $H$ left alone", 1: "**oracle:** the same, $H$ programmed", 2: "ML-DSA-65's own lattice problems", 3: "the same problems at other sizes", "4a": "another well-studied problem", "4b": "no known reduction" };
export const BANDS = A.plane_rungs.map((r) => r.id).filter((k) => RUNG_TEXT[k]), FROST = A.yardsticks.find((y) => y.scheme === "frost").bytes;
export const END = 5e8; // the end of the axis
export const NOT_ASKED = "rounds, what follows a lie, state, key generation and resharing, passive or active, static or adaptive.";
const rely = A.questions.find((q) => q.id === "rely");
export const RELY = { text: rely.text, options: rely.options.filter((o) => o.id !== "outsider").map((o) => [o.short, o.name]) };
export const price = (v) => (v >= 1e9 ? +(v / 1e9).toPrecision(2) + " GB" : v >= 1e7 ? Math.round(v / 1e6) + " MB" : v >= 1e6 ? +(v / 1e6 + 1e-9).toFixed(1) + " MB" : v >= 3e5 && v % 1e4 === 5e3 ? v / 1e3 + " kB" : bytes(v));
export const count = (v, exact) => (exact ? v.toLocaleString("en-US") : v >= 1e6 ? +(v / 1e6).toPrecision(2) + " million" : (v >= 2e3 ? +v.toPrecision(v >= 1e5 ? 3 : 2) : Math.round(v)).toLocaleString("en-US"));
const of = (t, n) => t.toLocaleString("en-US") + " of " + n.toLocaleString("en-US");

// Words only: a full name, then a short form, and a third for a band that shows no other member of the family.
const BEFORE = /^(packed|robust|flat|two-layer|helped|majority|unaided)$/;
const NAME = { "rime-flags": ["Rime, bits first", "Rime"], "rime-majority": ["Rime on a ramp", "ramp"], "rime-earned": ["Rime, earned", "earned"], "rime-earned-87": ["Rime, earned", "earned"],
  "glaze-lasting-levers": ["Glaze on samples", "Glaze"], "pingo-wider-check": ["Pingo, helpers", "Pingo"], "pingo-helpers-stock": ["Pingo, helpers", "Pingo"], "glaze-dealt-check": ["Pingo, helpers", "Pingo"],
  ogive: ["Ogive"], "ogive-gauss": ["Ogive"], "block-sessions-ring": ["Moulin in blocks", "in blocks"], "moulin-packed": ["packed Moulin"], frazil: ["Frazil"], "frazil-alone": ["Frazil, few signers", "Frazil, few"], "tables-large": ["Frazil, large groups", "Frazil, large"], "tables-robust": ["robust Frazil", "robust"],
  "outside-tables": ["Frazil, helpers", "Frazil"], serac: ["Serac"], yedoma: ["Yedoma"], "exact-outside": ["Yedoma, servers", "Yedoma"], "gyre-band": ["Gyre, band opening", "Gyre, band"], "gyre-keyless-helpers": ["Gyre, helpers", "Gyre"],
  "nunatak-cores": ["Nunatak on cores", "Nunatak"], "stateless-four": ["stateless"], "moraine-two-layer": ["two-layer Moraine", "two-layer"], "moraine-flat": ["flat Moraine"], "agg-flat-digest": ["flat, digest", "digest"], "agg-flat-registered": ["flat, registered", "registered"], "agg-two-layer-high": ["two-layer"], "plain-list": ["list"],
  "compact-certificates": ["compact certificate", "compact"], "krt24-static": ["KRT24"], zz26: ["Zhang-Zhang"], ts23: ["Tomita-Shikata"], "labrador-falcon": ["Aardal et al."], bgg18: ["thresholdizer"] };
function names(e, here) {
  if (NAME[e.scheme]) return NAME[e.scheme];
  const q = e.qual === here || e.kind === "published" ? null : e.qual;
  return !q ? [e.name] : [BEFORE.test(q) ? q + " " + e.name : /^on /.test(q) ? e.name + " " + q : e.name + ", " + q, q, e.name];
}
// Designs whose price stands on other terms, and forms short of the goal. They stand beside the staircase, with these words.
const TERMS = { "rime-flags": "weaker notion", "rime-majority": "restarts end it", "rime-earned": "$2^{44}$ attempts", "rime-earned-87": "$2^{44}$ attempts", "glaze-lasting-levers": "counted set-ups", "agg-two-layer-high": "near category 3" };
// Forms that lie beside another form of their design, on the same rung.
const HIDDEN = ["block-sessions", "glaze-lasting-pool", "glaze-lasting-samples", "frazil-two", "nunatak-three-flights", "list-certificate"];
const TEST = { skip: "skip", split: "split", std: "hide", one: "hide", hide: "hide", "std+one": "hide", publish: "publish", mpc: "hide", fhe: "hide", proof: "proof" };
const BAR = { skip: (w) => ["skip: " + w.label, "skip: barred"], split: (w) => ["split needs " + w.label + " attempts or more", "split: " + w.label + " or more", "split: " + w.label + "+ attempts", "split: " + w.label + "+"], proof: (w) => [w.label] };

// The row of costs that prices a scheme in a plane: its own size if the map has it, else the cell's entry.
function priced(e, P) {
  const rows = [...SMALL.rows.filter((c) => c.scheme === e.scheme && e.what === "bytes-later" && (c.rely ?? P.at.rely) === P.at.rely), ...ENTRIES.filter((c) => c.scheme === e.scheme && c.what === e.what && c.bytes).map((c) => ({ t: c.t, n: c.n, f: c.f, value: c.bytes, tag: c.tag, apart: c.apart, least: c.least }))], fits = (c) => c.t === P.t && c.n === P.n && c.f >= P.f && !c.near && !/\d of \d|[TN] = /.test(c.tag ?? "");
  if (e.bytes && (fits(e) || (e.t === P.t && e.n === P.n && (P.n > 5 || e.f >= P.f)))) return { ...e, work: P.n > 5 ? SMALL.work[e.scheme] ?? 1000 * SEED_S[e.scheme] : undefined };
  const own = e.bytes && rows.filter(fits).sort((a, b) => +!!a.other - +!!b.other || a.value - b.value)[0];
  if (own) return { ...e, ...own, bytes: own.value, far: [e.far, own.rung].sort().filter(Boolean).at(-1), tag: own.tag, apart: own.apart, least: own.least, work: own.work };
  if (P.n > 5 || !e.bytes) return e;
  const near = rows.filter((c) => c.t <= 2 * P.t && c.n <= 13 && !c.near && !/\d of \d/.test(c.tag ?? "") && c.f >= Math.min(P.f, 1) && c.f >= P.f - (c.t < P.t ? 1 : 0)).sort((a, b) => Math.abs(a.n - P.n) + Math.abs(a.t - P.t) - Math.abs(b.n - P.n) - Math.abs(b.t - P.t))[0];
  return near && { ...e, ...near, bytes: near.value, tag: near.tag, apart: near.apart, least: near.least };
}
// Why a price stands at another setting than its plane, if it does: the reasons, the weightiest first. Remarks on proofs and sources are no setting.
function off(c, P) {
  const same = c.t === P.t && c.n === P.n, why = [], all = (c.tag ?? "").split(/[,;] /), stated = !(c.t && c.n) && all.find((x) => /^\d+ of \d+$/.test(x));
  const remark = /^(estimated|at most|with an enclave|all sign|for an epoch|not built|one message|our sum|any T|[TN] = \d+|\d+ corrupt|\d+ of \d+)$|^(as priced|by |rung |retries )|signers$/;
  const tags = all.filter((x) => x && !remark.test(x) && !(P.at.verifier !== "shared" && /^(128-bit level|a dealer)$/.test(x)) && !(P.at.rely === "helped" && x === "all N present"));
  if (stated) why.push(stated); else if (!same && (c.t || c.n)) why.push(c.t && c.n ? (c.t === c.n && c.t > 999 ? count(c.t, 1) + " sign" : of(c.t, c.n)) : c.t ? count(c.t, 1) + " sign" : count(c.n, 1) + " parties"); else if (same && c.f < P.f) why.push(c.f + " corrupt");
  if (c.apart || c.least || !same) why.push(...tags.map((x) => x.replace("online part", "online").replace("without the proof", "no proof")).filter((x) => !why.length || x.length <= 16));
  if (c.least && !why.some((x) => /online|no proof|helper|response/.test(x))) why.push("online");
  if (c.passive && !why.includes("passive")) why.push("passive");
  return why.slice(0, 2);
}
const walk = (ps) => { const out = []; let best = Infinity;
  for (const k of BANDS) { const here = ps.filter((p) => p.band === k).sort((a, b) => a.bytes - b.bytes); if (!here.length) continue;
    // A variant takes the place of the design that it varies only if it saves more than a fifth, and a smaller saving makes no step.
    const c = here.find((p) => p.id === here[0].parent && p.bytes <= 1.25 * here[0].bytes && p.bytes < 0.8 * best) ?? here[0];
    if (c.bytes < 0.8 * best) { best = c.bytes; out.push(c); } }
  return out; };

// What a crowded band keeps first, after the staircase.
const WEIGHT = { "lasts.majority.25": { "tables-large": 840, pingo: 830, "moulin-packed": 830, serac: 810, "nunatak-cores": 800, "rime-majority": 780, "gyre-band": 700, gyre: 700, "pingo-wider-check": 500, "tables-robust": 0, "moulin-majority": 0, "glaze-dealt-check": 0 },
  "lasts.helped.25": { "gyre-helped": 800, "frazil-alone": 700, yedoma: 700, "nunatak-cores": 650, serac: 600, "pingo-wider-check": 0 },
  "lasts.unaided.25": { "moulin-unaided": 900, "glaze-lasting-levers-87": 880, "glaze-lasting-levers": 870, "rime-earned-87": 860, "rime-earned": 500, glaze: 0 } };
const NOTE = { "lasts.majority.25": () => "All 25 prepare for Frazil, Serac, Nunatak on cores and packed Moulin, and stay online for Yedoma. The seconds are on AES streams (Frazil takes 184 s on KMAC). Yedoma's bytes are a count, and its run scales to 51 kB. Pingo, Moulin, Gyre and Frazil for large groups work about a second or less, Serac and Nunatak tens of seconds.",
  "lasts.helped.25": () => "All 25 take part in each signature of Pingo and stay online for Yedoma. For the others all 25 prepare and 13 sign, but Graupel needs no helper and stands at its price for 17 signers. Moulin's bytes are computed, and its runs had 17 signers.",
  "lasts.unaided.25": () => "Graupel was run on a dealt key. Moulin in blocks pays a block of 249 MB before its first signature. Glaze on samples counts its set-ups, and its records can end a key. Earned responses have a proof for $2^{44}$ attempts. On ML-DSA-87's verifier a narrower key stands at ML-DSA-65's level by estimate.",
  "lasts.majority.5": () => "All five prepare for Serac, Nunatak and Frazil, and stay online for Yedoma. Serac, Nunatak and Yedoma are priced beside two corrupt, and Frazil with its five optimisations for a named set. On rung 3, Ogive draws Gaussian pieces and puts its images on a grid.",
  "lasts.helped.5": () => "All five take part in each signature of Pingo, which draws stock pieces on rung 2, and stay online for Yedoma.",
  "lasts.helped.3": () => "Ogive's third holder answers after the message, and on rung 3 Ogive draws Gaussian pieces and puts its images on a grid. All three stay online for Yedoma. In Nunatak one signer relays.",
  outsider: () => "Helpers and servers send more than the signers: 21 kB each for Frazil, 0.84 MB for Gyre and 77 kB for Yedoma." };
const made = {};
export function panel(id) {
  if (made[id]) return made[id];
  const [life, here, n] = id.split("."), grid = here !== undefined;
  const plane = A.planes.find((p) => (grid ? p.at.life === life && p.at.rely === here && p.n === +n : p.at.rely === id || p.at.verifier === id));
  if (!plane) return { id, head: here, setting: "2 of 3 sign", void: "Two signers have no majority that tolerates a cheater. If all three holders take part, the design stands under helped." };
  const size = grid && +n === 25 ? rely.options.find((o) => o.id === here).many : [plane.t, plane.n, plane.f];
  const P = { id, at: plane.at, t: size[0], n: size[1], f: size[2], dashed: grid, yard: !!plane.corner || id === "own" };
  P.head = grid ? here : { outsider: "an outsider is honest", separate: "separate keys", own: "a verifier of its own" }[id];
  P.count = P.n === 25 && grid && rely.options.find((o) => o.id === here).count;
  P.setting = id === "separate" ? count(P.t) + " sign alone; bytes to verify" : id === "own" ? of(P.t, P.n) + " sign; most at 128 bits" : of(P.t, P.n) + " sign, " + P.f + " corrupt";
  P.oneRung = id === "separate"; // a signer who signs alone leaves the hash alone
  if (id === "own") { P.voidBands = ["1h", "1"]; const there = [...new Set(A.cells.filter((c) => c.at.verifier === "own").flatMap((c) => c.entries ?? []).filter((e) => e.far === "1").map((e) => (e.kind === "ours" ? e.name : "*" + e.name + "*")))];
    P.voidSay = "No price on rung 1, where " + there.slice(0, -1).join(", ") + " and " + there.at(-1) + " stand."; }
  if (plane.corner) P.corner = { ...plane.corner, bands: plane.corner.rungs, name: "FROST's corner" };
  const three = P.n === 3 && here === "helped";
  const cells = A.cells.filter((c) => Object.entries(plane.at).every(([q, v]) => c.at[q] === v || (three && c.at[q] === "majority")) && (!c.at.size || c.at.size.split("+").includes(P.n > 10 ? "many" : "few")));
  const seen = new Map();
  for (const c of cells) for (const e of c.entries ?? []) { if (e.idea || e.kind === "classical" || e.listed || HIDDEN.includes(e.scheme) || (id === "own" && !c.at.test) || !BANDS.includes(e.far) || /a rule of its own/.test(e.tag ?? "") || (e.what && !/^(bytes-later|bytes-first|bytes-online|verify-bytes)$/.test(e.what))) continue;
    const r = c.at.verifier === "separate" && e.what !== "verify-bytes" ? { ...e, bytes: undefined } : priced(e, P), ours = e.kind === "ours"; if (!r || (P.n <= 5 && !r.bytes) || (ours && !r.bytes)) continue;
    if (ours && c.at.verifier === "shared" && (P.n > 5 ? 2 * r.t <= P.t : r.t !== P.t)) continue;
    const [name, brief, alone] = names(e, here), on87 = ours && /ML-DSA-87/.test(r.tag ?? ""), ends = c.at.life === "ends";
    const p = { id: e.scheme + (on87 && !e.scheme.endsWith("87") ? "-87" : ""), name, brief, alone, family: e.name.split(/[ ,]/)[0], parent: PARENT.get(e.scheme), lead: e.lead, show: e.show, bytes: r.bytes, least: r.least, published: !ours, sides: ours, short: !!e.short, guess: r.how === "estimated",
      test: c.at.verifier === "separate" ? (/all|sample/.test(c.at.travel) ? "list" : "proof") : TEST[c.at.test.split("+")[0]], nonce: c.at.nonce, band: r.far === "1" && (SMALL.plain.includes(e.scheme) || c.at.verifier === "separate") ? "1h" : r.far,
      life: ends && r.life, work: r.work >= 2000 ? Math.round(r.work / 1000) + " s" : undefined };
    if (p.bytes) { const setting = ours && r.t === P.t && r.n === P.n && r.f >= P.f && !r.terms ? [] : off(r, P), terms = on87 ? "ML-DSA-87" : TERMS[e.scheme] ?? r.terms;
      const why = [...(id === "outsider" && ends ? ["key ends"] : []), ...(ours ? setting.slice(0, terms && r.terms ? 0 : 1) : setting), ...(terms ? [terms] : [])].slice(0, 2); p.off = why.join(", ") || undefined; p.why = why[0];
      if (terms) Object.assign(p, { caveat: true, named: true, keep: true });
      // A published point keeps the size, level or scheme that its authors state.
      if (p.off && /^(quorus|beskar)$/.test(e.scheme)) p.off = p.why = "$T = " + r.t + "$";
      const level = p.off && p.published && /ML-DSA-(44|87)|Falcon/.exec(r.tag ?? "")?.[0]; if (level && !p.why.includes(level)) { p.off = (/passive/.test(p.off) ? "passive" : p.why.replace(" sign", "")) + ", " + level; p.why = level; }
      if (p.short && !p.off) throw new Error("no words on the terms of " + p.id); }
    const k = p.name + p.band + (p.off ? p.off : p.bytes), had = seen.get(p.id) ?? seen.get(k); if (had) continue; seen.set(p.id, p); seen.set(k, p); }
  P.points = [...new Set(seen.values())];
  const from = !grid ? (id === "outsider" ? [["lasts.unaided.25", "less"]] : []) : [...(here !== "unaided" ? [[life + ".unaided." + n, "less"]] : []), ...(life === "ends" ? [["lasts." + here + "." + n, "lasts"]] : [])];
  P.carried = walk(from.flatMap(([x, side]) => panel(x).front.map((p) => ({ ...p, from: side }))));
  P.front = walk([...P.points.filter((p) => p.bytes && !p.off && !p.guess), ...P.carried]);
  const reach = (k) => Math.min(...P.front.filter((p) => BANDS.indexOf(p.band) <= BANDS.indexOf(k)).map((p) => p.bytes));
  for (const p of P.points) p.weight = WEIGHT[id]?.[p.id] ?? (!p.bytes ? +(p.show || p.lead <= 1) : p.published ? (p.lead <= 2 || p.show ? 700 - 40 * p.lead + (p.off ? 0 : 400) : 120) : p.caveat ? 800 : 620 - 60 * p.lead);
  for (const p of P.points) if (/^(zz26|geode|labrador-falcon)$/.test(p.id)) p.weight = 900;
  for (const p of P.points) if (p.id === "tables-large" || (p.id === "graupel" && here === "unaided")) p.priced = true; else if (/^moulin-(packed|unaided)$/.test(p.id)) Object.assign(p, { caveat: true, alone: undefined });
  for (const p of P.points) p.ahead = p.bytes < reach(p.band);
  for (const p of P.front) { p.front = true; p.weight = 1e5; if (!P.points.includes(p)) P.points.push(p); }
  for (const p of P.points) { p.beside = P.points.some((q) => q !== p && q.weight > p.weight && q.band === p.band && q.family === p.family); if (p.alone && (p.front || !p.beside)) p.brief = p.alone; }
  P.more = P.points.filter((p) => !p.bytes && !p.weight && p.published).length;
  // The bounds on bytes hold for one session, so on rung 1 a key that ends keeps them. Below it, proofs by hints escape them.
  const kept = life === "ends" ? panel("lasts." + here + "." + n).walls.filter((w) => w.floor).map((w) => ({ ...w, bands: w.bands.filter((k) => k[0] === "1") })) : [];
  P.walls = [...kept, ...(plane.walls ?? []).filter((w) => w.force !== "open" && (!w.verb || BAR[w.verb])).map((w) => ({ bands: w.rungs, to: w.to ?? null, force: w.unless ? "unless" : /proof/.test(w.force) ? "proofs" : "attack", floor: w.bounds.includes("lb-signer-bytes"), test: TEST[w.verb], say: w.verb && BAR[w.verb](w, P) }))];
  const door = plane.walls?.find((w) => w.force === "open" || w.unless); if (door) P.door = { bands: door.rungs, say: door.say };
  const outside = plane.walls?.find((w) => w.verb === "proof"); if (outside) P.note = "Hatched: with the hash outside the proof, " + price(outside.to / P.t) + " per signer stay for ML-DSA. Moraine's proofs stand at the 128-bit level.";
  if (NOTE[id]) P.note = NOTE[id]();
  return (made[id] = P);
}
