// The atlas as a chart of a polar coast: the cells of data/atlas.json gathered into places, and the ground that each place shows.
import fs from "node:fs";
import { VERB, SEPARATE, lookOf, standing, paint, patterns, ice } from "./atlas-marks.mjs";
import { coast, whiteout, smooth, angular, ticks, inward } from "./atlas-coast.mjs";
export const A = JSON.parse(fs.readFileSync(new URL("./data/atlas.json", import.meta.url)));
const SPLIT = A.cells.find((c) => c.id === "lasting.split.many.unaided");
// Split for many unaided signers is partly barred: the place shows the bound on fresh pieces, and the short-life forms stand inside it.
export const PARTLY = "lasts.split.many.unaided", EARNED = SPLIT.entries.filter((e) => e.short), TRIES = /\d[\d,]*\d/.exec(SPLIT.floor.say.replace(/\$[^$]*\$/g, ""))[0];
// What one outside helper sends, and the size of a block, from the words of an entry.
export const block = (e) => /block of (\d+ MB)/.exec(e.tag + "; " + e.long)[1];
export const helper = (e) => /(?:helper: |sends? (?:about )?)([\d.]+ [kM]B)/.exec(e.tag + "; " + e.long)[1];
export const RELY = ["outsider", "majority", "helped", "unaided"], MERGE = ["never", "once", "more"];
const TEST = { skip: ["skip"], split: ["split"], hide: ["std", "one"], publish: ["publish"] }, JOINT = ["shares", "cipher"], BOTH = "shares or\nciphertexts";
const meets = (at, want) => Object.entries(want).every(([q, v]) => at[q] === undefined || at[q].split("+").some((o) => [v].flat().includes(o)));
// A place on the sheet covers one or more cells, and shows the most hopeful of their verdicts.
const ORDER = ["held", "published", "short", "idea", "carried", "open", "dominated", "proofs", "attack", "void"];
function place(id, at, tone, pool = A.cells) {
  const rank = (c) => (pool === corner && at.size === "few" && c.verdict === "void" ? -1 : ORDER.indexOf(lookOf(c)) - (c.at.test === "one" ? 0.5 : 0)), cells = pool.filter((c) => meets(c.at, at)).sort((a, b) => rank(a) - rank(b));
  if (!cells.length) throw new Error("no cell at " + id);
  if (id === PARTLY) cells[0] = { ...cells[0], entries: [], verdict: "barred", force: "proofs", say: "fresh pieces: " + TRIES + "+ unsteered attempts a pass, for $2^{64}$ signatures" };
  if (id === "lasts.split.many.corner") cells[0] = { ...cells[0], say: undefined, bounds: undefined };
  const look = lookOf(cells[0]), lead = cells.filter((c) => lookOf(c) === look || standing(lookOf(c)));
  return { id, at, tone, cells, look, cell: cells[0], entries: lead.flatMap((c) => c.entries ?? []), rest: cells.filter((c) => !lead.includes(c)) };
}
const FEW = "pieces,\n**few:** " + A.questions.find((q) => q.id === "size").options[0].size.join(" of ");
const NONCE = { few: [FEW, { nonce: "pieces", size: "few" }], many: ["pieces,\n**many** sign", { nonce: "pieces", size: "many" }], pieces: ["pieces", { nonce: "pieces" }], shares: ["shares", { nonce: "shares" }], cipher: ["ciphertexts", { nonce: "cipher" }], joint: [BOTH, { nonce: JOINT }], any: ["any nonce", {}] };
const NEXT = { cap: "no next key: a cap", vouch: "members vouch", root: "a root key certifies" }, LANDS = { lasts: { verifier: "shared", life: "lasts" }, own: { verifier: "own", travel: "joint" } };
// FROST's corner is a fifth column: each of its cells names the row that it extends. It is for many signers, so its rows for few are sea.
const corner = A.corner.cells.map((c) => { const { rely, ...at } = A.cells.find((x) => x.id === c.row + ".unaided").at; return { ...c, verdict: at.size === "few" ? "void" : c.verdict === "barred" ? "barred" : "open", id: c.row + ".corner", at }; });
// The rows of a land: [{id, verb, label, places}]. Two rows join where the answer that parts them changes no verdict.
function rows(land) { const out = [];
  for (const verb of Object.keys(VERB)) { const tone = land === "own" ? "stock" : VERB[verb];
    const make = (k) => { const id = land + "." + verb + "." + k, at = { ...LANDS[land], test: TEST[verb], ...NONCE[k][1] };
      return { k, id, land, verb, label: land === "own" ? "" : NONCE[k][0], places: [...RELY.map((c) => place(id + "." + c, { ...at, rely: c }, tone)), ...(land === "lasts" ? [place(id + ".corner", at, tone, corner)] : [])] }; };
    const same = (a, b) => RELY.every((_, j) => { const p = a.places[j], q = b.places[j]; return p.cell === q.cell || (p.look === q.look && !standing(p.look) && p.cell.say === q.cell.say); });
    const join = (a, b, k) => (a.length === 1 && b.length === 1 && same(a[0], b[0]) ? [make(k)] : [...a, ...b]);
    out.push(...join(join([make("few")], [make("many")], "pieces"), join([make("shares")], [make("cipher")], "joint"), "any")); }
  for (const r of out) for (const p of r.places) if (!p.id.endsWith("corner") && p.id !== PARTLY && p.cells.some((c) => c.at.test === p.cell.at.test && lookOf(c) !== p.look)) throw new Error("two verdicts in one place: " + p.id);
  return out; }
// Keys that end keep the rows of the data, and a row that spans verbs comes after the verbs.
function ending() { const seen = new Map();
  for (const c of A.cells) if (c.at.life === "ends") { const { rely, ...at } = c.at; seen.set(JSON.stringify(at), at); }
  const order = [...Object.keys(VERB), "hide+publish", "split+hide+publish"], nexts = Object.keys(NEXT);
  return [...seen.values()].map((at) => { const verb = Object.keys(VERB).filter((v) => TEST[v].some((t) => at.test.split("+").includes(t))).join("+"), k = at.size ?? (at.nonce === "shares+cipher" ? "joint" : at.nonce ?? "any");
    const id = "ends." + verb + "." + (verb === "skip" && k === "any" ? at.next : [at.next, k].filter(Boolean).join("-")), want = Object.fromEntries(Object.entries(at).map(([q, v]) => [q, v.split("+")]));
    const label = verb === "skip" && k === "any" ? NEXT[at.next] : !at.next ? NONCE[k][0] : at.next === "cap" ? NONCE[k][0].replace(/^(\w+),?/, "$1, cap" + (at.size ? "," : "")) : NONCE[k][0] + ", key renewed";
    return { id, land: "ends", verb, label, rank: order.indexOf(verb) * 1000 + (at.next ? nexts.indexOf(at.next) : 9) * 10 + Object.keys(NONCE).indexOf(k), places: RELY.map((c) => place(id + "." + c, { ...want, rely: c }, VERB[verb] ?? "stock")) }; }).sort((a, b) => a.rank - b.rank); }
const travel = (t, m) => place("separate." + t + (m ? "." + m : ""), { verifier: "separate", travel: t, ...(m ? { merge: m } : {}) }, SEPARATE);
export const ROWS = { lasts: rows("lasts"), ends: ending(), separate: ["beside", "inside"].map((t) => ({ id: "separate." + t, land: "separate", places: MERGE.map((m) => travel(t, m)) })),
  own: [...rows("own"), { id: "own.sum", land: "own", verb: "sum", label: "a sum travels", places: [place("own.sum.any", { verifier: "own", travel: "sum" }, "stock", A.cells.filter((c) => c.at.travel === "sum"))] }] };
// What travels with no proof lies on small islands of its own.
export const ISLETS = ["all", "sample", "sum"].map((t) => travel(t));
export const PLACES = [...Object.values(ROWS).flat().flatMap((r) => r.places), ...ISLETS], PLACE = Object.fromEntries(PLACES.map((p) => [p.id, p]));
export const placeOf = (cell) => PLACES.find((p) => p.cells.some((c) => c.id === cell));

// The sheet. X holds six lines across, isles the edges of the islands, H the height of each row, and tops the gaps above the lands.
export function sheet({ X, isles, H, top, gaps, band = 0, isle }) {
  const R = {}, Y = {}, span = {}; let y = top;
  ["lasts", "ends", "separate", "own"].forEach((land, i) => { y += i ? gaps[i - 1] : 0; const y0 = y;
    ROWS[land].forEach((r, k) => { if (k && r.verb !== ROWS[land][k - 1].verb) y += band; const a = y, b = (y += H(r)); Y[r.id] = [a, b];
      r.places.forEach((p, j, all) => (R[p.id] = land === "separate" ? [isles[j + 1][0], a, isles[j + 1][1], b] : [X[j], a, X[j === all.length - 1 && land !== "lasts" ? 5 : j + 1], b])); });
    if (land === "separate") { const h = ISLETS.map((p) => (isle ? isle(p) : (y - y0) / 3)), gap = (y - y0 - h.reduce((a, x) => a + x)) / 2; let v = y0; ISLETS.forEach((p, j) => { R[p.id] = [isles[0][0], v, isles[0][1], v + h[j]]; v += h[j] + gap; }); }
    span[land] = [y0, y]; });
  return { X, R, Y, span, bottom: y, band };
}
// Neighbouring places that are drawn with one outline: held ground of one verb, and other ground with one reason.
const kin = (p) => { const [land, verb] = p.id.split("."), say = p.cell.say ?? "", by = (p.cell.carried_by ?? p.cell.beaten_by ?? [])[0];
  if (p.look === "open" && p.id.endsWith(".corner")) return "corner";
  if (standing(p.look)) return land === "ends" || land === "separate" || verb === "sum" ? p.id : p.look + land + (land === "own" && p.look !== "idea" ? "" : verb);
  if (p.look === "attack" || p.look === "proofs") return p.look + p.id.replace(/[^.]*$/, "");
  return [p.look, land, say, p.look === "carried" ? verb + (/no gain/.test(say) ? by : "") : ""].join(); };
export function groups(S) { const left = new Set(PLACES), out = [], g = S.band + 1, touch = (a, b) => { const p = S.R[a.id], q = S.R[b.id], w = Math.min(p[2], q[2]) - Math.max(p[0], q[0]), h = Math.min(p[3], q[3]) - Math.max(p[1], q[1]); return (w > 1 && h > -g) || (h > 1 && w > -1); };
  for (const s of PLACES) { if (!left.delete(s)) continue; const list = [s]; for (let i = 0; i < list.length; i++) for (const t of [...left]) if (kin(list[i]) === kin(t) && touch(list[i], t)) { left.delete(t); list.push(t); } out.push(list); }
  return out; }
const join = (S, list) => { const r = list.map((p) => [...S.R[p.id]]); for (const a of r) if (r.some((b) => b[0] < a[2] - 1 && b[2] > a[0] + 1 && b[1] - a[3] > 0.5 && b[1] - a[3] <= S.band + 1)) a[3] += S.band; return r; };
export const sea = (f) => f.c.seed.fill;

// One piece of ground in the look of its verdict. k scales the detail.
export function ground(f, rects, look, tone, o = {}) {
  const k = o.k ?? 1, seed = 11 + Math.round(rects[0][0] + 3 * rects[0][1]), rugged = look === "attack" || look === "proofs", small = rects.every((r) => r[3] - r[1] < 60 * k);
  const c = o.whiteout ? whiteout(rects[0], k, seed) : k < 1 ? coast(rects, { levels: [1], amp: 0.5, wave: 12, soft: 0.5, seed, step: 0.5, eps: 0.25 })[0] : coast(rects, { levels: [(o.inset ?? 4) * k], amp: (o.amp ?? (rugged ? 3.8 : small ? 2.4 : 3.8)) * k, wave: (rugged ? 24 : 52) * k, soft: (o.soft ?? (small ? 5 : 8)) * k, seed, step: 2 })[0], d = (o.whiteout ? angular : smooth)(c);
  paint(f, d, look, tone, { k, layer: o.layer, bare: k < 1 && !standing(look) && rects.every((r) => r[3] - r[1] < 4.4), sea: look === "void" ? sea(f) : undefined });
  if (look === "attack" && k === 1) for (const L of c) f.path(ticks([...L, L[0]], 6.5, o.tick ?? 6, inward(L)), { stroke: "ink", sw: 1.3, cap: "butt", opacity: 0.85, layer: o.layer ?? "back" });
  return d;
}
// Sea, coasts and ground of the whole sheet, inside the frame [left, top, right, bottom].
export function chart(f, S, frame, k = 1) {
  const L = { layer: "back" }, [fl, ft, fr, fb] = frame, out = {};
  patterns(f, k); f.rect(fl, ft, fr - fl, fb - ft, { fill: sea(f), r: 0, ...L });
  const shore = (land, seed, amp, depth, capes) => { const [a, b] = S.span[land], edge = (p) => p.look === "void" && p.id.endsWith(".corner"), rects = ROWS[land].flatMap((r) => join(S, r.places.filter((p) => !edge(p)))).map((r) => [r[0], Math.max(a, r[1] - S.band), r[2], r[3]]);
    const c = coast(rects, { levels: [-4.5, ...depth].map((x) => x * k), amp: amp * k, wave: 58 * k, soft: 8 * k, seed, step: k < 1 ? 1 : 2.5, discs: capes.map(([u, v, d, r]) => [S.X[0] + (S.X[5] - S.X[0]) * u, (v ? b : a) + d * k, r * k]) });
    c.slice(1).forEach((l, i) => f.path(smooth(l), { stroke: "seed", sw: 0.9 * Math.sqrt(k), opacity: 0.5 - 0.2 * i, ...L })); f.path(smooth(c[0]), { fill: ice(f), sw: 0, ...L }); f.path(smooth(c[0]), { stroke: "ink2", sw: 1.4 * Math.sqrt(k), ...L }); };
  shore("lasts", 3, 5.6, k < 1 ? [-10] : [-9, -13.5], [[0.16, 1, -16, 24], [0.22, 1, -12, 25], [0.29, 1, -17, 24], [0.66, 1, -14, 24], [0.72, 1, -8, 24], [0.78, 1, -13, 24], [0.97, 1, -16, 22]]);
  shore("ends", 8, 5, k < 1 ? [-10] : [-9, -13.5], []);
  shore("own", 5, 5.6, k < 1 ? [-10] : [-9, -13.5], []);
  for (const g of groups(S)) { const p = g[0], land = p.id.split(".")[0], rects = join(S, g), one = rects.length === 1 || rects.every((r) => r[1] === rects[0][1]);
    if (p.look === "void" && (land === "separate" || p.id.endsWith(".corner"))) continue;
    if (land === "separate" && k === 1) coast(rects, { levels: [1, -4], amp: 3.5, wave: 44, soft: 9, seed: 9, step: 2 }).forEach((l, j) => f.path(smooth(l), { stroke: "seed", sw: 0.9 * Math.sqrt(k), opacity: 0.5 - 0.2 * j, ...L }));
    const box = [Math.min(...rects.map((r) => r[0])), Math.min(...rects.map((r) => r[1])), Math.max(...rects.map((r) => r[2])), Math.max(...rects.map((r) => r[3]))];
    const d = land === "ends" && one && k === 1 ? ground(f, [box], p.look, p.tone, { k, whiteout: true }) : ground(f, rects, p.look, p.tone, { k, ...(land === "separate" ? { inset: 6, amp: 3.5, soft: 9 } : {}) });
    for (const q of g) out[q.id] = d; }
  return out;
}
export function star(f, x, y, r) { f.poly(Array.from({ length: 16 }, (_, i) => { const R = i % 2 ? r * 0.3 : i % 4 ? r * 0.62 : r, a = -Math.PI / 2 + i * Math.PI / 8; return [x + R * Math.cos(a), y + R * Math.sin(a)]; }), { fill: "ink", stroke: "ink", sw: 0.6, layer: "top" }); }
