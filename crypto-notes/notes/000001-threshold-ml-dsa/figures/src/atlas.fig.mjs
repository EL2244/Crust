// The whole design space as a chart of a polar coast. Cells, verdicts, prices and rungs come from data/atlas.json.
import { figure } from "./kit.mjs";
import { D, bytes, time } from "./designs.mjs";
import { VERB, VERB_NAME, SEPARATE, RUNGS, lookOf, standing, question, rung, rungWidth, mark, paint, ice as iceOf } from "./atlas-marks.mjs";
import { ticks } from "./atlas-coast.mjs";
import { A, PARTLY, EARNED, helper, block, RELY, MERGE, ROWS, ISLETS, PLACES, PLACE, placeOf, sheet, groups, chart, ground, star } from "./atlas-sheet.mjs";

// What each place names, one entry a string: the scheme, its name on the sheet and its remarks, parted by bars.
// An arrow marks a design lent by the unaided cell, a plus a variant of the entry above, and @87 the form for ML-DSA-87's verifier.
// In a remark, a word in capitals stands for bytes that the entry gives, and a last underscore joins it to the next remark.
const TALUS = "talus||$2^{14}$ attempts|response alone", SEALED = ["sealed-scalar|sealed attempts", "offline-half|an offline half"], ROOT = (id, who) => [id + "|Nilas under|" + who];
const SHOW = {
  "lasts.split.few.outsider": ["ml-dsaas||as Mithril", "←rime|Rime", "two-halves|two halves"],
  "lasts.split.few.majority": ["rime-majority|Rime on a ramp|restarts can_|end the key", "←rime|Rime"],
  "lasts.split.few.helped": ["full-attendance-stock|all-live signer", "packed-responses|packed|responses"],
  "lasts.split.few.unaided": ["pebble", "rime|Rime", "+rime-flags|bits first|an accept bit_|counts as release", "mithril||$2^{50}$ queries"],
  "lasts.split.many.outsider": ["two-halves|two halves", "warded-signer|warded signer"],
  "lasts.split.many.majority": ["rime-majority|Rime on a ramp|restarts can_|end the key", "rime-in-turns|Rime in turns", "committee-signer|committees"],
  "lasts.split.many.helped": ["full-attendance|all-live signer", "correlated-parts|correlated parts"],
  "lasts.hide.few.outsider": SEALED, "lasts.hide.many.outsider": SEALED,
  "lasts.hide.few.majority": ["ogive-gauss|Ogive|any two_|hold the key"],
  "lasts.hide.few.helped": ["pingo-wider-check|Pingo|all five take part"],
  "lasts.hide.few.unaided": ["glaze|Glaze|a dealt key", "glaze-lasting-levers|Glaze on samples"],
  "lasts.hide.many.majority": ["pingo|Pingo|a pool for_|each signer set"],
  "lasts.hide.many.helped": ["glaze-dealt-check|Pingo|dealt masks|all 25 take part"],
  "lasts.hide.many.unaided": ["glaze-lasting-levers|Glaze on samples|a first signature|set-ups are counted", "+glaze-lasting-levers@87|on ML-DSA-87|a narrower key"],
  "lasts.hide.shares.outsider": ["outside-tables|Frazil|helpers hold_|the key|helper: HELPER", "exact-outside|Yedoma|servers hold_|the key", "duolithium||helper: HELPER", "trilithium||helper: HELPER"],
  "lasts.hide.shares.majority": ["frazil|Frazil|all 25 prepare|" + time(D.frazil.work.value), "+tables-robust|robust", "+tables-large|large groups|" + time(D["frazil-large"].work.value), "serac|Serac", "yedoma|Yedoma|standard's tests|all 25 online", "moulin-packed|packed Moulin", "moulin-majority|Moulin", "+moulin-quorum|on a quorum", "quorus", "beskar||a fuller count", "quorus-2|Quorus 2.0"],
  "lasts.hide.shares.helped": ["moulin-helped|Moulin|each batch needs all 25", "frazil-alone|Frazil|named signers", "serac|Serac", "yedoma|Yedoma|all 25 online"],
  "lasts.hide.shares.unaided": ["moulin-unaided|Moulin", "+block-sessions-ring|in blocks|BLOCK ahead", "shield||online part", "triptych||ONLINE online"],
  "lasts.hide.cipher.outsider": ["graupel-outside-evaluator|an outside|evaluator"],
  "lasts.hide.cipher.majority": ["graupel-turns|Graupel by turns", "graupel-robust|robust Graupel", "generic-dispersed|dispersed signer"],
  "lasts.hide.cipher.helped": ["graupel-turns|Graupel by turns", "generic-dispersed|dispersed signer"],
  "lasts.hide.cipher.unaided": ["graupel|Graupel|run on a dealt key|seconds of work", "thed||passive|ML-DSA-44", "bgg18|thresholdizer"],
  "lasts.publish.shares.outsider": ["gyre-keyless-helpers|Gyre|helper: HELPER", "staged-helpers|the stored value"],
  "lasts.publish.shares.majority": ["nunatak-cores|Nunatak on cores|all 25 prepare", "gyre|Gyre|all 25 in each batch", "+gyre-band|band opening", "stateless-four|stateless signer|1 corrupt"],
  "lasts.publish.shares.helped": ["gyre-helped|Gyre", "nunatak-cores|Nunatak on cores", "nunatak|Nunatak|one signer relays"],
  "lasts.publish.shares.unaided": ["nunatak-two|Nunatak for two", "nunatak-ot|Nunatak on OT", "gyre-unaided|unaided Gyre"],
  "lasts.publish.cipher.majority": ["gyre-packed|encrypted Gyre|packed"], "lasts.publish.cipher.helped": ["gyre-packed|encrypted Gyre|packed"], "lasts.publish.cipher.unaided": ["gyre-encrypted|encrypted Gyre"],
  "ends.skip.cap.outsider": ["talus||enclave form|response alone", "flooded-halves|flooded halves"],
  "ends.skip.cap.majority": [TALUS, "whiteout-helped|helped Whiteout"], "ends.skip.cap.helped": [TALUS, "whiteout-helped|helped Whiteout"],
  "ends.skip.vouch.outsider": ["renewed-halves|renewed halves"],
  "ends.skip.vouch.majority": ["freshet|Freshet|on the votes of consensus", "←nilas|Nilas", "range-keys|range keys"],
  "ends.skip.vouch.helped": ["nilas-helped|helped Nilas", "mixed-lots|mixed lots"],
  "ends.skip.vouch.unaided": ["nilas|Nilas|two rounds|one crash ends the key", "flurry|Flurry"],
  "ends.skip.root.outsider": ROOT("nilas-root", "a standard signer"), "ends.skip.root.majority": ROOT("nilas-moulin-majority", "packed Moulin or Gyre"), "ends.skip.root.helped": ROOT("nilas-root", "helped Moulin"), "ends.skip.root.unaided": ROOT("nilas-moulin-unaided", "Rime, unaided Moulin or Graupel"),
  "ends.split.cap-few.unaided": ["rime-capped|Rime under two counts"], "ends.split.cap-many.unaided": ["rime-capped|Rime under two counts", "kept-lanes|lanes of kept pieces"], "ends.split.joint.unaided": ["rime-capped-term|two counts with a term of signs"],
  "ends.hide.cap-pieces.outsider": ["kao||P1, an enclave|the cap is our reading"], "ends.hide.cap-pieces.unaided": ["glaze-set-counts|a count for each signer set", "glaze-counted|Glaze, joined and counted"],
  "ends.publish.cap-pieces.majority": ["capped-window|capped window"], "ends.publish.cap-pieces.helped": ["capped-window|capped window"], "ends.publish.cap-pieces.unaided": ["window-transfers|capped window on OT"],
  "separate.all": ["plain-list|plain list|folklore", "list-certificate|lists of votes", "commonware-ml-dsa|Commonware"],
  "separate.sample": ["compact-certificates|compact certificates|over 341 signers|no quorum", "sampled-list|sampled list"],
  "separate.beside.never": ["ts23|Tomita-Shikata|own signature", "aerie||Falcon", "labrador-falcon|Aardal et al.|Falcon", "agg-lat-half|lattice half-aggregate"],
  "separate.inside.never": ["moraine-flat|flat Moraine", "zz26|Zhang-Zhang|ML-DSA-44", "geode|Geode|ML-DSA-87", "lattice-certificate|lattice aggregate"],
  "separate.inside.once": ["moraine-two-layer|two-layer Moraine|registered keys", "+agg-two-layer-high|near cat. 3"],
  "separate.inside.more": ["zkvm-route|zkVMs", "dgkv22|rate-1 batch|arguments|asymptotic", "leanvm|leanVM|XMSS variant", "moraine-tree|tree Moraine"],
  "own.skip.any.majority": ["latsec", "pelican", "kettle||HAWK", "prawns||XMSS"],
  "own.skip.any.helped": ["bkp13|BKP13|GPV"],
  "own.skip.any.unaided": ["frost|FROST|classical", "krt24-static|KRT24", "unmasking-traccoon|TRaccoon-IA", "raccoon-t|threshold Raccoon", "hermine", "tanuki", "ringtail"],
  "own.split.any.majority": ["ramp-room|the ramp|on finer cells"], "own.split.any.helped": ["live-room|all-live signer|on finer cells"],
  "own.split.any.unaided": ["finally", "adp24|Alkadri et al.", "dott", "musig-l|MuSig-L"],
  "own.hide.any.majority": ["frazil-room|Frazil, Pingo, Moulin|on finer cells"], "own.hide.any.helped": ["moulin-helped-room|helped Moulin|on finer cells"],
  "own.hide.any.unaided": ["tang23|Tang et al.|online part"],
  "own.sum.any": ["lemur|Lemur+", "chipmunk", "squirrel"],
};
// Names of the designs that carry a cell, short words for ground with no names, the places that print their lower bound, and the bounds in FROST's corner.
const LENDER = { "rime-majority": "Rime on a ramp (short of the goal)", "full-attendance": "the all-live signer (an idea)", "gyre-encrypted": "encrypted Gyre (an idea)", "sealed-attempts": "sealed attempts (an idea)", "krt24-static": "*KRT24*", finally: "*Finally!*", "pingo-wider-check": "Pingo for helpers" };
const WORDS = { "lasts.publish.many.corner": "boxes do\nnot split", "ends.hide+publish.joint.outsider": "by Graupel and the long-term signers of each column" };
const BOUNDED = ["lasts.split.many.majority", "lasts.hide.many.helped", "lasts.hide.many.unaided", "lasts.hide.shares.helped", "lasts.hide.shares.unaided", "lasts.hide.cipher.majority", "lasts.publish.shares.outsider", "lasts.publish.shares.helped", "lasts.publish.shares.unaided", "ends.skip.cap.majority", "ends.skip.vouch.unaided", "separate.inside.once", "own.skip.any.helped"];
const CORNER = { "lasts.split.joint.corner": "beside a term: ", "lasts.publish.shares.corner": "" }, LEAST = A.cells.find((c) => c.id === "lasting.one.cipher.unaided").floor.to;
const ENTRY = Object.fromEntries(A.cells.flatMap((c) => c.entries ?? []).map((e) => [e.scheme, e]));
const Q = Object.fromEntries(A.questions.map((q) => [q.id, q])), OPT = (q, o) => Q[q].options.find((x) => x.id === o), BOUND = Object.fromEntries(A.bounds.map((b) => [b.id, b]));
const PITCH = 16, STEPS = ["the standards", "ML-DSA-65's problems", "larger sets' MLWE", "other sizes", "other problems", "no known reduction"];
const W = 1000, N = 15, S = 14, X = [200, 350, 521, 674, 858, 964], ISLES = [[112, 312], [404, 618], [618, 804], [804, 962]], cap = (s) => s[0].toUpperCase() + s.slice(1);
const count = (v) => (v >= 1e6 ? v / 1e6 + " million" : (+v).toLocaleString("en-US"));
const math = (s) => s.replace(/(?<!\$)\bT = (\d+)|\$T\$ = (\d+(?:, \d+)*)/, (m, a, b) => "$T = " + (a ?? b) + "$");
const price = (v) => (v >= 1e8 ? Math.round(v / 1e6) + " MB" : bytes(v));

const TERMS = "Frazil, Serac, Yedoma and Nunatak on cores work for tens of seconds or more, on seeds expanded by AES (Frazil for large groups apart). Our entries on ML-DSA-87's verifier take a narrower key, at ML-DSA-65's level by estimate. In earned responses and on a ramp an accept bit counts as release.";
const THEIRS = "Published entries give their authors' claims. Their cells and rungs are our reading, and many of their prices are our sums.";
// With main, the sheet ends under the land of one long-term key.
export const drawAtlas = (f, main) => {
  const ice = iceOf(f), tw = (s, size = S, weight = 400) => f.measure(s, { size, weight }).w, say = (x, y, s, o = {}) => f.text(x, y, s, { size: S, anchor: "middle", leading: 1.16, ...o });

  // ---- entries: mark, name, bytes, setting and rung, on as few lines as fit ------------------------
  const sizeOf = (e, [t, n, c]) => (e.t == null ? (e.n == null ? (e.setting === "any size" ? e.setting : "") : "$N$ = " + count(e.n)) : e.n == null ? "$T$ = " + count(e.t) : e.t !== t || e.n !== n ? (e.t === e.n && e.t > 99 ? count(e.t) + " signers" : e.t + " of " + e.n) : e.f !== c && t < 99 ? e.f + " corrupt" : "");
  const pick = (p, row, w) => { const [id, name, ...notes] = row.split("|"), [, sign, scheme, level] = /^([←+]?)([^@]*)@?(.*)$/.exec(id);
    if (sign === "←") { const from = p.cells.find((c) => c.best_carried?.scheme === scheme)?.best_carried; if (!from) throw new Error(scheme + " is not lent to " + p.id); return plan({ e: { ...from, kind: "carried" }, name, set: [] }, w); }
    const e = p.entries.find((x) => x.scheme === scheme && (x.kind !== "ours" || (x.level === "ML-DSA-87") === !!level)); if (!e) throw new Error(id + " stands not in " + p.id);
    const cell = p.cells.find((x) => x.entries?.includes(e)), life = e.kind === "ours" && e.life ? count(+e.life.toPrecision(e.life < 2e3 ? 4 : 2)) + " uses" : "";
    return plan({ e, sub: sign === "+", name: name || e.name, bold: !!e.best, grey: e.idea || (e.bytes != null && !e.on_size), set: (e.idea ? [...notes.map((x, i) => (i < notes.length - 1 ? x + "_" : x)), e.falls_short] : [sizeOf(e, cell.column), life, ...notes]).filter(Boolean).map((x, i, a) => x.replace(/HELPER|BLOCK|ONLINE/, (k) => ({ HELPER: helper, BLOCK: block, ONLINE: () => bytes(e.online) })[k](e)).replace(/_$/, "") + (i < a.length - 1 && !x.endsWith("_") ? "," : "")) }, w); };
  const plan = (d, w) => { const e = d.e, wt = d.bold ? 700 : 400, size = d.sub || e.idea || tw(d.name, N, wt) > w ? S : N, name = e.kind === "published" ? "*" + d.name + "*" : d.name, far = !e.idea && RUNGS.includes(e.far) ? { k: "r", s: e.far } : null;
    const head = e.bytes != null ? { k: "p", s: (e.how === "estimated" ? "≈" : e.least ? "≥" : "") + price(e.bytes), wt } : e.idea || d.set.length ? null : { k: "t", s: "no price" }, set = d.set.flatMap((s) => (tw(s) > w ? s.split(" ") : [s])).map((s) => ({ k: "t", s }));
    const flow = (all, early) => { let x = tw(name, size, wt) + 6, line = 0, wide = x - 6; const parts = all.filter(Boolean).map((q, i, a) => { const w1 = q.k === "r" ? rungWidth(f, q.s) : tw(q.s, S, q.wt); if (x + w1 > w + 0.5 || i === a.length - early) { line++; x = 0; } const at = { ...q, x, line }; x += w1 + (q.k === "t" && !q.s.endsWith(",") && a[i + 1]?.k === "t" ? 4 : 6); wide = Math.max(wide, at.x + w1); return at; });
      return { parts, wide, lines: line + 1, h: 17.5 + PITCH * line, lone: parts.some((q) => q.k === "r" && q.x === 0) }; };
    const L = [flow([head, ...set, far]), flow([head, ...set, far], 2), flow([head, far, ...set]), flow([head, set[0] && { k: "t", s: set[0].s.replace(/,$/, "") }, far, ...set.slice(1)]), flow([head, far, ...set], set.length + 2)].filter((x) => !x.lone).sort((a, b) => a.lines - b.lines)[0] ?? flow([head, ...set, far]);
    return { ...d, name, size, wt, ...L }; };
  const named = (p, w) => { if (standing(p.look) !== p.id in SHOW) throw new Error("names and verdict differ at " + p.id); return (SHOW[p.id] ?? []).map((row) => pick(p, row, w)); };
  const room = (p, R) => R[p.id][2] - R[p.id][0] - (p.id.startsWith("separate") ? 48 : p.id === "lasts.split.many.helped" ? 46 : p.id === "lasts.hide.many.unaided" ? 44 : p.id === "lasts.hide.few.unaided" ? 52 : 37), base = { X, isles: ISLES, top: 299, gaps: [116, 118, 104], band: 4 }, R0 = sheet({ ...base, H: () => 10 }).R;
  const P = Object.fromEntries(PLACES.map((p) => [p.id, named(p, room(p, R0))])), tall = (p) => (p.id === "own.sum.any" ? P[p.id].filter((d, i) => i % 3 === 0) : P[p.id]).reduce((a, d, i) => a + d.h + (i && !d.sub ? 3 : 0), 0);
  // Where few and many signers meet the same names and prices, these are printed once.
  const twin = {}, print = (p) => P[p.id].map((d) => d.name + d.e.bytes).join(); for (const p of PLACES) { const q = PLACE[p.id.replace(".few.", ".many.")]; if (q !== p && q && P[p.id].length && print(p) === print(q)) { twin[p.id] = q; twin[q.id] = p; } }
  // What a place with no names says.
  const rival = (id) => LENDER[id] ?? ENTRY[id].name, words = (g, short) => { const p = g[0], c = p.cell, b = BOUND[(c.bounds ?? []).map((x) => x.id ?? x)[0]], why = math(WORDS[p.id] ?? (c.say ?? "").split(short ? "; " : "\n")[0]);
    if (p.look === "attack" || p.look === "proofs") return /: /.test(why) ? "**" + cap(why).replace(":", ":**") : p.id.startsWith("lasts.skip") ? "**" + cap(b.short) + ":** " + why + "\n(TALUS; Agrawal, Stehlé and Yadav; Niot)" : why;
    if (p.look === "carried") { const by = new Set(g.map((q) => rival(q.cell.carried_by[0]))); return WORDS[p.id] ? "**carried** " + why : by.size > 1 ? "**carried:** " + why : "**carried** by " + [...by]; }
    if (p.look === "dominated") return (c.by_estimate ? "≈ " : "") + why;
    return p.look === "void" ? "for many\nonly" : why; };
  const lines = (s, w) => f.measure(s, { size: S, width: w, leading: 1.16 }).h, least = { "lasts.skip.any": 58, "lasts.split.many": 258, "lasts.publish.many": 44, "lasts.publish.few": 52, "own.publish.any": 36 }, GR = groups(sheet({ ...base, H: () => 10 }));
  const bare = (p) => !P[p.id].length && /^(separate|ends)/.test(p.id) && p.cell.floor?.say;
  // The words of a group stand in its first row, and lose their second clause where a row of the long-term key has no room.
  const label = (g) => { const run = g.filter((q) => R0[q.id][1] === R0[g[0].id][1]), w = run.reduce((a, q) => a + R0[q.id][2] - R0[q.id][0], 0) - 24, n = new Set(g.map((q) => R0[q.id][1])).size, rows = run.length * n === g.length ? n : 1, most = bare(g[0]) ? 20 : /^lasts/.test(g[0].id) ? 51 * rows + 3 : 1e3;
    return { w, rows, s: [words(g), words(g, true)].find((s) => lines(s, w) <= most) ?? words(g, true) }; };
  const bound = (p) => BOUNDED.includes(p.id) && math(p.cells.find((c) => c.floor && standing(lookOf(c))).floor.say), high = (p) => (bound(p) ? lines(bound(p), room(p, R0) + 6) + 16 : 0);
  const need = (p) => { const sep = p.id.startsWith("separate"); if (P[p.id].length) return (tall(p) + high(p) + (sep ? 30 : 18)) / (twin[p.id] ? 2 : 1); if (p.id.endsWith("corner") || (/^lasts/.test(p.id) && /attack|proofs/.test(p.look))) return 0;
    const g = GR.find((x) => x.includes(p)), L = label(g); return L.rows === 1 && R0[p.id][1] !== R0[g[0].id][1] ? 0 : (lines(L.s, L.w) + (bare(p) ? 26 : 0) + (sep ? 38 : 13)) / L.rows; };
  const G = sheet({ ...base, isle: (p) => need(p) + 2, H: (r) => Math.max(least[r.id] ?? (r.label ? Math.max(30, lines(r.label, 76) + 4) : 30), ...r.places.map(need)) }), { R, Y, span } = G, cut = span.lasts[1] + 26, frame = [7, 7, W - 7, main ? cut + 30 : G.bottom + 24];
  const put0 = f.put.bind(f); if (main) f.put = (s, layer, b) => { const y = b ? b.t : +(/ d="M\s*[-\d.]+[ ,]([-\d.]+)/.exec(s)?.[1] ?? 0); if (y <= cut - 10) put0(s, layer, b); };
  chart(f, G, frame);
  const box = (list) => [Math.min(...list.map((p) => R[p.id][0])), Math.min(...list.map((p) => R[p.id][1])), Math.max(...list.map((p) => R[p.id][2])), Math.max(...list.map((p) => R[p.id][3]))];
  const floor = (x0, x1, y) => { f.line([x0, y], [x1, y], { stroke: "ink", sw: 1.7, layer: "mid" }); f.path(ticks([[x0, y], [x1, y]], 6.5, 5.5, -1), { stroke: "ink", sw: 1.3, cap: "butt", layer: "mid" }); };
  const draw = (d, x, y, tone, sealed, under) => { const c = d.grey ? "ink2" : "ink"; if (d.sub) f.path("M" + (x - 11) + " " + (y - 9) + "v5q0 4 4 4h3", { stroke: tone, sw: 1.5, layer: "top" }); else if (d.e.kind === "carried") f.arrow([x - 4, y], [x - 18, y], { color: tone, sw: 1.5, gap: 0, layer: "top" }); else if (sealed && d.e.kind === "ours" && !d.e.idea) f.marker(x - 11, y, "graupel", { r: 4.6 }); else mark(f, x - 11, y, d.e.idea ? "idea" : d.e.short ? "short" : d.e.kind, tone, { color: d.grey && d.e.kind === "published" ? "ink2" : undefined, under });
    f.text(x, y, d.name, { size: d.size, weight: d.wt, color: c });
    for (const q of d.parts) if (q.k === "r") rung(f, x + q.x, y + PITCH * q.line, q.s, { color: d.grey ? "ink2" : undefined, h: 15.5 }); else f.text(x + q.x, y + 0.4 + PITCH * q.line, q.s, { size: S, weight: q.wt, color: q.k === "p" ? c : "ink2" }); };
  for (const p of PLACES) { if (twin[p.id] && /many/.test(p.id)) continue;
    const list = P[p.id], r = twin[p.id] ? box([p, twin[p.id]]) : R[p.id], sep = p.id.startsWith("separate"); if (!list.length) continue;
    const w = room(p, R), fl = bound(p), wide = Math.max(...list.map((d) => d.wide)), x = r[0] + (sep ? 34 : p.id.startsWith("ends") ? 24 : 27) + (sep ? Math.max(0, w - wide) * 0.4 : 0); let y = (r[1] + r[3]) / 2 + 9 - (tall(p) + high(p)) / 2;
    if (p.id === "own.sum.any") { list.forEach((d, i) => draw(d, x + (i % 3) * 248, y + Math.floor(i / 3) * 20.5, p.tone)); continue; }
    list.forEach((d, i) => { if (i && !d.sub) y += 3; draw(d, x, y, p.tone, p.at.nonce === "cipher"); y += d.h; });
    if (fl) { const t = f.text(r[0] + 16, y - 3, fl, { size: S, v: "top", width: w + 6, leading: 1.16 }); floor(t.l - 3, Math.max(t.r + 8, t.l + 60), t.b + 3); } }

  // In a thin strip the hatch must show through behind the words.
  const veil = (t) => f.rect(t.l - 3, t.t - 1, t.w + 6, t.h + 2, { fill: ice, opacity: 0.62, r: 4 });
  // ---- ground with no names ----------------------------------------------------------------------
  const shift = { "lasts.split.joint.unaided": -10, "lasts.skip.any.outsider": -110, [PARTLY]: 35 };
  for (const g of groups(G)) { const p = g[0]; if (standing(p.look) || (p.look === "open" && p.id.endsWith("corner")) || p.id === "lasts.publish.few.corner") continue;
    const top = g.filter((q) => R[q.id][1] === R[p.id][1]), all = box(g), full = g.reduce((a, q) => a + (R[q.id][2] - R[q.id][0]), 0) >= (all[2] - all[0]) * new Set(g.map((q) => R[q.id][1])).size - 1, [l, t, r, b] = full ? all : box(top);
    const cx = (l + r) / 2 + (shift[p.id] ?? 0), thin = p.look === "proofs" && b - t < 60, halo = /attack|proofs|dominated/.test(p.look) && !thin ? ice : undefined, w = p.id === PARTLY ? 104 : p.id === "lasts.publish.many.corner" ? 96 : r - l - (p.look === "void" ? 8 : 24), cy = (t + b) / 2 - (bare(p) ? 12 : 0) - (p.id === PARTLY ? 50 : 0);
    let even = w; while (even > 60 && lines(label(g).s, even - 6) === lines(label(g).s, w)) even -= 6;
    const text = say(cx, cy, label(g).s, { width: /attack|proofs/.test(p.look) && /^lasts/.test(p.id) ? w : even, halo, size: p.look === "attack" && /skip/.test(p.id) ? N : S, color: /void|carried/.test(p.look) ? "ink2" : "ink" });
    if (p.look === "carried" && g.length > 1) for (const [fill, opacity] of [[ice, 1], [f.tone(p.tone ?? "stock").fill, 0.14]]) f.rect(text.l - 4, text.t, text.r - text.l + 8, text.b - text.t, { fill, opacity, r: 0 }); // the rules between columns stop at the words
    if (thin) veil(text);
    const east = PLACES.find((q) => R[q.id][0] === r && R[q.id][1] <= cy && R[q.id][3] >= cy);
    if (p.look === "carried" && r - text.r > 30 && east?.entries.some((e) => p.cell.carried_by.includes(e.scheme))) { f.arrow([r - 2, cy], [text.r + 6, cy], { color: p.tone, sw: 1.4, gap: 0, layer: "mid" }); }
  }
  for (const r of [...ROWS.ends, ...ROWS.separate]) r.places.forEach((p, j, a) => { if (!bare(p) || (j && bare(a[j - 1]) === bare(p))) return; let k = j; while (a[k + 1] && bare(a[k + 1]) === bare(p)) k++;
    const [l, , , b] = R[p.id], z = R[a[k].id][2], y = b - (r.land === "ends" ? 13 : 17), t = say((l + z) / 2, y - 10, math(bare(p).replace(" a signer", " per signer")), { halo: ice }); f.rect(k > j ? l + 26 : t.l - 14, y - 2, k > j ? z - l - 42 : t.w + 28, 8, { fill: ice, r: 2, layer: "back" }); floor(k > j ? l + 28 : t.l - 12, k > j ? z - 18 : t.r + 12, y); });
  { const r = R["lasts.skip.any.unaided"], y = (r[1] + r[3]) / 2, t = say(r[0] - 6, y, "**FROST's own shape**", { size: N, halo: ice, anchor: "start" }); f.rect(t.l - 24, t.t - 2, 24, t.h + 4, { fill: ice, r: 4 }); mark(f, t.l - 11, y, "classical"); }
  { const [l, , r, b] = R[PARTLY], on = (id) => EARNED.find((e) => e.scheme === id), w = r - l - 66;
    const one = plan({ e: on("rime-earned"), name: "Rime", grey: true, set: ["earned,", "17 of 17,", "$2^{44}$ attempts"] }, w), two = plan({ e: on("rime-earned-87"), sub: true, name: "on ML-DSA-87", set: [] }, w), h = one.h + two.h + 12, t = b - 30 - h;
    paint(f, "M" + (l + 17) + " " + t + "H" + (r - 39) + "q8 0 8 8v" + (h - 16) + "q0 8 -8 8H" + (l + 17) + "q-8 0 -8 -8v" + (16 - h) + "q0 -8 8 -8Z", "short", VERB.split, { layer: "mid", k: 0.8 });
    draw(one, l + 30, t + 15, VERB.split); draw(two, l + 30, t + 15 + one.h, VERB.split); }
  // FROST's corner, with the lower bounds on its price.
  const cx = (X[4] + X[5]) / 2, frost = A.yardsticks.find((y) => y.scheme === "frost");
  for (const g of groups(G)) if (g[0].id.endsWith("corner") && g[0].look === "open") { const [, t, , b] = box(g), o = { width: 90, leading: 1.1, v: "top" }, items = [], high = (s) => f.measure(s, { size: S, ...o }).h;
    for (const p of g.sort((a, z) => R[a.id][1] - R[z.id][1])) { const s = p.id in CORNER && CORNER[p.id] + p.cell.brief;
      if (s) items.push([high(s) + 8, (y) => floor(cx - 40, cx + 40, say(cx, y, s, o).b + 2)]);
      if (p.id === "lasts.hide.shares.corner") items.push([160, (y) => { star(f, cx, y + 17, 19); const g = say(cx, y + 40, "**Empty:**\n**a few kB**\n**and ms**", { ...o, size: 16, width: 96 }), x = say(cx, g.b + 7, "key-free\nproofs: " + bytes(LEAST) + "\nor more;\nFROST: " + bytes(frost.bytes), { ...o, width: 100 }); floor(cx - 40, cx + 40, x.b + 2); }]); }
    const gap = (b - t - 12 - items.reduce((a, i) => a + i[0], 0)) / (items.length + 1); let y = t + 6 + gap; for (const [h, put] of items) { put(y); y += h + gap; } }

  // ---- ways out ----------------------------------------------------------------------------------
  const pass = (x, y, [dx, dy], len = 15) => { const a = (k, l) => [x + dx * k - dy * l, y + dy * k + dx * l], q = (v) => v.map((u) => u.toFixed(1)).join(" ");
    f.poly([a(-14, -12), a(-1.5, -7), a(10, -12), a(10, 12), a(-1.5, 7), a(-14, 12)], { fill: ice, stroke: ice, sw: 2, layer: "mid" });
    for (const k of [-1, 1]) f.path("M" + q(a(-12, 10 * k)) + "Q" + q(a(-1.5, 3.5 * k)) + " " + q(a(9, 10 * k)), { stroke: "ink", sw: 2, layer: "mid" });
    f.arrow(a(-12, 0), a(len, 0), { color: "ink", sw: 1.4, gap: 0, layer: "mid" }); };
  const lane = X[5] + 17;
  for (const w of A.ways) { const from = placeOf(w.from), s = "*" + w.say + "*", o = { size: S, halo: ice, leading: 1.1 }; if (!/attack|proofs/.test(from.look) && !bare(from)) continue; const [l, t, r, b] = R[from.id];
    if (w.to === "ending") { const y = (t + b) / 2, to = R[ROWS.ends.map((x) => x.places[3]).find((p) => p.look === "held").id], end = main ? cut + 12 : (to[1] + to[3]) / 2; f.text(X[5] - 24, y, s, { ...o, anchor: "end" });
      f.path("M" + (X[5] + 8) + " " + y + "Q" + lane + " " + y + " " + lane + " " + (y + 12) + "V" + (end - 10) + "Q" + lane + " " + end + " " + (lane - 6) + " " + end, { stroke: "budget", sw: 2.6, dash: "0.1 6", layer: "mid" });
      pass(X[5] - 5, y, [1, 0], 11); f.arrow([lane - 8, end], [X[5] - 5, end], { color: "budget", sw: 1.8, gap: 0, layer: "mid" }); continue; }
    const to = R[placeOf(w.to).id];
    if (bare(from) && to[2] < l) { const y = b - 16; pass(l + 7, y, [-1, 0], 9); f.arrow([l - 2, y], [to[2] - 3, to[1] + 26], { via: [[to[2] + 22, y], [to[2] + 22, to[1] + 26]], r: 8, color: "ink", sw: 1.4, gap: 0, layer: "mid" }); f.text(to[2] + 31, y + 14, s, { size: S, v: "top", width: 56, leading: 1.1 }); }
    else if (bare(from)) { pass(r - 44, b - 11, [0, 1], 22); f.text(r - 62, b - 29, s, { ...o, anchor: "end" }); }
    else if (to[2] <= l + 1) { const v = (t + b) / 2 - 52; pass(l + 4, v, [-1, 0], 11); f.text(l + 22, v, s, { ...o, width: 52 }); }
    else if (to[3] <= t + 1) { const u = r - 84; pass(u, t + 4, [0, -1], 10); f.text(u + 16, t + 18, s, o); }
    else if (to[1] > b + G.band + 1) { pass(r - 17, b - 4, [0, 1], to[1] - b + 16); f.text(r - 35, b - 17, s, { ...o, anchor: "end" }); }
    else { pass(r - 9, b - 4, [0, 1], 10); veil(f.text(r + 10, (t + b) / 2, s, { ...o, halo: undefined, width: 90 })); } }

  // ---- title and key -----------------------------------------------------------------------------
  f.text(24, 30, "Threshold ML-DSA", { size: 28, weight: 700 });
  f.text(300, 30, "**A chart of the design space.** Your needs (Q1 to Q4) pick a land, a column and a size. Read down for what a design can do: skip the rejection test, split it, hide it or open it.", { size: N, width: 660, leading: 1.18 });
  { const l = 24, t = 51, w = W - 48; f.rect(l, t, w, 116, { fill: ice, stroke: "ink2", sw: 1, r: 0, layer: "back" }); let x = l + 10, y = t + 14;
    const put = (s, o = {}) => (x = f.text(x, y, s, { size: S, ...o }).r + (o.gap ?? 13)), sw = (look, s) => { if (/held|idea|short|carried/.test(look)) Object.values(VERB).slice(1).forEach((tone, j) => paint(f, "M" + (x + 3 + 9.6 * j) + " " + (y - 8) + "h4.4q1.5 0 1.5 1.5v13q0 1.5 -1.5 1.5h-4.4q-1.5 0 -1.5 -1.5v-13q0 -1.5 1.5 -1.5Z", look, tone, { layer: "mid", k: look === "short" ? 0.4 : 0.7 }));
      else ground(f, [[x - 3, y - 12.5, x + 33, y + 12.5]], look, "shared", { layer: "mid", amp: 1.2, soft: 3, inset: 3.5, tick: 3.5 }); x += 35; put(s); };
    sw("held", "**held**"); sw("published", "**as published**"); sw("short", "**short of the goal**"); sw("idea", "**by an idea**"); sw("carried", "**carried** from another cell"); sw("dominated", "**dominated**");
    x = l + 10; y += 22; sw("attack", "**barred** by an attack"); sw("proofs", "**barred** for key-free proofs"); x -= 3; sw("open", "no design, no bound"); x -= 3; floor(x, x + 26, y - 2); x += 33; put("**lower bound**", { gap: 24 }); pass(x, y, [1, 0]); x += 22; put("**way out**", { gap: 20 }); star(f, x, y, 9); x += 13; put("FROST's corner");
    x = l + 16; y += 23; for (const [kind, s] of [["ours", "ours"], ["sealed", "encrypted"], ["short", "short of the goal"], ["idea", "an idea, with no price"], ["published", "*published*"], ["classical", "classical"]]) { if (kind === "sealed") f.marker(x, y, "graupel", { r: 4.6 }); else mark(f, x, y, kind, "stock", { color: "ink" }); x += 11; put(s, { gap: 16 }); }
    x -= 6; f.arrow([x + 16, y], [x + 1, y], { color: "ink2", sw: 1.5, gap: 0 }); x += 22; put("from a cell that relies on less", { gap: 11 }); f.path("M" + x + " " + (y - 9) + "v5q0 4 4 4h3", { stroke: "ink2", sw: 1.5 }); x += 12; put("a variant");
    x = l + 10; y += 21; put("**Entry:** name, bytes, setting, rung.", { gap: 12 }); put("Bold:", { weight: 700, gap: 4 }); put("leads its cell.", { gap: 12 }); put("Grey: another size or level.", { color: "ink2", gap: 12 }); put("≈ estimated, not run at this size.", { gap: 12 }); put("≥ a part of the bytes.");
    x = l + 10; y += 21; put("**Rung:**", { gap: 7 }); STEPS.forEach((s, i) => { x = rung(f, x, y, RUNGS[i]).r + 4; put(s, { gap: 8 }); }); }

  // ---- the lands and the questions at their axes -------------------------------------------------
  const ask = (x, y, q, a, o = {}) => { const b = question(f, x, y, Q[q].n); return f.text(b.r + 6, y, (o.text ?? Q[q].text) + (a ? " **" + a + "**" : ""), { size: S, ...o }); };
  const two = (x, v, q, width, text) => f.text(question(f, x, v, Q[q].n).r + 6, v + 5, text ?? Q[q].text, { size: S, width, v: "base", leading: 1.16 }), note = (y, s) => f.text(24, y, s, { size: S, color: "ink2" });
  const land = (y, name, ...qs) => { let x = f.text(24, y, name, { size: 18, weight: 700 }).r + 14; for (const [q, a, o] of qs) x = ask(x, y, q, a, o).r + 14; };
  const heads = (y, count) => RELY.forEach((c, j) => { const x = (X[j] + X[j === 3 && !count ? 5 : j + 1]) / 2; say(x, y, c, { size: count ? 18 : 16, weight: 700 }); if (count) say(x, y + 10, OPT("rely", c).count.replace(/, (?=\d+ corrupt)/, ",\n"), { v: "top", color: "ink2", leading: 1.12 }); });
  const rules = (name, from) => { const [a, b] = span[name]; for (let j = 1; j <= (name === "lasts" ? 4 : 3); j++) f.line([X[j], from], [X[j], name === "own" ? Y["own.sum"][0] - 2 : b + 4], { stroke: "ink3", sw: j === 4 ? 1.2 : 0.8, opacity: 0.6, layer: "back" });
    for (const verb of new Set(ROWS[name].map((r) => r.verb))) { const rows = ROWS[name].filter((r) => r.verb === verb), t = Y[rows[0].id][0], u = Y[rows[rows.length - 1].id][1], c = f.tone(VERB[verb] ?? "stock"), x = 97;
      if (verb !== "skip") f.line([22, t - G.band / 2], [X[5] + 2, t - G.band / 2], { stroke: "ink2", sw: 1.1, opacity: 0.7, layer: "back" });
      f.path("M" + (x + 4) + " " + (t + 4) + "H" + x + "V" + (u - 4) + "h4", { stroke: c.line, sw: 3, layer: "mid" });
      const gloss = name === "lasts" && { skip: "no test", split: "each tests its own part", hide: "no signer sees the values", publish: "anyone sees the values" }[verb], gh = gloss ? lines(gloss, 70) + 8 : 0, y = (t + u - gh) / 2;
      if (VERB[verb]) f.text(24, y, cap(VERB_NAME[verb]), { size: 18, weight: 700, tone: VERB[verb] }); else f.text(24, y, { "hide+publish": "Hide or open", "split+hide+publish": "Any test", sum: "Separate keys" }[verb], { size: N, weight: 700, tone: "stock", width: 70, leading: 1.1 }); if (gloss) f.text(24, y + 13, gloss, { size: S, v: "top", width: 70, leading: 1.16, color: "ink2" });
      rows.forEach((r, i) => { const [p, q] = Y[r.id], d = 0; if (i) f.line([d > 0 ? X[0] - 10 : x + 10, p], [X[name === "lasts" ? 4 : 5], p], { stroke: "ink3", sw: 0.8, opacity: 0.45, layer: "back" }); if (r.label) f.text(X[0] - 18, (p + q) / 2 + d, r.label, { size: S, anchor: "end", width: 76, leading: 1.14 }); }); } };
  { const y = span.lasts[0] - 92;
    land(y - 24, "ONE LONG-TERM KEY", ["verifier", "One standard signature."], ["life", "It lasts."]);
    ask(24, y, "size"); two(24, y + 23, "test", 130); two(24, y + 62, "nonce", 130);
    const t = ask(X[0] + 120, y, "rely"); f.path("M" + (X[0] + 10) + " " + (y + 8) + "v-8H" + (t.l - 42) + "M" + (t.r + 8) + " " + y + "H" + (X[4] - 8) + "v8", { stroke: "ink2", sw: 1.1 });
    heads(y + 30, true); say(cx + 2, y + 15, "FROST's corner", { size: 19, weight: 700, width: 90, leading: 1.05 }); say(cx + 2, y + 38, "unaided, in kB and ms", { v: "top", color: "ink2", width: 90, leading: 1.12 });
    rules("lasts", y + 10); }
  { const y = span.ends[0] - 26; land(y - 54, "KEYS THAT END", ["verifier", "One standard signature, under a key that the verifier must learn."]); heads(y, false); rules("ends", y - 10); two(24, y - 26, "next", 140, "**It ends.** " + Q.next.text); }
  { const [a, b] = span.separate; land(a - 82, "SEPARATE KEYS", ["verifier", "A standard signature from each signer, or a proof of them."]);
    note(a - 59, "One honest signer is enough where all are named. Bytes are those that the verifier reads, for " + PLACE["separate.inside.never"].cell.column[0] + " signers. Bold proofs are at the 128-bit level.");
    const t = ask(ISLES[1][0] + 170, a - 36, "merge"); MERGE.forEach((m, j) => say((ISLES[j + 1][0] + ISLES[j + 1][1]) / 2, a - 13, OPT("merge", m).name, { size: 16, weight: 700 })); ask(24, a - 30, "travel");
    for (const p of ISLETS) f.text(ISLES[0][0] - 8, (R[p.id][1] + R[p.id][3]) / 2, OPT("travel", p.at.travel).name, { size: S, anchor: "end", width: 84, leading: 1.14 });
    for (const r of ROWS.separate) f.text(ISLES[1][0] - 8, (Y[r.id][0] + Y[r.id][1]) / 2 + (r.id.endsWith("beside") ? -14 : 24), "a proof,\n" + OPT("travel", r.places[0].at.travel).short.replace(" ", "\n"), { size: S, anchor: "end", leading: 1.14 }); }
  { const y = span.own[0] - 26; land(y - 48, "A VERIFIER OF ITS OWN", ["verifier", "A rule of its own."]); note(y - 25, "The neighbour, with room for wider noise. Nearly all entries are as published, most at the 128-bit level. A sum is priced as the verifier reads it."); heads(y, false); rules("own", y - 10); }

  // ---- frame and notes ---------------------------------------------------------------------------
  const [l, t, r, b] = frame; f.rect(l, t, r - l, b - t, { stroke: "ink", sw: 1.6, r: 0, layer: "mid" });
  if (main) { f.put = put0; f.labels = f.labels.filter((x) => x.b.t <= cut - 10); f.extent = f.extent.filter((x) => x.t <= cut - 10);
    f.arrow([lane - 8, cut + 12], [X[5] - 5, cut + 12], { color: "budget", sw: 1.8, gap: 0, layer: "mid" });
    f.text(X[5] - 12, cut + 12, "**Three more lands lie south:** keys that end, separate keys, and a verifier of its own.", { size: N, anchor: "end" });
    return void f.text(12, b + 10, "A name reads with its column (majority Moulin). Under Hide a place joins two cells: the standard's tests, which published schemes and Yedoma keep, and one number. Bytes are the busiest signer's, with preprocessing and nobody cheating. The farther rung of core and machinery counts.\n" + TERMS + "\n" + THEIRS, { size: S, color: "ink2", v: "top", width: W - 24, leading: 1.3 }); }
  f.text(12, b + 12, "**Not asked:** rounds, what follows a lie, state, key generation and resharing, passive or active, static or adaptive.\nPieces of a nonce are short and known to their makers, and nobody knows what shares hold. Bytes are the busiest signer's, with preprocessing and nobody cheating. Dominated is no verdict on rounds, the life of a key or the level in bits, and ≈ marks a verdict by estimate. A name reads with its column, so Moulin under majority is majority Moulin. A rung is the farther of two: the signature's own, and that of the MPC, encryption or proofs around it. Under Hide a place joins two cells: the standard's tests, which published schemes and Yedoma keep, and one number.\n" + TERMS + " Our prices count messages to one coordinator, and most MPC papers count point to point. A design that mixes answers is filed by the most secret thing that it does with a test, and under outsider if it relies on one.\n" + THEIRS, { size: S, color: "ink2", v: "top", width: W - 24, leading: 1.3 });
};
export default figure({ w: W, pad: 8, alt: "A chart of the whole design space of threshold ML-DSA. Columns are the trust assumption: an outsider, a majority, other key holders or none. The largest region holds one long-term key, with the rejection test skipped, split, hidden or opened. Further regions hold short-lived keys, signatures under separate keys and schemes with a verifier of their own. Tinted areas list designs with their bytes and rungs, pale areas list ideas, and hatched areas are barred by an attack or for key-free proofs. The area of many unaided signers with kilobytes and milliseconds, in the last column, is blank." }, (f) => drawAtlas(f));
