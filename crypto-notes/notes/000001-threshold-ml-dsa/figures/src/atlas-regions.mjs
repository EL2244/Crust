// The six regions of the atlas. Each row is a cell of data/atlas.json, and each entry stands at its bytes.
import { VERB, VERB_NAME, SEPARATE, RUNGS, question, rung, rungWidth, mark, patterns, paint, lookOf, standing, ice, broken } from "./atlas-marks.mjs";
import { ATLAS, Q, opt, answers, verbOf, LOOKS, rr, ground } from "./atlas-key.mjs";
import { bytes as short } from "./designs.mjs";
for (const c of ATLAS.cells) for (const o of [c, c.floor]) if (o?.say && !o.say.includes("$")) o.say = o.say.replace(/\b([TN]) = (\d+)/g, (_, a, b) => "$" + a + " = " + b + "$");
const bytes = (v) => (v >= 1e9 ? +(v / 1e9).toPrecision(2) + " GB" : v >= 1e8 ? Math.round(v / 1e6) + " MB" : v >= 1e3 && v < 9950 ? (v / 1e3).toFixed(1) + " kB" : short(v)), num = (v) => v.toLocaleString("en-US"), cap = (s) => s[0].toUpperCase() + s.slice(1);
const X = { trunk: 34, g: 46, x1: 926 }, LH = 19.5, PAD = 3.5, S = 14.5, TICKS = [[1e3, "1 kB"], [1e4, "10 kB"], [1e5, "100 kB"], [1e6, "1 MB"], [1e7, "10 MB"], [1e8, "100 MB"]];

// A print name: packed Moulin, Rime on a ramp, or Rime, bits first.
const named = (e, most = 27) => (e.full && e.kind !== "published" && e.full.length <= most ? e.full.replace(/^(the|a|an) /i, "") : e.brief ? e.brief : !e.qual ? e.name : / and$/.test(e.name) ? e.name + " " + e.qual : /^(packed|majority|helped|unaided|tracked|robust|seeded|flat|two-layer|tree|lopsided|key-less|smooth|checked|silent|generic|certified)$/.test(e.qual) ? e.qual + " " + e.name : /^(on |under |in |with |for |beside |of |et al|proof$|cert|helper$|list$)/.test(e.qual) ? e.name + " " + e.qual : e.name + ", " + e.qual);
const NAME = new Map(); for (const c of ATLAS.cells) for (const e of c.entries ?? []) if (!NAME.has(e.scheme)) NAME.set(e.scheme, e);
// Designs and ideas that fall short of the goal wherever they stand.
const every = (s, test) => ATLAS.cells.every((c) => (c.entries ?? []).every((e) => e.scheme !== s || test(e))), SHORT = new Set([...NAME.keys()].filter((s) => every(s, (e) => e.short))), BRIEF = new Set(ATLAS.cells.flatMap((c) => (c.entries ?? []).filter((e) => e.falls_short).map((e) => e.scheme)));
// The cells of the same row whose designs rely on less, and so serve this cell too.
const below = (c) => ATLAS.cells.filter((k) => (opt("rely", c.at.rely)?.served_by ?? []).includes(k.at.rely) && Object.keys({ ...c.at, ...k.at }).every((q) => q === "rely" || c.at[q] === k.at[q]));
const priced = (s, c) => { const e = c && below(c).flatMap((k) => k.entries ?? []).find((v) => v.scheme === s && v.bytes && v.on_size && !v.apart); return e ? " (" + bytes(e.bytes) + ")" : ""; };
const list = (ids) => [...new Map(ids.filter(([s]) => NAME.has(s)).map(([s, c]) => [NAME.get(s).name, (NAME.get(s).kind === "published" ? "*" + named(NAME.get(s)) + "*" : named(NAME.get(s))) + (NAME.get(s).idea ? ", an idea" : SHORT.has(s) ? " (short of the goal)" : priced(s, c) || (/^N = /.test(NAME.get(s).setting ?? "") ? " (up to " + NAME.get(s).n + " parties)" : ""))]).reverse()).values()].reverse().slice(0, 2).join(" and ");
const rank = (r, q) => (r.at[q] ? Q[q].options.findIndex((o) => o.id === r.at[q][0]) : -1);
const word = (r, q) => r.at[q] && r.at[q].map((o) => opt(q, o).short).join(", ");
// The earliest published scheme of a cell is always named.
for (const c of ATLAS.cells) { c.entries ??= []; for (const e of c.entries) if (e.kind === "published" && e.qual === "generic") e.qual = null;
  const year = (e) => +(/\d{4}$/.exec(e.cite ?? "")?.[0] ?? 9999), first = c.entries.filter((e) => e.kind === "published").sort((a, b) => year(a) - year(b) || !a.bytes - !b.bytes)[0]; if (first && year(first) < 9999) first.year = year(first); }
// Our entries on the wider verifier say so in two words, which the foot explains.
for (const e of ATLAS.cells.flatMap((c) => c.entries)) if (e.kind === "ours" && e.tag) e.tag = e.tag.replace(/ML-DSA-87's verifier(, at ML-DSA-65's level)?/, "on 87");
const near = (c, e) => e.kind === "published" && ((e.bytes && e.lead <= 2) || e.year);
// A cell prints its main designs and the nearer published work with their prices, and names its ideas.
const shown = (c) => c.entries.filter((e) => !e.idea && e.kind !== "classical" && (e.kind === "ours" ? !!e.bytes : e.show || near(c, e)));
const ideas = (c) => { const es = c.entries.filter((e) => e.idea), place = (e) => (e.scheme === c.first ? 0 : e.scheme === c.second ? 1 : 2); return (es.some((e) => e.show) ? es.filter((e) => e.show) : es).sort((a, b) => place(a) - place(b)); };

// A row is one cell, or neighbours that differ in one answer and share their verdict and reason.
function rows(cells) {
  let rs = cells.map((c) => ({ c, cells: [c], look: lookOf(c), at: Object.fromEntries(Object.keys(c.at).map((q) => [q, answers(c, q)])) }));
  const join = (q, whole, may) => { const by = new Map(); for (const r of rs) { const k = JSON.stringify([r.look, r.c.say, r.c.by_estimate, { ...r.at, [q]: 0 }, r.any]); by.set(k, [...(by.get(k) ?? []), r]); }
    rs = [...by.values()].flatMap((set) => { const g = set.filter((r) => r.at[q]?.every((o) => whole.includes(o))), os = g.flatMap((r) => r.at[q]); if (g.length < 2 || os.length !== whole.length || !g.every(may)) return set;
      const last = g[g.length - 1]; return [...set.filter((r) => !g.includes(r)), { ...last, cells: g.flatMap((r) => r.cells), at: { ...last.at, [q]: os.length < Q[q].options.length ? os : undefined }, any: last.any || q === "rely" }]; }); };
  const empty = (r) => !standing(r.look), bare = (r) => empty(r) && !r.cells.some((c) => shown(c).length || ideas(c).length || (c.corner && c.verdict !== "barred")), ids = (q) => Q[q].options.map((o) => o.id);
  const holds = (c) => String([...shown(c), ...ideas(c)].map((e) => e.scheme + e.bytes)), same = (r, _, g) => standing(r.look) && !r.c.corner && holds(r.c) === holds(g[0].c);
  join("rely", ids("rely"), empty); join("size", ids("size"), (r, i, g) => bare(r) || same(r, i, g)); join("test", ids("test").filter((t) => opt("test", t).parent), bare); join("merge", ids("merge"), bare); join("merge", ids("merge").slice(1), bare);
  // Where reliance is the last answer, neighbours that rely on more may share one row.
  if (cells.every((c) => c.at.life !== "lasts")) for (const [a, b] of [[0, 3], [1, 4], [0, 2], [2, 4], [1, 3]]) join("rely", ids("rely").slice(a, b), (r, i, g) => bare(r) || (r.look === "idea" && same(r, i, g)));
  return rs;
}
const group = (rs, key) => { const m = new Map(); for (const r of rs) { const k = key(r); m.set(k, [...(m.get(k) ?? []), r]); } return [...m]; };
const sorted = (rs, qs) => rs.slice().sort((a, b) => qs.map((q) => (typeof q === "function" ? q(a) - q(b) : rank(a, q) - rank(b, q))).find(Boolean) ?? 0);
const rely = (r) => (r.at.rely?.length > 2 ? "the others" : word(r, "rely") ?? "any"), nonce = (r) => [word(r, "nonce") ?? "any nonce", word(r, "size")].filter(Boolean).join(", ");
const fork = (r) => { const h = r.at.test.filter((t) => opt("test", t).parent); return h.length === 1 ? opt("test", h[0]).short.replace(/^hide, /, "") : "either"; };
// The tree of a region: its parts, and for each row the answers from the trunk to the leaf.
// Hide is drawn on three sheets, in the order of the tables.
const SHEETS = { standard: ["by the standard's tests", (c) => answers(c, "test").includes("std"), ["lasts"]], pieces: ["by one number, on nonces in pieces", (c) => answers(c, "test").includes("one") && answers(c, "nonce").includes("pieces"), ["lasts"]],
  shares: ["by one number, on shares or ciphertexts; keys that end", (c) => c.at.life === "ends" || (answers(c, "test").includes("one") && !answers(c, "nonce").includes("pieces")), ["lasts", "ends"]] };
function plan(id, sheet) {
  const of = (v) => rows(ATLAS.cells.filter((c) => c.at.verifier === v));
  if (id === "separate") return { qs: [["travel"], ["merge"]], parts: [{ rows: sorted(of(id), ["travel", "merge"]).map((r) => ({ ...r, path: [{ beside: "a proof, hash outside", inside: "a proof, hash inside" }[r.at.travel[0]] ?? opt("travel", r.at.travel[0]).name, (r.at.merge?.length > 1 ? "once or more" : word(r, "merge")) ?? (Q.merge.only.travel.includes(r.at.travel[0]) ? "any" : "not asked")] })) }] };
  if (id === "own") return { qs: [["test"], ["rely"]], parts: [{ rows: sorted(of(id), [(r) => !r.at.test, "test", "rely"]).map((r) => (r.at.test ? { ...r, tone: VERB[verbOf(r.at.test[0])], path: [VERB_NAME[verbOf(r.at.test[0])], rely(r)] } : { ...r, tone: SEPARATE, path: [opt("travel", r.at.travel[0]).name + " (Q" + Q.travel.n + ")", "not asked"] })) }] };
  const part = (life) => { const rs = rows(ATLAS.cells.filter((c) => c.at.verifier === "shared" && c.at.life === life && answers(c, "test").some((t) => verbOf(t) === id) && (!sheet || SHEETS[sheet][1](c)))), late = (r) => (r.any ? 1 : 0);
    if (rs.every((r) => r.at.next && !r.at.nonce)) return sorted(rs, ["next", late, "rely"]).map((r) => ({ ...r, path: [opt("next", r.at.next[0]).name, rely(r)] }));
    const mine = (r) => r.at.test.filter((t) => verbOf(t) === id), next = (r) => (!r.at.next ? "any" : r.at.next.length > 1 ? "renewed" : word(r, "next"));
    if (life === "ends") return sorted(rs, [(r) => !r.at.next, "next", "nonce", "size", "test", "rely"]).map((r) => ({ ...r, three: true, path: [next(r), nonce(r) + (id === "hide" && mine(r).length === 1 ? ", " + fork(r) : ""), rely(r)] }));
    return sorted(rs, ["nonce", "size", late, "rely"]).map((r) => ({ ...r, path: [nonce(r), rely(r)] })); };
  return { qs: id === "skip" ? [["next"], ["rely"]] : [["nonce", "size"], ["rely"]], parts: (sheet ? SHEETS[sheet][2] : ["lasts", "ends"]).map((l) => ({ head: opt("life", l), rows: part(l) })) };
}

export function region(f, id, sheet) {
  patterns(f, 0.9);
  const P = plan(id, sheet), shared = !!VERB[id], tone0 = VERB[id] ?? (id === "separate" ? SEPARATE : "stock"), C = id === "own" ? [X.g, 146] : id === "separate" ? [X.g, 176] : id === "skip" ? [X.g, 236] : [X.g, 196], x0 = shared ? 328 : id === "own" ? 244 : 290;
  const meas = (t, o) => f.measure(t, { size: S, ...o }).w, all = P.parts.flatMap((p) => p.rows), corner = ATLAS.planes.find((p) => p.corner).corner;
  const yard = id === "separate" ? ATLAS.yardsticks.find((v) => v.reads) : ATLAS.yardsticks.find((v) => v.scheme === "frost"), yv = yard ? yard.reads ?? yard.bytes : 96;
  const cols = (r) => (r.three ? [X.g, 134, 242] : C), room = (r, l) => (l + 1 < r.path.length ? cols(r)[l + 1] - 11 : x0 - 1) - cols(r)[l] - (l ? 0 : 8);

  // ---- what each row prints, and on which line. It returns the height, or nothing if a label leaves the plate.
  const notes = new Set(), lay = (px) => { let sum = 0; const said = new Set();
    for (const r of all) { const c = r.c, look = r.look, lanes = [[]], items = (r.items = []), dim = !standing(look), chip = ["attack", "proofs", "dominated"].includes(look); r.tone ??= tone0;
      const fits = (j, a, b) => (lanes[j] ?? []).every((u) => a > u[1] + 11 || b < u[0] - 11), take = (j, a, b) => (lanes[j] ??= []).push([a, b]);
      r.corner = shared && c.corner && /^open/.test(ATLAS.corner.cells.find((k) => c.id.startsWith(k.row + "."))?.verdict);
      const walls = ATLAS.planes.filter((p) => Object.entries(p.at).every(([q, o]) => c.at[q] === o) && p.t === c.column?.[0] && p.n === c.column?.[1]).flatMap((p) => p.walls ?? []).filter((w) => w.to);
      const own = c.floor?.to ?? walls.find((w) => c.floor && !c.floor.fresh && w.bounds.some((b) => b.startsWith(c.floor.bound)))?.to, low = walls.filter((w) => w.bounds.includes("lb-signer-bytes")).map((w) => w.to);
      r.hatch = c.floor?.fresh && walls.find((w) => w.bounds.includes(c.floor.bound))?.to; // the bound on attempts, at the least bytes of an attempt
      r.floor = r.any || ["attack", "proofs", "carried"].includes(look) ? 0 : (r.corner && own < corner.to ? null : own) ?? (low.length ? Math.min(...low) : 0); if (r.floor < 1.2 * yv) r.floor = 0;
      const from = Math.max(px(yv), r.corner ? px(corner.to) : 0, r.floor ? px(r.floor) : 0) + 9;
      if (dim) { const by = list(r.cells.flatMap((k) => ((look === "carried" ? k.carried_by : k.beaten_by) ?? []).slice(0, r.cells.length > 1 || (look === "carried" && !/^no gain/.test(k.say ?? "no gain")) ? 1 : 2).map((s) => [s, look === "carried" && r.cells.every((j) => j.at.size === k.at.size) && k]))), L = LOOKS.find((k) => k[0] === look), byIdea = r.cells.every((k) => { const s = (k.carried_by ?? k.beaten_by)?.[0]; return s && (NAME.get(s)?.idea ?? !NAME.has(s)); }); // only ideas lack an entry
        const t = "**" + L[1] + "**" + (look === "carried" && by && /^no gain/.test(c.say ?? "no gain") ? " by " + by : look === "carried" && by && !r.any && !c.say.includes(by.replace(/\*/g, "").split(/[ ,]/)[0]) ? (/ serves$/.test(c.say) ? ": " + c.say + " (" + by + ")" : " by " + by + "; " + c.say) : look === "attack" || look === "proofs" ? " " + L[2] + ": " + c.say : c.say ? (byIdea ? " by an idea" + (c.at.life === "lasts" && BRIEF.has((c.carried_by ?? c.beaten_by)[0]) ? " short of the goal" : "") : "") + (r.cells.some((k) => k.by_estimate) && !/estimate/.test(c.say) ? ", on an estimate: " : ": ") + c.say : by ? " by " + by : ""), w = meas(t);
        const cut = from + w + 12 > X.x1 && t.match(/^(.+?[;:]) (.+)$/);
        (cut ? [cut[1], cut[2]] : [t]).forEach((s, j) => { const u = meas(s); take(j, from, from + u + 8); items.push({ x: from + 3, lane: j, parts: [{ t: s, w: u }], chip }); }); }
      const es = [...new Map(r.cells.flatMap(shown).map((e) => [e.scheme + e.bytes, e])).values()];
      if (!dim && c.best_carried) es.push({ ...NAME.get(c.best_carried.scheme), ...c.best_carried, best: false, life: 0, ghost: true });
      let next = 0;
      for (const e of es.filter((v) => v.bytes).sort((a, b) => a.bytes - b.bytes)) { const off = !e.on_size || dim || !!e.ghost || !!e.passive || (!e.best && e.scheme !== "ogive" && /holds? the key/.test(e.tag ?? "")), color = off ? "ink2" : "ink", weight = e.best && !off ? 700 : 400;
        const usual = c.column && e.t === c.column[0] && e.n === c.column[1], bears = usual ? c.column[2] : c.at.rely === "majority" ? Math.floor((e.t - 1) / 2) : e.t - 1;
        const tags = (e.tag ?? "").split(/[;,] /).filter((s) => s && !/^rung \w+$|^N = |^online part$|^128-bit level$|^our (sum|arithmetic)$/.test(s) && !(s === "all sign" && e.t === e.n) && !named(e, 42).includes(s) && e.qual !== s && !(e.short && s === "short of the goal") && !(s === "on 87" && /87/.test(named(e, 42)))).map((s) => (s.includes("$") ? s : s.replace(/(\d+)\^(\d+)/, (_, a, b) => "$" + a + "^{" + b + "}$"))), weak = /128-bit level/.test(e.tag ?? ""); const sum = e.kind === "published" && e.how !== "cited"; if (sum) notes.add("sum"); if (weak) notes.add("weak"); if (e.least) notes.add("least"); const apart = (!!e.apart || e.caveat === "weaker notion") && e.on_size && !e.best && !e.short && !e.ghost && !dim; if (apart) notes.add("apart"); if (e.kind === "ours" && /on 87|ML-DSA-87/.test(tags + named(e, 42))) notes.add("wide");
        const size = usual || tags.some((s) => /^[\d,]+ of [\d,]+$/.test(s)) ? "" : /parties/.test(e.setting) ? e.setting : e.t && e.n ? (e.t === e.n && id === "separate" ? num(e.t) + " signers" : num(e.t) + " of " + num(e.n)) : e.t ? "$T$ = " + num(e.t) : e.n ? "$N$ = " + num(e.n) : "";
        const setting = (tags) => e.ghost ? "serves from a row below" : [...new Set([size, id !== "separate" && e.f != null && e.t && !/corrupt/.test(size) && ((e.n && e.f < bears) || (shared && id !== "skip" && c.at.rely === "majority" && !usual && e.f !== c.column?.[2])) && !tags.includes(e.f + " corrupt at most") ? e.f + " corrupt" : "", e.life && !tags.some((s) => /no cap|a cap of/.test(s)) ? (e.scheme === "talus" ? "$2^{14}$ attempts a key" : (e.life >= 1e6 ? +(e.life / 1e6).toPrecision(3) + " million" : num(e.life < 2e3 ? e.life : +e.life.toPrecision(e.life < 1e4 ? 2 : 3))) + " per key") : "", ...tags, e.passive ? "passive" : ""])].filter(Boolean).join(", ");
        const x = px(e.bytes), width = (ps) => ps.reduce((a, p) => a + p.w + 6, 4), make = (nm, set = setting(tags)) => [{ t: e.kind === "published" ? "*" + nm + "*" : nm, weight, color, under: e.short }, { t: (e.least ? "≥ " : "") + bytes(e.bytes) + (weak || sum || apart ? "\u2009" : "") + (weak ? "§" : "") + (sum ? "†" : "") + (apart ? "‡" : ""), weight, color }, set && { t: set, size: 14, color: "ink2", set: true }, RUNGS.includes(e.far) && { rung: e.far, color: off ? "ink2" : undefined }].filter(Boolean)
          .map((p) => ({ ...p, w: p.rung ? rungWidth(f, p.rung) : meas(p.t, { size: p.size ?? S, weight: p.weight }) }));
        const parts = [42, 32, 27, 0].map((k) => make(named(e, k))).find((ps) => x + width(ps) <= X.x1 - 5) ?? [42, 32, 27].map((k) => make(named(e, k))).find((ps) => x + width(ps.filter((p) => !p.set)) <= X.x1 - 5) ?? make(named(e, 20)), wrap = x + width(parts) > X.x1 - 5, top = wrap ? parts.filter((p) => !p.set) : parts, rest = wrap ? parts.find((p) => p.set) : null;
        if (x + width(top) > X.x1 - 5) { if (e.bytes < 1e9) return null; const a = X.x1 - 24 - width(top); let j = 0; while (!fits(j, a - 12, X.x1)) j++; take(j, a - 12, X.x1); items.push({ x: a + 4, lane: j, parts: top, chip, beyond: e.kind }); continue; }
        const lines = [], holds = (s) => meas(s + ",", { size: 14 }) < X.x1 - 12 - from; for (const s of rest ? rest.t.split(", ") : []) { const k = lines.length - 1; if (k >= 0 && holds(lines[k] + ", " + s)) { lines[k] += ", " + s; continue; } if (k >= 0) lines[k] += ",";
          let run = ""; for (const w of holds(s) ? [s] : s.split(" ")) if (run && !holds(run + " " + w)) { lines.push(run); run = w; } else run += (run ? " " : "") + w; lines.push(run); } // a clause that is wider than the row breaks between words
        const more = lines.map((t) => ({ ...rest, t, w: meas(t, { size: 14 }) })), x2 = Math.min(x + 10, ...more.map((p) => X.x1 - 8 - p.w)); let j = next; while (!fits(j, x - 6, x + width(top)) || more.some((p, k) => !fits(j + 1 + k, x2, x2 + p.w))) j++;
        next = j + 1 + more.length; take(j, x - 6, x + width(top)); const plate = chip || e.bytes < 0.8 * r.floor || e.bytes < r.hatch; items.push({ e, off, dot: x, x: x + 10, lane: j, parts: top, chip: plate }); more.forEach((p, k) => { take(j + 1 + k, x2, x2 + p.w); items.push({ x: x2, lane: j + 1 + k, parts: [p], chip: plate }); }); }
      // Words with no place on the axis go where a line has room, at its right end or else at its left.
      const aside = (t, spare, lead = 0) => { const w = meas(t, { size: 14 }), spots = (items.length ? [X.x1 - 9 - w, from + lead] : [from + 3]).filter((x) => dim || (x >= from - 4 && x + w <= X.x1 - 5)), n = lanes.length; let at = null;
        for (const x of spots) for (let j = n - 1; j >= 0 && !at; j--) if (fits(j, x - lead - (w > 140 ? 24 : 0), x + w + (x === spots[0] ? 0 : 60)) && !items.some((i) => i.lane === j && i.dot > x)) at = [x, j];
        if (!at && n > 1) { const m = f.measure(t, { size: 14, width: 0.62 * w }), a = X.x1 - 9 - m.w, j = lanes.findIndex((_, k) => k + 1 < n && fits(k, a - 24, X.x1) && fits(k + 1, a - 24, X.x1));
          if (m.lines.length === 2 && j >= 0 && !dim) { take(j, a, X.x1); take(j + 1, a, X.x1); return items.push({ x: X.x1 - 9, lane: j + 0.5, pair: { t, w: m.w } }); } }
        if (!at && spare && !spots.some((x) => lanes.some((_, j) => fits(j, x - lead, x + w) && !items.some((i) => i.lane === j && i.dot > x)))) return; // words that fit only too near an entry take a line of their own
        if (!spots.length) { const m = f.measure(t, { size: 14, width: 0.62 * w }), a = X.x1 - 9 - m.w; let j = 0; while (!fits(j, a, X.x1) || !fits(j + 1, a, X.x1)) j++; take(j, a, X.x1); take(j + 1, a, X.x1); return items.push({ x: X.x1 - 9, lane: j + 0.5, pair: { t, w: m.w } }); } // too long for the ground beside a bound
        at ??= [spots[0], n]; take(at[1], at[0] - lead, at[0] + w); items.push({ x: at[0], lane: at[1], parts: [{ t, w, size: 14, color: items.length ? "ink2" : "ink" }], chip }); };
      { const free = es.filter((v) => !v.bytes).sort((a, b) => !a.year - !b.year), rest = dim ? [] : r.cells.flatMap((k) => k.entries).filter((v) => v.kind === "published" && !es.includes(v)), more = rest.length;
        if (free.length || more) aside((free.length ? "no price known: " + free.map((e) => "*" + named(e) + "*" + (e.year ? " (" + e.year + ")" : "")).join(", ") : "") + (more ? (free.length ? "; " : "") + (more > 2 ? more + " more published" : "also " + rest.map((e) => "*" + named(e) + "*").join(", ")) : "")); }
      const ways = ATLAS.ways.filter((w) => r.cells.some((k) => k.id === w.from)); if (dim && ways.length) aside((ways.length > 1 ? "**ways out:** " : "**way out:** ") + ways.map((w) => w.say).join(", "));
      if (look === "published") aside("as published"); if (look === "short") aside("**short of the goal**");
      // Ideas are named on lines of their own, with no place on the axis. What three lines cannot hold is counted.
      const thin = r.cells.flatMap(ideas), brief = thin.length && thin.every((e) => e.falls_short) ? thin[0].falls_short : "", names = [...new Set(thin.map((e) => named(e, 44) + (/obstacles/.test(e.link) ? " (meets an obstacle)" : e.falls_short && !brief && !/short-life|attempts$/.test(e.full) ? " (short-life)" : "")))];
      if (look === "idea" && !names.length) throw new Error("no idea is named in " + c.id);
      if (names.length) { const head = (look === "idea" ? (names.length > 1 ? "**held by ideas" : "**held by an idea") : names.length > 1 ? "ideas" : "idea") + (brief ? ", " + (names.length > 1 && brief === "short-life" ? "all " : "") + brief : "") + (look === "idea" ? ":** " : ": "), start = r.hatch ? px(r.hatch) + 6 : from, wide = X.x1 - start - 14, fill = (k) => { const out = [head];
          [...names.slice(0, k), ...(k < names.length ? [names.length - k + " more"] : [])].forEach((s, i) => { const t = out.at(-1) + (i ? " · " : "") + s; if (meas(t + " ·", { size: 14 }) <= wide) out[out.length - 1] = t; else { out[out.length - 1] = i ? out.at(-1) + " ·" : head.trimEnd(); out.push(s); } }); return out; };
        let k = names.length; while (k > 1 && fill(k).length > (r.hatch ? 5 : 3)) k--;
        let j = items.length ? lanes.length : 0; for (const t of fill(k)) { const w = meas(t, { size: 14 }); take(j, start, start + w + 8); items.push({ x: start + 3, lane: j++, parts: [{ t, w, size: 14, color: look === "idea" ? "ink" : "ink2" }], chip }); } }
      if (r.hatch) { const a = px(corner.to) + 12, m = f.measure(c.floor.say, { size: 14, width: px(r.hatch) - a - 10, leading: 1.2 }), n = m.lines.length; let j = 0; while (![...Array(n).keys()].every((k) => fits(j + k, a, a + m.w) && !items.some((i) => i.dot && i.lane === j + k))) j++;
        for (let k = 0; k < n; k++) take(j + k, a, a + m.w); items.push({ x: a, lane: j + (n - 1) / 2, block: m, t: c.floor.say }); } else
      if (c.floor?.say && !r.any && (!dim || own || c.floor.fresh) && !said.has((c.at.life === "lasts" && c.at.nonce ? rely(r) : r.path[0]) + c.floor.say) && said.add((c.at.life === "lasts" && c.at.nonce ? rely(r) : r.path[0]) + c.floor.say)) { const w = meas(c.floor.say, { size: 14 }), a = (r.corner ? px(corner.to) : px(yv)) + 12, j = lanes.findIndex((_, k) => fits(k, a, a + w));
        let two; const m = own && r.floor && f.measure(c.floor.say, { size: 14, width: px(r.floor) - a - 12, leading: 1.2 });
        if (m && m.lines.length === 1 && j >= 0) { take(j, a, a + w); items.push({ x: a, lane: j, parts: [{ t: c.floor.say, w, size: 14, color: "ink2" }], chip: true }); }
        else if (m && m.w <= px(r.floor) - a - 12 && m.lines.length === 2 && (two = lanes.findLastIndex((_, k) => k + 1 < lanes.length && fits(k, a, a + m.w) && fits(k + 1, a, a + m.w))) >= 0) { take(two, a, a + m.w); take(two + 1, a, a + m.w); items.push({ x: a, lane: two + 0.5, block: m, t: c.floor.say }); } else aside("**bound:** " + c.floor.say, !(own && r.floor === own) && !c.floor.fresh && c.id !== "lasting.one.few.helped"); }
      const tall = Math.max(...r.path.map((s, l) => (l && (l === r.path.length - 1 || all.filter((k) => k.c.at.life === c.at.life && k.path.slice(0, l + 1).join() === r.path.slice(0, l + 1).join()).length === 1) ? f.measure(s, { size: S, weight: 500, width: room(r, l), leading: 1.15 }).h : 0)));
      r.spans = lanes; r.from = from - 9; r.lanes = lanes.length; r.h = Math.max(lanes.length * LH + 2 * PAD, tall + 4); sum += r.h; }
    return sum; };
  // The axis is as long as the labels allow.
  const scale = (d) => (v) => x0 + 13 + d * Math.log10(v / yv); let best = null;
  if (shared) best = { d: (sheet ? [50, 48] : [54, 52, 50, 48]).find((d) => lay(scale(d))) }; else for (let d = 52; d <= 110; d += 2) { const h = lay(scale(d)); if (h && (!best || h - 0.7 * d <= best.cost)) best = { d, cost: h - 0.7 * d }; }
  if (!best?.d) throw new Error("no scale fits " + id);
  const px = scale(best.d), ticks = TICKS.filter(([v]) => px(v) < X.x1 - 26); lay(px);

  // ---- the head
  const t = f.text(20, 32, id === "own" ? "A verifier of its own" : cap(shared ? VERB_NAME[id] : opt("verifier", id).short), { size: 27, weight: 700, tone: id === "own" ? undefined : tone0 });
  f.text(t.r + 12, 35, sheet ? SHEETS[sheet][0] : shared ? opt("test", id)?.gloss ?? "The test reads values that no signer sees." : id === "own" ? "The signatures are not ML-DSA's." : cap(opt("verifier", id).name) + ".", { size: 16, color: "ink2" });
  let x = X.x1; for (const [q, s] of shared ? [["test", VERB_NAME[id]], ["verifier", opt("verifier", "shared").short]] : [["verifier", opt("verifier", id).short]]) { const b = f.text(x, 34, s, { size: S, anchor: "end", color: "ink2" }); question(f, b.l - 35, 34, Q[q].n); x = b.l - 50; }
  let y = 67; x = 20; const put = (w, draw, s, gap = 15) => { const tw = meas(s, { size: 14 }); if (x + w + 6 + tw > X.x1 + 4) { x = 20; y += 22; } draw(x); f.text(x + w + 6, y, s, { size: 14, color: "ink2" }); x += w + 6 + tw + gap; }, none = () => {};
  const lead = (s, o, rest, gap) => put(meas(s, { size: 14, ...o }) - 1, (u) => f.text(u, y, s, { size: 14, ...o }), rest, gap), cited = all.some((r) => r.cells.some((c) => c.entries.some((e) => e.kind === "published")));
  const dots = (test) => all.some((r) => r.items.some((i) => i.dot && test(i.e)));
  if (dots((e) => e.kind === "ours" && !e.short)) put(10, (u) => mark(f, u + 5, y, "ours", tone0), "ours"); if (dots((e) => e.short)) put(11, (u) => { mark(f, u + 5, y, "short", tone0); broken(f, u + 17, u + 17 + meas("short of the goal", { size: 14 }), y + 8.5, tone0); }, "short of the goal"); if (cited) put(10, (u) => mark(f, u + 5, y, "published"), "*published,* by its authors' claims", 18);
  lead("Bold:", { weight: 700 }, "the least bytes among the row's own designs at its goal", 0);
  x = 20; y += 23; lead("Grey:", { color: "ink2" }, "other size or terms");
  if (all.some((r) => r.look === "idea")) put(24, (u) => ground(f, rr(u, y - 8, 24, 16, 3), "idea", all.find((r) => r.look === "idea").tone), "ideas alone");
  if (all.some((r) => r.floor)) put(16, (u) => scarp(f, u, y - 7, 15, 14), "bound on bytes");
  if (all.some((r) => r.hatch)) put(22, (u) => paint(f, rr(u, y - 8, 22, 16, 3), "proofs", tone0, { k: 0.6 }), "barred for key-free proofs");
  if (all.some((r) => r.corner)) put(16, (u) => star(f, u + 8, y, 8), "FROST's corner");
  put(rungWidth(f, "2") - 1, (u) => rung(f, u, y, "2"), "rung: 1 assumes least", 0);
  f.line([20, y + 16], [X.x1, y + 16], { stroke: "rule", sw: 1.2 }); y += 35; x = 20;
  P.qs.forEach((qs, l) => { x = l ? C[l] - 26 : 20; for (const q of qs.filter((k) => k === "fork" || all.some((r) => r.at[k]))) { const s = q === "fork" ? "By the standard's tests, or by one number?" : Q[q].text;
    question(f, x, y, Q[q === "fork" ? "test" : q].n); x = f.text(x + 36, y, s, { size: 15, weight: 600 }).r + 20; } y += 23; });
  y -= 9;

  // ---- the parts
  for (const part of P.parts) { const yh = y + 16, pen = (sw) => ({ stroke: id === "own" ? "ink2" : f.tone(tone0).line, sw, cap: "butt" });
    if (part.head) { question(f, 20, yh, Q.life.n); f.text(56, yh, "A " + part.head.short, { size: 16, weight: 700 }); }
    const axis = (v0) => { for (const [v, s] of ticks) { f.text(px(v), v0 - 2, s, { size: 14, anchor: "middle", color: "ink2" }); f.line([px(v), v0 + 7], [px(v), v0 + 13], { stroke: "ink2", sw: 1.2, cap: "butt" }); } if (yard) f.text(px(yv) + 12, v0 - 2, yard.name + " " + bytes(yv), { size: 14, weight: 700, anchor: "end" }); };
    if (part.rows.some((r) => r.items.some((i) => i.dot))) axis(yh + 2); y = yh + 15;
    for (const [s, rs] of group(part.rows, (r) => r.path[0])) { const need = f.measure(s, { size: 15, weight: 700, width: room(rs[0], 0), leading: 1.15 }).h + 4, have = rs.reduce((a, r) => a + r.h + 3, -3); if (need > have) rs[0].h += need - have;
      if (y - yh > (have > 900 ? 300 : 730) && have > 200) { axis(y + 7); y += 20; }
      for (const r of rs) { r.y = y; y += r.h + 3; } y += 5; }
    for (const r of part.rows) { const d = rr(x0, r.y, X.x1 - x0, r.h, 5), top = r.y + (r.h - r.lanes * LH) / 2;
      if (r.look === "held" && id === "separate") f.path(d, { fill: f.tone(r.tone).fill, stroke: r.tone, sw: 1.4, layer: "back" }); else ground(f, d, r.look, r.tone);
      if (r.hatch) { const a = px(corner.to) + 2, b = px(r.hatch); f.rect(a, r.y + 2, b - a, r.h - 4, { fill: "url(#proofs)", r: 0, layer: "back" }); f.line([b, r.y + 2], [b, r.y + r.h - 2], { stroke: "ink2", sw: 1.4, cap: "butt", layer: "back" }); }
      // The lines of the axis run down a row to the left of its words, and a stem leads from the left to each dot.
      if (standing(r.look) && r.look !== "idea") { const edge = (j) => (j <= 0 ? r.y + 1.5 : j >= r.lanes ? r.y + r.h - 1.5 : top + j * LH);
        for (const [v] of ticks) if (px(v) > r.from + 2) r.spans.forEach((s, j) => { if (s.every(([p]) => px(v) < p - 2)) f.line([px(v), edge(j)], [px(v), edge(j + 1)], { stroke: "ink3", sw: 1, layer: "back", cap: "butt", opacity: f.theme === "dark" ? 0.55 : 0.6 }); });
        for (const i of r.items) if (i.dot) { const a = Math.max(r.from, ...r.spans[i.lane].filter(([, q]) => q < i.dot - 6).map(([, q]) => q + 4)), cy = top + (i.lane + 0.5) * LH;
          if (i.dot - 5 > a) f.line([a, cy], [i.dot - 4, cy], { stroke: i.off || i.e.kind === "published" ? (f.theme === "dark" ? "ink2" : "ink3") : f.tone(r.tone).line, sw: i.e.best && !i.off ? 2.6 : 1.5, layer: "back", cap: "butt", opacity: i.off && f.theme === "dark" ? 0.5 : 0.75 }); } }
      if (r.floor) scarp(f, x0 + 1, r.y + 1, px(r.floor) - x0 - 1, r.h - 2);
      if (yard) f.line([px(yv), r.y + 3], [px(yv), r.y + r.h - 2], { stroke: "ink", sw: 1.6, dash: "0.1 4.4" });
      for (const i of r.items) { const cy = top + (i.lane + 0.5) * LH; let u = i.x;
        if (i.pair) { f.text(u, cy, i.pair.t, { size: 14, color: "ink2", width: i.pair.w + 1, anchor: "end", leading: LH / 14 }); continue; }
        if (i.block) { f.rect(u - 5, cy - i.block.h / 2 - 2, i.block.w + 10, i.block.h + 5, { fill: ice(f), r: 4 }); f.text(u, cy, i.t, { size: 14, color: "ink2", width: i.block.w + 1, leading: 1.2 }); continue; }
        if (i.chip) f.rect(u - (i.dot ? 17 : 5), cy - 9, i.parts.reduce((a, p) => a + p.w + 6, 4) + (i.dot ? 12 : 0), 18, { fill: r.hatch ? f.tone(r.tone).fill : ice(f), r: 4 });
        if (i.beyond) { f.arrow([X.x1 - 25, cy], [X.x1 - 3, cy], { color: "ink2" }); mark(f, u - 10, cy, i.beyond, r.tone); }
        if (i.dot) mark(f, i.dot, cy, i.e.short ? "short" : i.e.kind, r.tone, { color: i.off ? (i.e.kind === "published" ? "ink2" : f.c.ink3) : undefined });
        for (const p of i.parts) { if (p.rung) rung(f, u, cy, p.rung, { color: p.color }); else f.text(u, cy, p.t, { size: p.size ?? S, weight: p.weight, color: p.color });
          if (p.under) broken(f, u, u + p.w, cy + 8.5, r.tone); u += p.w + 6; } } }
    const runs = part.rows.reduce((a, r, i, rs) => { if (r.corner) { if (i && rs[i - 1].corner) a.at(-1).push(r); else a.push([r]); } return a; }, []);
    for (const cs of runs) { const a = px(corner.from) + 4, b = px(corner.to) - 3, t0 = cs[0].y + 3, t1 = cs[cs.length - 1].y + cs[cs.length - 1].h - 3, m = (t0 + t1) / 2, tall = t1 - t0 > 74 && b - a > 62, long = !tall && t1 - t0 > 170;
      f.rect(a, t0, b - a, t1 - t0, { fill: "bg", stroke: "ink", sw: 1.6, dash: "5 3.5", r: 6 }); star(f, (a + b) / 2, tall ? m - 18 : long ? m - 66 : m, 9);
      if (tall) f.text((a + b) / 2, m - 4, "**FROST's**\n**corner**", { size: 14, anchor: "middle", v: "top", leading: 1.15 });
      else if (long) f.text((a + b) / 2, m + 12, "**FROST's corner**", { size: 15, anchor: "middle", rotate: -90 }); }
    const limb = (rs, l, xs, y0) => { const kids = group(rs, (r) => r.path[l]), ys = kids.map(([, g]) => (g[0].y + g[g.length - 1].y + g[g.length - 1].h) / 2), sw = [3, 2, 1.6][l];
      f.line([xs, Math.min(y0, ys[0])], [xs, Math.max(y0, ys[ys.length - 1])], { ...pen(sw), cap: "square" });
      kids.forEach(([s, g], i) => { const C = cols(g[0]), cy = ys[i], inner = l + 1 < g[0].path.length, to = inner ? C[l + 1] - 11 : x0 - 1, h = g[g.length - 1].y + g[g.length - 1].h - g[0].y;
        const b = f.text(C[l], cy, s, { size: l ? S : 15, weight: l ? 500 : 700, width: room(g[0], l), leading: 1.15, tone: id === "own" && !l ? g[0].tone : undefined });
        f.line([xs, cy], [C[l] - 4, cy], pen(sw)); if (to > b.r + 6) f.line([b.r + 4, cy], [to, cy], pen(Math.min(sw, 2)));
        if (!l && !g[0].any && s === rely(g[0]) && h > 56 && part.head?.id === "lasts") { const o = opt("rely", g[0].at.rely[0]), few = g.some((r) => r.at.size); f.text(C[0], b.b + 5, o.many[2] + " of " + o.many[0] + " corrupt" + (few && h > 60 ? ";\nfew: " + o.few[2] + " of " + o.few[0] : ""), { size: 14, color: "ink2", v: "top", width: to - C[0] + 1, leading: 1.15 }); }
        if (inner) limb(g, l + 1, to, cy); }); };
    limb(part.rows, 0, X.trunk, part.head ? yh + 10 : yh - 43);
  }
  const { few, many } = opt("rely", "unaided"), col = all[all.length - 1].c.column;
  const what = id === "separate" ? "A dot marks the bytes that the verifier reads, for " + num(col[0]) + " of " + num(col[1]) + " signers unless named." : "A dot marks the bytes that the busiest signer sends per signature, at " + many[0] + " of " + many[1] + " unless named (helped: " + opt("rely", "helped").many[0] + " sign" + (all.some((r) => r.at.size) ? "; few: " + few[0] + " of " + few[1] : "") + ")" + (id === "own" && all.some((r) => !r.at.test) ? ", and for a sum what the verifier reads." : ".");
  const bear = shared && id !== "skip" ? " Corrupt holders, signing or not: " + Q.rely.options.map((o) => o.id + " " + o.many[2]).join(", ") + (all.some((r) => r.at.size?.includes("few")) ? "; among few, " + opt("rely", "majority").few[2] + " for a majority and " + few[2] + " else" : "") + "." : "";
  const signs = [notes.has("least") && "≥ a part of the bytes", notes.has("weak") && "§ the 128-bit level", notes.has("sum") && "† our arithmetic on published tables", notes.has("apart") && "‡ an estimate with no run at its size, or changed terms, never bold"].filter(Boolean).join("; ");
  f.text(20, y + 4, what + bear + (all.some((r) => r.items.some((i) => i.parts?.some((p) => / per key/.test(p.t ?? "")))) ? " *Per key* counts signatures." : "") + (signs ? " Signs: " + signs + "." : "") + (notes.has("wide") ? " *On 87* means on ML-DSA-87's verifier, with a narrower key at ML-DSA-65's level by our estimate." : "") + (cited ? " Cells and rungs of published work are our reading." : "") + (id === "skip" ? " TALUS proves the leak for summed nonces, Agrawal, Stehlé and Yadav state the attack, and Niot treats the test on low bits." : "") + (id === "hide" && sheet === "standard" ? " Most MPC papers count messages point to point and lead with online bytes (Quorus 2.2 MB, Triptych 2.5, Beskar 0.6), while we count messages to one coordinator." : ""), { size: 14, color: "ink2", v: "top", width: X.x1 - 20, leading: 1.3 });
}
// A lower bound on the bytes: a flat ground up to a combed edge.
function scarp(f, x, y, w, h) { f.rect(x, y, w, h, { fill: ice(f), r: 0 }); f.rect(x, y, w, h, { fill: "ink3", r: 0, opacity: f.theme === "dark" ? 0.32 : 0.42 }); let d = "M" + (x + w).toFixed(1) + " " + y.toFixed(1) + "v" + h.toFixed(1); for (let t = y + 3; t < y + h - 1; t += 5.5) d += "M" + (x + w).toFixed(1) + " " + t.toFixed(1) + "h-5";
  f.path(d, { stroke: "ink", sw: 1.4, cap: "butt" }); }
function star(f, x, y, r) { f.poly(Array.from({ length: 10 }, (_, i) => { const R = i % 2 ? r * 0.42 : r, a = -Math.PI / 2 + i * Math.PI / 5; return [x + R * Math.cos(a), y + R * Math.sin(a)]; }), { fill: "ink", sw: 0, layer: "top" }); }
