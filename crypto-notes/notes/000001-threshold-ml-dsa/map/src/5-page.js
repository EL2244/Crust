// Cards, controls, search, and the drawing of the page.
const LINKS = [["note", "Page"], ["spec", "Specification"], ["proof", "Proof"], ["lean", "Lean model"], ["rust", "Rust"], ["tie", "Refinement proof"], ["bench", "Benchmarks"], ["paper", "Paper"]];
const href = (u) => (/^[a-z]+:/.test(u) ? u : (D.base ?? "../") + u);
const out = (u, t) => '<a href="' + esc(href(u)) + '" target="_blank" rel="noopener">' + t + "</a>";
const links = (o) => { const l = LINKS.flatMap(([k, n]) => list(o?.[k]).slice(0, 1).map((u) => "<span>" + out(u, n) + "</span>")); return l.length ? '<p class="links">' + l.join("") + "</p>" : ""; };
const showCost = (c) => (c.unit === "B" ? MEASURES["bytes-later"].show(c.value) : c.unit === "ms" ? (c.value >= 7.2e6 ? Math.round(c.value / 3.6e6) + " h" : c.value >= 1e3 ? three(c.value / 1e3) + " s" : three(c.value) + " ms") : /^rounds/.test(c.what) ? MEASURES["rounds-online"].show(c.value) : c.value >= 1e9 ? "2<sup>" + +Math.log2(c.value).toFixed(1) + "</sup>" : Number.isInteger(c.value) && c.value < 1e5 ? c.value.toLocaleString("en-US") : c.value.toLocaleString("en-US", { maximumSignificantDigits: 3 }));
const place2 = (c) => '<button class="chip cell ' + force(c) + '" data-c="cell:' + c.id + '">' + cap(where(c)) + "</button>";

const needs = (o) => Object.entries(o || {}).map(([a, xs]) => { const t = TERMS.get(a) ?? TERMS.get("rung"); return (TERMS.has(a) ? esc(t.name.toLowerCase()) + ": " : a + " on rung ") + list(xs).map((x) => esc(t.options.find((y) => y.id === x)?.name ?? x)).join(" or "); }).join("; ");
const ways = (c) => list(D.ways).filter((w) => w.from === c.id || (C.has(w.from) && twin(C.get(w.from), c) && w.from.split(".").slice(0, -1).join() === c.id.split(".").slice(0, -1).join()));
const rounds = (v) => { const r = MEASURES["rounds-online"].show(v); return r + (r === "1" ? " round" : " rounds"); }, inBytes = (p) => (p.least ? "≥ " : "") + MEASURES["bytes-later"].show(p.value ?? p.bytes);
const toldRounds = (words, v) => [rounds(v), v + " round", ["one", "two", "three", "four", "five"][Math.round(v) - 1] + " round"].some((x) => ("; " + words).includes(" " + x));
const chips = (ids) => list(ids).filter((i) => S.has(i)).map((i) => chip(S.get(i))).join("");
/** The first of many chips, with the others in a fold. */
const few = (xs, k, word = " more") => { const row = (ys) => (ys.length ? "<p>" + ys.map((s) => chip(s)).join("") + "</p>" : ""), n = xs.length - k < 3 ? xs.length : k; return row(xs.slice(0, n)) + (xs.length > n ? '<details class="fold2"><summary>' + (xs.length - n) + word + "</summary>" + row(xs.slice(n)) + "</details>" : ""); };
/** The mark on a price that falls short of the goal, unless its words say so. */
const lacking = (p, words = p?.tag) => (p?.short && !/short of the goal/.test(words ?? "") ? '<i class="flag">short of the goal</i>' : "");
const AS_PUBLISHED = "Published entries give their authors' claims. Their cells and rungs are our reading, and many prices are our arithmetic on their tables.";
/** For a cell of FROST's corner: the design of its row that comes nearest. */
function nearest(base, best) {
  const frost = S.get("frost"), yard = ["bytes-later", "rounds-online"].map((w) => price(frost, w, [17, 25])?.value), s = S.get(best?.scheme), e = s && list(base.entries).find((x) => x.scheme === s.id && x.bytes === best.bytes);
  const named = list(base.entries).filter((x) => x.idea && x.show).map((x) => x.scheme), h = !s && (holders(base, true).find((x) => x.p) ?? servers(base).find((x) => x.p));
  return "<h3>Nearest in this row <small>FROST sends " + inBytes({ value: yard[0] }) + " in " + rounds(yard[1]) + '</small></h3><p class="esc">' +
    (s ? chip(s) + [inBytes({ ...e, value: best.bytes }), rounds(best.rounds), best.setting !== "17 of 25" && "at " + esc(best.setting), e && esc(unmet(base, { s, p: e })), e && esc(whose(s, { ...e, value: e.bytes })), lacking(best)].filter(Boolean).join(", ")
      : h ? chip(h.s) + [inBytes(h.p), h.p.near && at(h.p) && "at " + at(h.p), lacking(h.p)].filter(Boolean).join(", ") : named.length ? "Only ideas stand here: " + chips(named) : "No design stands here.") + "</p><p>" + place2(base) + "</p>";
}
/** Where a way out leads. A way into a region keeps the fate of the test, and names a capped key and an unaided design. */
function exits(w) {
  if (C.has(w.to)) return [C.get(w.to)];
  const held = [...list(D.lands), ...list(D.regions)].find((r) => r.id === w.to).cells.filter((i) => /^held/.test(C.get(i).verdict)), same = held.filter((i) => i.split(".").includes(w.from.split(".")[1])), pool = same.length ? same : held;
  return [...new Set([same[0], pool.find((i) => /unaided/.test(i))].filter(Boolean))].map((i) => C.get(i));
}
/** Who gives a figure of a published scheme: its authors, other authors, or our sum. */
const alike = (a, b) => typeof a === "number" && typeof b === "number" && Math.abs(a / b - 1) < 0.01;
const teller = (s, what, v) => { const rs = list(s.stated).filter((r) => r.what === what && alike(r.value, v)); return rs.length && rs.every((r) => r.reported_by && r.reported_by !== "FIPS 204") ? rs[0].reported_by : ""; };
const whose = (s, p) => { const by = p && !briefCard(s) && teller(s, p.what, p.value); return ourSum(s, p) || (/our sum/.test(p?.tag ?? "") ? "our sum" : by ? "reported by " + by : ""); };
const counted = (s, v) => { const rs = list(s.stated).filter((r) => r.what === "rounds-online" && alike(r.value, v)); return s.kind === "published" && !briefCard(s) && rs.length > 0 && rs.every((r) => r.how === "computed"); };
/** What a price leaves unsaid: the part after the message, the work, the stored data and the first read under a new key. */
const EXTRA = ["online", "work", "store", "reads_new"];
const extrasOf = (s, l) => { const c = list(s.costs).filter((x) => x.what === "bytes-later" && x.t === l.t && x.n === l.n && Math.abs(x.value / l.value - 1) < 0.02)[0] ?? {}; return Object.fromEntries(EXTRA.flatMap((k) => [k, k + "_how"]).map((k) => [k, /^reads_new/.test(k) ? l[k] : l[k] ?? c[k]])); };
function extras(s, l, brief) {
  if (briefCard(s) || l.value == null) return [];
  const x = extrasOf(s, l), B2 = MEASURES["bytes-later"].show, how = (k) => (!brief && x[k + "_how"] && x[k + "_how"] !== l.how ? " (" + esc(x[k + "_how"]) + ")" : ""), all = x.online >= 0.98 * l.value;
  return [x.online && l.what === "bytes-later" && (all ? (brief ? "" : "All of it goes after the message") : B2(x.online) + (brief ? " online" : " of it goes after the message" + how("online"))),
    x.work && MEASURES["cpu-party"].show(x.work) + (brief ? " of work" : " of processor time for one party" + how("work")),
    x.store && (brief ? "stores " + B2(x.store) : "A party stores " + B2(x.store) + how("store") + ", and any ready batch or pool in memory comes on top"),
    x.reads_new && (brief ? B2(x.reads_new) + " read at a new key" : "Under a new key the verifier first reads " + B2(x.reads_new) + how("reads_new"))].filter(Boolean);
}
const unsaid = (words) => (x) => !words.includes(x) && !(/ of work$/.test(x) && / of work/.test(words));   // what the words of a price do not say already
/** Runs f as if the size in view were that of the price p. */
const atSize = (p, f) => { const was = st; if (p?.t && p.n) st = { ...st, n: p.t + "-" + p.n }; try { return f(); } finally { st = was; } };
/** The margin in a list: from five bits under a stock key it is printed, a level likewise, and a design with no row says so. */
const marginNote = (s, p) => (!own(s) ? "" : atSize(p, () => { const g = margin(s), u = under(s, true), rows = list(s.security?.margins);
  return !rows.length && !g ? "no margin row" : lost(s) ? lost(s) + elsewise(g, p).replace(/.+/, " at $&") : u ? u.say : g?.bits < 0 && p?.n > 4 * +/of (\d+)/.exec(g.at?.[0] ?? "")?.[1] ? "margin " + g.gates + " bits at " + g.at[0] : ""; }));   // a list loses more with more keys
/** Whether a figure is the price of the entry. */
const filed = (e, s, p) => !!e && !!p && (e.bytes == null || (p.what === (e.what ?? "bytes-later") && !p.calm && ((p.t == e.t && p.n == e.n && Math.abs(p.value / e.bytes - 1) < 0.01) || (!own(s) && p.value === e.bytes))));
/** The rows of a cell's card, by level and by price within a level. At the cell's own size each priced entry is a row. Elsewhere each holder is one, at the price in view. */
function ranked(c, held) {
  const home = !st.y && same2(sizeOf(c), c.size) && (!filtered() || beyond(c));
  const rows = held.flatMap((h) => { const es = list(c.entries).filter((e) => e.scheme === h.s.id), priced = home ? es.filter((e) => e.bytes != null && [whatOf(c), "bytes-online"].includes(e.what)) : [];
    return !priced.length ? [{ ...h, e: es.find((e) => filed(e, h.s, h.p)) ?? es[0] }] : priced.map((e) => { const { what, t, n, f, how, least, apart, ours, level, short } = e, part = what !== whatOf(c);
      return { s: h.s, e, leads: !!e.best, p: { what, value: e.bytes, t, n, f, how, least, apart, ours, level, short, tag: e.tag, pair: e.rung, near: part || !e.on_size || !!e.passive, off: !e.on_size } }; }); });
  const told = (x) => /128-bit|123-bit|ML-DSA-(44|87)/.exec(typeof x === "number" ? "ML-DSA-" + x : x ?? "")?.[0];
  const level = ({ s, p, e }) => (s.kind === "classical" ? "Pre-quantum" : !p ? "No figure" : p.short ? "Short of the goal" : told(e?.level) || told(p.level) || told(p.tag) || told(String(offLevel(s, p))) || (list(s.attrs?.verifier).join() === "v-own" || /Falcon|UOV/.test([p.tag, e?.long].join()) ? "Other parameter sets" : "ML-DSA-65"));
  const part = (h) => !!(h.p?.least || h.s.all_sign || h.p?.what === "bytes-online" || /multisignature|all sign|online part/.test(h.p?.tag ?? "")), by = new Map();
  for (const h of rows) by.set(level(h), [...(by.get(level(h)) ?? []), h]);
  const LAST = ["Other parameter sets", "Short of the goal", "Pre-quantum", "No figure"], rank = ([k, xs]) => (/65/.test(k) ? -99 : LAST.includes(k) ? 1 + LAST.indexOf(k) : -xs.length / 99);
  return [...by].sort((a, b) => rank(a) - rank(b)).map(([k, xs]) => [/bit$/.test(k) ? "At the " + k + " level" : /^ML/.test(k) ? "At " + k : k, xs.sort((a, b) => +!a.leads - +!b.leads || +!whole(a) - +!whole(b) || +part(a) - +part(b) || (a.p?.value ?? 0) - (b.p?.value ?? 0))]);
}
/** One row of that list: the name, the price and what goes with it. */
function holder(c, { s, p, pair, e, leads }) {
  const what = whatOf(c), g = rungs(s, p ?? { pair }), same = !!p && filed(e, s, p), long = !p || same ? e?.long : undefined, words = long ?? p?.tag ?? "";   // the words of an entry go with its own price
  const beside = p && !same && e?.long && e.bytes != null ? "<u>for the " + inBytes(e) + (e.what === "verify-bytes" ? " read" : " sent") + (at(e) ? " at " + commas(at(e)) : "") + ": " + tagged({ tag: e.long }) + "</u>" : "";   // beside another figure they name the price that they are for
  const life = beside && list(s.costs).find((x) => x.what === "signatures-per-key" && x.t === p.t && x.n === p.n), whence = whose(s, p);
  return '<button class="' + (own(s) ? tone(s) : "t-plain") + ((s.lead ?? 3) <= 1 ? " main" : "") + '" data-c="scheme:' + s.id + '"><span>' + icon(s) + esc(cap(same && own(s) && e.full || s.name)) + "</span><em" + (p?.near || p?.short ? ' class="near"' : "") + ">" + (p ? (p.least ? "≥ " : "") + MEASURES[what].show(p.value) : "<u>no figure</u>") + "</em><small>" +
    [leads && "<b>leads at its size</b>", same && !st.y && e.rounds != null && !briefCard(s) && !toldRounds(long, e.rounds) && rounds(e.rounds) + (counted(s, e.rounds) ? " (our count)" : ""), p && !same && !st.y && own(s) && besides(s, "rounds-online", p) != null && rounds(besides(s, "rounds-online", p)), same && e.what !== what && !/online/.test(words) && "online part", ...(p && !st.y ? extras(s, same && e.bytes != null ? { ...e, value: e.bytes } : p, true).filter(unsaid(words)) : []), g && "core " + g[0] + (g[1] === "–" ? "" : ", machinery " + g[1]),
      own(s) ? rich((same && e.mark_note) || (MARKS[s.evidence] ?? s.evidence)) : s.kind === "classical" ? "pre-quantum" : /^reported/.test(whence) ? whence : "as published" + (whence && !/our (sum|arithmetic)/.test(words) ? ", " + whence : ""),
      !long && !beside && fresh(s.cond, words), esc(marginNote(s, p)), p && !p.off && p.f !== (c.column?.[2] ?? p.f) && !/\d corrupt/.test(words) && bearing(p),
      (caveat(p) || long) && "<u>" + tagged(long ? { ...p, tag: long } : p) + "</u>", life && showCost(life) + " signatures a key", beside].filter(Boolean).join(" · ") +
    '</small><span class="strip"><b style="width:' + (p ? (pos(what, p.value) * 100).toFixed(1) : 0) + '%"></b></span></button>';
}
/** The verdict in words. A cell that holds both names both, the one that leads first. */
function verdictOf(c, v, hs) {
  const k = camp(c);
  if (k === "both") return hs[0].s.kind === "published" ? "held by published work, which leads, and by a main design of ours" : "held by a main design of ours, which leads, and by published work";
  if (k === "cited" && filtered() && !beyond(c)) return "held by published work, for this need";
  if (k === "open") return "an open problem";
  return c.verdict_say && v === force(c) && (k === v || c.as_published) ? c.verdict_say : v === "dominated" && c.by_estimate ? "dominated, by an estimate" : VERDICTS.find((x) => x[0] === k)[1];
}
/** A condition, less the clauses that a tag repeats. */
const fresh = (cond, tag = "") => (!cond ? "" : /\$/.test(cond) ? (tag.includes(cond) ? "" : rich(cond)) : esc(cond.split("; ").filter((x) => !tag.includes(x)).join("; ")));
/** One bound on a cell, open if it is the first. */
function onCell(x, open, loose) {
  const b = B.get(x.id), ways2 = list(x.doors ?? b.doors), kind = x.force ?? b.force;
  return '<details class="why"' + (open ? " open" : "") + '><summary><i class="v ' + (kind ? force({ verdict: "barred", force: kind }) : /proof/.test(boundSort(b)) ? "unproved" : "other") + '"><i></i></i>' + Rich(b.name) + (x.condition && !x.named ? "<small>a condition on proofs or settings, and no bar on the cell</small>" : x.whole === false && loose ? "<small>with " + needs(x.needs) + "</small>" : "") + "</summary><p>" + rich(b.line) + ' <button class="link" data-c="bound:' + b.id + '">More</button></p>' +
    [["Price", x.price && rich(x.price)], ["Holds if", x.under && rich(x.under)], ["Ways round", ways2.map(rich).join("; ")]].map(([k, t]) => (t ? "<p><u>" + k + "</u> " + t + "</p>" : "")).join("") + "</details>";
}
function cellCard(c) {
  const what = whatOf(c), v = seen(c), hs = (findLead(), onTop(c)), all = !filtered() || beyond(c), priced = hs.filter((h) => !idea(h.s)), named = (s) => list(c.entries).findIndex((e) => e.scheme === s.id && e.show) + 1 || 999;
  const ideas = hs.map((h) => h.s).filter(idea).sort((a, b) => named(a) - named(b)), left = list(c.schemes).map((i) => S.get(i)).filter((s) => s && s.kind !== "dead" && !hs.some((h) => h.s === s));
  const on = new Set(Need.walls(c).map((w) => w.b.id)), bounds = list(c.bounds).filter((x) => B.has(x.id)), binds = bounds.filter((x) => x.named || on.has(x.id)), loose = bounds.filter((x) => !binds.includes(x));
  const region = list(D.regions).find((r) => list(r.cells).includes(c.id)), bar = v === "unproved" && force(c) === v && naming(c, v)[0], section = (h, t) => (t ? "<h3>" + h + "</h3>" + t : ""), para = (t) => (t ? "<p>" + t + "</p>" : "");
  // The mark is that of the verdict. Under a need it is the strongest among the designs of ours that are left.
  const mine = priced.filter((h) => own(h.s)), mark = v === "cited" || v === "idea" || hs[0]?.s.kind === "published" ? "" : all || !/held|short/.test(v) ? c.mark : mine.some((h) => h.s.evidence === "lean") && c.mark === "lean" ? "lean" : mine.length ? "proof" : "";
  return '<p class="kind"><i class="v ' + camp(c) + '"><i></i></i>' + cap(verdictOf(c, v, hs)) + (mark ? "<sup>" + esc(MARKS[mark] ?? mark) + "</sup>" : "") + '</p><div class="here">' + stamp((x) => (x === c ? "all" : "")) + "<div><h2>" + cap(where(c)) + '</h2><details class="fold2 asked"><summary>The questions, and its answers</summary><dl class="path">' +
    Object.entries(c.at).map(([q, o]) => "<dt>" + rich(Q.get(q).text) + "</dt><dd>" + cap(list(o).map((x) => rich(option(q, x)?.name ?? x)).join(" or ")) + "</dd>").join("") + (c.star ? "<dt>And the price?</dt><dd>FROST's corner</dd>" : "") + "</dl></details></div></div>" +
    (bar ? '<p class="line bar"><b>Barred by a ' + esc(boundSort(bar)) + ": " + rich(bar.name) + ".</b> The bound limits proofs, and it breaks no scheme.</p>" : "") +
    (c.say && c.say !== bar?.name && !c.note?.includes(c.say) ? '<p class="line"><b>' + Rich(c.say) + "</b></p>" : "") +
    (beyond(c) ? '<p class="foot">This cell lies outside the need that you stated, so it shows all that it holds.</p>' : "") +
    (v === "carried" ? '<p class="foot">' + cap(VERDICTS.find((x) => !x[0])[1]) + ".</p>" : "") +
    (c.note ? '<p class="line">' + (/\d ?[kM]?B\b/.test(c.note) ? ownAt(c, c.note, true).replace(/^, at (.*)/, "<u>At $1:</u> ") : "") + rich(c.note) + "</p>" : "") + (c.star ? nearest(c.star, c.nearest) : "") +
    para(c.long && Rich(c.long).replace(/[^.]$/, "$&.")) + para(c.why && rich(c.why)) + (c.floor?.say ? "<p><u>Lower bound on the price" + ownAt(c, c.floor.long ?? c.floor.say) + "</u> " + rich(c.floor.long ?? c.floor.say) + (c.floor.link ? " " + out(c.floor.link, "Page") : "") + "</p>" : "") +
    para(c.credit && "<u>Credit</u> " + list(c.credit).map((x) => rich(x.cite ?? x.name ?? x)).join("; ")) + '<p class="links">' + [[c.link || region?.note, "Page"], [c.by_estimate && c.estimate, "The estimate"]].map(([u, t]) => (u ? "<span>" + out(u, t) + "</span>" : "")).join("") + "</p>" +
    section("Carried by <small>a design of another cell</small>", para(chips(c.carried_by))) + section("Dominated by", para(list(c.beaten_by).map((i) => (S.has(i) ? chip(S.get(i)) : C.has(i) ? place2(C.get(i)) : "")).join(""))) +
    (S.has(c.best_carried?.scheme) && !filtered() && same2(sizeOf(c), c.size) ? '<p class="esc"><u>A design that relies on less sends fewer bytes:</u> ' + chip(S.get(c.best_carried.scheme)) + (c.best_carried.bytes ? inBytes(c.best_carried) : "") + "</p>" : "") +
    section("Ways out", ways(c).map((w) => '<p class="esc"><b>' + Rich(w.say) + "</b> " + exits(w).map(place2).join("") + "</p>").join("")) +
    (priced.length ? "<h3>Held by <small>" + MEASURES[what].name + ", at " + commas(sizeOf(c).join(" of ")) + '</small></h3><div class="rank">' + ticks(what) + ranked(c, priced).map(([level, xs], _, levels) => (levels.length > 1 || /^Short/.test(level) ? '<h4 class="level">' + level + "</h4>" : "") + xs.map((h) => holder(c, h)).join("")).join("") + "</div>" + (priced.some((h) => h.s.kind === "published") ? '<p class="foot">' + AS_PUBLISHED + "</p>" : "") : "") +
    section("Ideas here <small>by name, with no price</small>", few(ideas, Math.max(6, ideas.filter((s) => named(s) < 999).length))) + section("Also made for this cell", para(chips(c.aside))) +
    section("See also", list(c.see).filter((x) => S.has(x.scheme)).map((x) => '<p class="esc">' + chip(S.get(x.scheme)) + rich(x.say) + "</p>").join("")) +
    section("Not for this need", left.filter((s) => !idea(s)).map((s) => '<p class="esc">' + chip(s) + esc(dropped(c, s)) + "</p>").join("") + few(left.filter(idea), 0, " ideas")) +
    section("Bounds on this cell", binds.map((x, i) => onCell(x, !i)).join("")) +
    (loose.length ? '<details class="fold2"><summary>' + loose.length + (loose.length > 1 ? " more bounds apply" : " more bound applies") + " after a further choice</summary>" + loose.map((x) => onCell(x, false, true)).join("") + "</details>" : "") +
    section("Dead ends here", para(chips(list(c.tried).filter((i) => !list(c.aside).includes(i)))));
}
/** The two rungs in general words, with our reason where we place a published scheme. */
function placed(s) {
  const g = rungs(s), part = (role, k) => "<dt>" + cap(role) + "<b>" + g[k] + "</b></dt><dd>" + rich(list(D.rungs).find((r) => r.id === g[k])?.text ?? "Not stated") + list(s.reading).filter((r) => r.option === "a-" + g[k] && list(r.role).join().includes(role)).map((r) => "<small>" + Rich(r.note) + "</small>").join("") + "</dd>";
  return g ? '<dl class="rests">' + part("core", 0) + part("machinery", 1) + "</dl>" : "";
}
/** A cell of a table in security/, as printed there. */
const said = (o, k) => (o?.[k] == null || o[k] === "" ? "" : (o[k + "_html"] ?? rich(String(o[k]))).replace(/<a href="(?![a-z]+:|\.\.\/|#)/g, '<a href="' + (D.base ?? "../")).replace(/<a (href="[^"]*")>/g, '<a $1 target="_blank" rel="noopener">').replace(/<mi>([^<]{2,})</g, (g, t) => ([...t].length > 1 ? '<mi mathvariant="normal">' + t + "<" : g)).replace(/(^|[\s(])-(?=\d)/g, "$1−"));
const bold = (o, k) => { const t = cap(said(o, k)); return /^[^<:]{1,24}: /.test(t) ? t.replace(/^([^:]+): /, "<b>$1:</b> ") : String(o[k]).length <= 34 ? "<b>" + t + "</b>" : t; };
const terms = (o, ks) => '<dl class="sec">' + ks.map(([k, n, strong]) => (said(o, k) ? "<dt>" + n + "</dt><dd>" + (strong ? bold(o, k) : cap(said(o, k))) + "</dd>" : "")).join("") + "</dl>";
const head3 = (name, row, proof) => "<h3>" + name + (row?.link ? ' <span class="from">' + out(row.link, "the table") + (proof ? " · " + out(proof, "the proof") : "") + "</span>" : "") + "</h3>";
const howTo = (part, more = "") => { const k = D.security_key?.[part]; return k ? '<p class="foot key2">' + said(k, "text") + more + (k.link && part !== "main" ? " " + out(k.link, "More") : "") + "</p>" : ""; };
const plainName = (t) => String(t).toLowerCase().replace(/^(the|an?) /, "");
const rowOf = (s, x) => (x?.row && plainName(x.row) !== plainName(s.name) ? '<p class="foot row">Row: ' + said(x, "row") + "</p>" : "");
const PREMISE = { open: ", enforced by no step", choice: ", a choice of design", reading: ", a reading of the bound", streams: ", on streams", lean: ", paper against Lean", rung: ", on the rung" };
function marginRow(m, i, ms) {
  const [core, machinery] = said(m, "rungs").split("; "), count = said(m, "signatures") && said(m, "signatures") + (/[a-z]{3}/.test(m.signatures.replace(/\$[^$]*\$/g, "")) ? "" : " signatures");
  const more = [said(m, "setting").replace(/, (\d+)$/, ", $1 corrupt"), said(m, "corruption"), count, core && (machinery ? "core on rung " + core + ", machinery on " + machinery : "rungs " + core)].filter(Boolean).join("; ");
  const depth = /^[+−-]?\d/.test(m.quantum ?? "") ? ", depth 2<sup>40</sup> and 2<sup>64</sup>" : "";
  return '<div class="margin"><b>' + said(m, "gates").replace(/<\/?b>|\*\*/g, "") + "<small>" + (m.level ? "level, bits" : "bits") + "</small></b><p>" + (m.proof ? out(m.proof, cap(said(m, "row"))) : cap(said(m, "row"))) + "<small>" + more + "</small>" +
    [["counts", "A message counts once"], ["binds", m.level ? "Binds" : "Binds, and its loss"], ["next", "Next term"], ["quantum", "Quantum queries" + depth], ["online", "Online error"], ["plateau", "Plateau of the reduction's work"], ["fewer", "At 2<sup>40</sup> signatures"], ["restarts", "At 2<sup>10</sup> key generations"], ["stricter", "Stricter notion"], ["adaptive", "Adaptive corruption"], ["root", "Under a square-root rule"], ["evidence", "Evidence"]].map(([k, n]) => (said(m, k) ? "<small><u" + (list(D.words).filter((w) => n.toLowerCase().includes(w.word.toLowerCase())).map((w) => ' title="' + esc(plain(w.text)) + '"')[0] ?? "") + ">" + n + ":</u> " + said(m, k) + (k === "plateau" ? " (" + out("security/margins.md#the-work-of-the-reductions", "what it counts") + ")" : "") + "</small>" : "")).join("") +
    list(m.premises).map((x) => "<small" + (x.open ? ' class="unkept"' : "") + "><u>Premise" + (x.of ? " of " + said(x, "of") : "") + (PREMISE[x.open ? "open" : x.kind] ?? "") + ":</u> " + said(x, "premise") + "; " + [["gates", "in gates"], ["d40", "at depth 2<sup>40</sup>"], ["d64", "at depth 2<sup>64</sup>"]].filter(([k]) => /\d/.test(x[k] ?? "")).map(([k, n]) => said(x, k) + " " + n).join(", ") + (x.online && !/online error/.test(x.premise) ? ", online error " + said(x, "online") : "") + "</small>").join("") + (m.note && ms.findIndex((x) => x.note === m.note) === i ? '<small class="remark">' + said(m, "note") + "</small>" : "") + "</p></div>";
}
/** What each further reading of a margin changes, as security/margins.md defines it. */
function readings(ms) {
  const has = (k) => ms.some((m) => said(m, k)), over = ms.filter((m) => !m.level && /^\+/.test(m.gates) && /, (\d+\.[1-9]|[1-9]\d*\.\d)$/.test(m.binds ?? ""));
  const lines = [
    [ms.some((m) => /keys/.test(m.signatures ?? "")), "Count of keys", "short-lived keys are counted in keys, and each row names its count. The table of losses can take another count."],
    [over.length, "A positive margin beside a loss", "the problem that binds is priced above the " + STOCK + " bits of a stock key."],
    [has("fewer"), "2<sup>40</sup> signatures", "the same row with fewer signatures."],
    [has("restarts"), "2<sup>10</sup> key generations", "the row is for one, unless it names more. Here a corrupt party can start and abort that many, and each doubling costs one bit on the terms under the guess of the one that completes."],
    [has("stricter"), "Stricter notion", "a message counts at the point that the line names."],
    [has("adaptive"), "Adaptive corruption", "the adaptive form, with the changes of protocol that it needs."],
    [has("root"), "Square-root rule", "the advantage on a decision problem grows with the square root of the work. The figure compares the work at which each bound reaches 1, where each loss on a decision problem doubles. That is another measure, so it need not be twice the margin."]].filter((x) => x[0]);
  return lines.length ? '<dl class="readings">' + lines.map(([, a, b]) => "<dt>" + a + "</dt><dd>" + cap(b) + "</dd>").join("") + "</dl>" : "";
}
const lent = (n, ms = []) => (n ? '<p class="nomargin">' + (ms.some((m) => m.lent) ? "<b>This form has no row of its own.</b> The rows below are another form's. " : "") + cap(said(n, "text")) + (n.mark ? " <sup>" + said(n, "mark") + "</sup>" : "") + "</p>" : "");
/** Assumptions, loss and margin, from the tables of the security analyses. */
function security(s) {
  const x = s.security ?? {}, ms = list(x.margins), kind = ms.length && ms.every((m) => m.level) ? "levels" : "margins", general = "<h3>Assumptions <small>rung 1 is nearest to ML-DSA, and 4b farthest</small></h3>" + placed(s);
  if (!x.ladder && !x.loss && !ms.length && !x.main) return general + '<p class="foot norow">The tables of the ' + out("security/README.md", "security analyses") + " have no row for this form. Its " + (s.links?.proof ? out(s.links.proof, "proof") : out(s.links?.note ?? "README.md", "note")) + " says what it assumes.</p>" + lent(x.margins_note);
  const names = /M65|ST65|MS65/.test(JSON.stringify([x.ladder, x.loss])) && !/M65/.test(D.security_key?.ladder?.text) ? " M65, ST65 and MS65 are the MLWE, SelfTargetMSIS and MSIS instances of ML-DSA-65." : "", why = lent(x.margins_note, ms);
  const words = [], later = (t) => (t && words.push(t), "");   // what the columns mean is the same on each card, so it stands in one fold
  return (x.ladder ? head3("Assumptions", x.ladder, x.ladder.proof) + rowOf(s, x.ladder) + terms(x.ladder, [["core", "Core, rung", 1], ["machinery", "Machinery, rung", 1], ["corrupt", "Corrupt"], ["counts", "A message counts once"], ["hash", "Hash <i>H</i>"], ["other", "Other hashes"], ["evidence", "Evidence"]]) + later(howTo("ladder", " The hash <i>H</i> of FIPS 204 is plain, or unprogrammed, if the proof holds for each fixed function, programmed if it sets values, and inside if a circuit evaluates it.")) : general) +
    (x.loss ? head3("Loss", x.loss) + (x.loss.row !== x.ladder?.row ? rowOf(s, x.loss) : "") + terms(x.loss, [["pays", x.loss.changes ? "The bound" : "The bound pays", 1], ["core", "Core loss, bits", 1], ["count", "Count on the core"], ["machinery", "Largest factor on machinery, bits"], ["residual", "Residual term"], ["at", "Read at"], ["work", "Reduction's own work"]]) + (x.loss.changes ? '<p class="foot key2">The row adds to the bound of the design that it changes, and the linked section gives that bound.' + names + "</p>" : x.loss.pays ? '<p class="foot key2">The row is read for classical queries. <i>G</i> counts key generations and <i>U</i> offers of a piece.' + (/ladder-further/.test(x.loss.link) ? " Keys come from a dealer or an ideal step unless the row counts these or the proof says otherwise." : "") + " The notion and the residual term can be weaker than the parent design's." + names + "</p>" : later(howTo("loss"))) : "") +
    (ms.length ? head3(kind === "levels" ? "Level" : "Margin", ms[0]) + (x.loss ? later('<p class="foot relate">' + (kind === "levels" ? "Where the bound is a sum of terms, the level is about the price of the problem that binds, less the whole factor on it, counts included, at the row's own counts." : "Where the bound is a sum of terms, the margin is about the price of the problem that binds, less the whole factor on it, counts included, at the row's own counts, less the level of a stock key.") + (x.loss.pays ? "" : " The core loss above leaves the counts out. The residual term includes hash queries, and the online error does not.") + " " + out("security/margins.md#the-method", "The method") + "</p>") : "") + why + ms.map(marginRow).join("") + later(readings(ms) + howTo(kind, /online error/i.test(D.security_key?.[kind]?.text) ? "" : " It leaves out the online error, the terms that grow with runs alone, which can be a real attack." + (kind === "margins" ? " The next term is the nearest other term that a stock key does not have." : "")) + (kind === "margins" && ms.some((m) => m.level) ? howTo("levels") : "") + (ms.some((m) => m.premises || m.plateau) ? howTo("premises") : "")) : "") +
    (x.main ? head3(ms.length ? "In the overview" : "Margin", x.main) + rowOf(s, x.main) + terms(x.main, [["margin", "Margin, bits", 1], ["adaptive", "Adaptive corruption"], ["copy", "One copy or repeat at the bound gives"]]) + later(howTo("main")) : "") +
    (ms.length ? "" : (x.main ? "" : '<h3>Margin</h3><p class="foot norow">The tables of ' + out("security/margins.md", "margins") + " have no row for this form.</p>") + why) +
    (words.length ? '<details class="fold2 gloss"><summary>How to read these rows: rungs, loss, margin, premises</summary>' + words.join("") + "</details>" : "");
}
const STATED = { "bytes-later": "Bytes, a signature", "bytes-first": "Bytes, first signature", "bytes-online": "Bytes after the message", "rounds-online": "Rounds after the message", "cpu-party": "CPU time", "bytes-keygen": "Bytes, key generation", store: "Stored", "bytes-helper": "Bytes of a helper", "verify-bytes": "Verifier reads", "signatures-per-key": "Signatures for one key", "bytes-offline": "Bytes before the message", "rounds-offline": "Rounds before the message", "sig-bytes": "Signature", "pk-bytes": "Public key", wall: "Time", "verify-time": "Time to verify", accept: "Chance to accept", loss: "Bits lost" };
/** A row whose terms are printed and whose sum is ours, and a row that holds at any size, so that the size beside it would be ours. */
const addedUp = (r) => r.how === "computed" || /^[\d.]+ \+ [\d.]+ ms/.test(r.source ?? "");
const anySize = (r) => typeof r.t === "number" && typeof r.n === "number" && /any (T|N|size|group)|holds for up to/.test(r.source ?? "");
const unrepeated = (rows) => rows.filter((r, i) => !rows.some((x, k) => (anySize(r) ? k < i || !anySize(x) : false) && x !== r && x.what === r.what && x.value === r.value && x.form === r.form && x.level === r.level && x.reported_by === r.reported_by));
/** What the authors themselves print, at their own sizes. */
function paper(s) {
  const rows = unrepeated(list(s.stated).filter((r) => STATED[r.what] && typeof r.value === "number" && !addedUp(r) && !/FIPS 204/.test(r.source ?? ""))).sort((a, b) => +!a.main - +!b.main || Object.keys(STATED).indexOf(a.what) - Object.keys(STATED).indexOf(b.what));
  const row = (r) => "<tr><td>" + STATED[r.what] + "<small>" + [r.reported_by, !anySize(r) && at(r), r.level, r.form, r.source].filter(Boolean).map(rich).join("; ") + "</small><td>" + showCost(r), others = rows.filter((r) => r.reported_by);
  for (const r of others) rows.splice(rows.indexOf(r), 1);
  return list(s.citation).slice(0, 2).map((c) => '<p class="cite">' + esc(c.authors) + ". <i>" + rich(c.title) + "</i>. " + esc([c.venue, String(c.venue).includes(c.year) ? "" : c.year].filter(Boolean).join(", ")) + ".</p>").join("") + links(s.links) +
        (rows.length ? '<h3>The authors state</h3><table class="costs stated">' + rows.slice(0, 6).map(row).join("") + "</table>" + (rows.length > 6 ? '<details class="fold2"><summary>' + (rows.length - 6) + ' more figures</summary><table class="costs stated">' + rows.slice(6).map(row).join("") + "</table></details>" : "") : "") +
    (others.length ? '<h3>Others report</h3><table class="costs stated">' + others.map(row).join("") + "</table>" : "");
}
/** Our arithmetic on the authors' tables, with its terms. */
function sums(s) {
  const rows = list(s.stated).filter((r) => STATED[r.what] && typeof r.value === "number" && addedUp(r)).sort((a, b) => +!a.main - +!b.main || +(a.what !== "bytes-later") - +(b.what !== "bytes-later"));
  const row = (r) => "<tr><td>" + STATED[r.what] + "<small>" + [at(r), r.level, r.form, r.source].filter(Boolean).map(rich).join("; ") + "</small><td>" + showCost(r);
  return !rows.length ? "" : '<details class="fold2"' + (rows.length < 4 ? " open" : "") + "><summary>Our sums, with their terms (" + rows.length + ')</summary><table class="costs stated">' + rows.map(row).join("") + "</table></details>";
}
function builds(s) {
  const row = (c) => '<p class="esc"><a href="' + esc(href(c.link)) + '" target="_blank" rel="noopener">' + rich(c.name) + "</a> (" + esc(c.cite ?? "") + ")" + (c.note ? ": " + rich(c.note) : "") + "</p>", cs = list(s.credits);
  return !cs.length ? "" : "<h3>Builds on, or stands beside</h3>" + cs.slice(0, 5).map(row).join("") + (cs.length > 5 ? '<details class="fold2"><summary>' + (cs.length - 5) + " more</summary>" + cs.slice(5).map(row).join("") + "</details>" : "");
}
/** The prices of a scheme: those of its cells' entries, then its other rows of bytes, at any size. */
function pricesOf(s, cells) {
  const lines = [];
  for (const c of cells) for (const e of list(c.entries)) { if (e.scheme !== s.id || e.bytes == null) continue;
    const had = lines.find((l) => l.value === e.bytes && l.t === e.t && l.n === e.n && l.f === e.f && l.tag === (e.long ?? e.tag));
    if (had) had.cells.push(c); else lines.push({ ...e, value: e.bytes, tag: e.long ?? e.tag, mini: e.tag, pair: e.rung, cells: [c] }); }
  for (const c of list(s.costs)) if (["bytes-later", "verify-bytes"].includes(c.what) && typeof c.value === "number" && (c.what === "bytes-later" || !list(s.costs).some((y) => /^bytes/.test(y.what) && y.t === c.t && y.n === c.n)) && !lines.some((l) => l.t === c.t && l.n === c.n && (Math.abs(l.value / c.value - 1) < 0.02 || (l.what === "verify-bytes" && c.what === "bytes-later"))))
    lines.push({ ...c, setting: at(c) || "any size", cells: [] });
  return lines;
}
/** Another measure at the size of a price. A second form at that size takes only the rows that carry its tag. */
function besides(s, what, l) {
  const sized = (w) => list(s.costs).filter((c) => c.what === w && c.t === l.t && c.n === l.n && (c.when === l.when || w === "verify-bytes")), mains = sized("bytes-later").filter((c) => !c.other);
  const second = what !== "verify-bytes" && l.what === "bytes-later" && (l.other || (mains.length > 0 && !mains.some((c) => Math.abs(c.value / l.value - 1) < 0.02)));
  return (sized(what).find((c) => c.tag && (c.tag === l.tag || c.tag === l.mini)) ?? (second ? undefined : sized(what).find((c) => (c.f ?? l.f) === l.f && !c.other) ?? sized(what)[0]))?.value;
}
const howMarked = (s, l) => " <sup>" + esc(whose(s, l) || (l.how === "cited" ? (own(s) ? "cited" : "as published") : (l.how ?? "") + (l.scaled ? ", scaled" : ""))) + "</sup>";
const setIn = (s, l) => { const k = l.rounds ?? besides(s, "rounds-online", l); return [l.passive ? "passive" : l.f != null && (l.n || l.t) ? bearing(l) : "", k != null && rounds(k) + (counted(s, k) && !whose(s, l).startsWith("our") ? " (our count)" : "")]; };
const listed = (s) => list(s.attrs?.verifier).some((v) => v === "v-list" || v === "v-proof");
function prices(s, lines) {
  const title = lines.every((l) => l.what === "verify-bytes") ? "Price for the verifier" : lines.some((l) => l.what === "verify-bytes") ? "Prices" : "Price for one signer", B2 = MEASURES["bytes-later"].show;
  return !lines.length ? "" : "<h3>" + (s.kind === "published" ? "Our reading: " + title.toLowerCase() + " <small>often our arithmetic on the authors' tables</small>" : title) + "</h3>" + lines.map((l) => {
    const read = l.what === "verify-bytes", reads = !read && (l.reads ?? besides(s, "verify-bytes", l)), sends = read && besides(s, "bytes-later", l), life = l.life ?? besides(s, "signatures-per-key", l);
    return '<div class="price"><b>' + inBytes(l) + "<small>" + ({ "verify-bytes": "read", "bytes-online": "online part" }[l.what] ?? "sent") + "</small></b><p>" + cap([commas(l.setting ?? ""), ...setIn(s, l)].filter(Boolean).join(", ")) + howMarked(s, l) + "<small>" +
      [lacking(l).replace(">s", ">S"), l.tag && cap(tagged({ tag: l.tag })), ...extras(s, l), sends && "A signer sends " + B2(sends), reads && reads !== 3309 && "The verifier reads " + B2(reads), life && showCost({ what: "signatures-per-key", value: life }) + (/attempts a key/.test(l.tag ?? "") ? " attempts" : " signatures") + " for one key"].filter(Boolean).join(". ") + "</small>" + l.cells.map(place2).join("") + "</p></div>"; }).join("") +
    (listed(s) ? "" : '<p class="foot">Bytes are for one signature, and rounds come after the message. Both are means over failed attempts.</p>');
}
/** The price that opens a card: the design's own row at the size of the sentence, else the first that a tile prints. */
function lede(s, lines) {
  const z = size(), main = price(s, listed(s) ? "verify-bytes" : "bytes-later", z, false, 0, true), here = lines.filter((x) => x.t === z[0] && x.n === z[1]);
  const l = here.find((x) => main && alike(x.value, main.value)) ?? (listed(s) ? (main?.t ? { ...main, setting: at(main) } : lines.find((x) => x.what === "verify-bytes")) : null) ?? here.find((x) => x.cells.length) ?? here[0] ?? lines.find((x) => own(s) && x.t === z[0]) ?? lines.find((x) => !/^enclave/.test(x.tag ?? "")) ?? lines[0];
  if (!l) return { html: '<p class="lede"><b>No price of its own</b></p>' };
  const more = new Set([l, ...lines].map((x) => x.value)).size - 1, tag = (l.mini ?? l.tag ?? "").replace(/^(our sum|estimated|measured|computed)(; |$)/, (g, w) => (w === l.how || whose(s, l).includes(w) ? "" : g)).replace(l.scaled ? /^scaled; / : /^$/, ""), level = own(s) || /ML-DSA-\d/.test(tag) ? "" : String(offLevel(s, l) || "");
  return { l, html: '<p class="lede"><b>' + inBytes(l) + "</b> " + [({ "verify-bytes": "read", "bytes-online": "sent after the message" }[l.what] ?? "sent") + (l.setting ? (/^\d|^[TN] =/.test(l.setting) ? " at " : ", ") + esc(commas(l.setting)) : ""), ...setIn(s, l)].filter(Boolean).join(", ") + howMarked(s, l) +
    "<small>" + cap([lacking(l, tag).replace(">s", ">S"), level !== "true" && !tag.includes(level) && level, tag && tagged({ tag }), ...extras(s, l, true).filter(unsaid(tag)), more && more + (more > 1 ? " more prices" : " more price") + " below"].filter(Boolean).join("; ")) + "</small></p>" };
}
/** Security in four lines: what the proof assumes, the margin, what the margin takes for granted, and the evidence. The tables follow. */
function brief(s, l) {
  const g = rungs(s, l), far = (k) => (RUNG[k] ? " (" + RUNG[k].replace("same, other", "ML-DSA's problems at other") + ")" : ""), m = atSize(l, () => margin(s)), ms = list(s.security?.margins), row = m?.row ?? ms.find((x) => x.level && !x.lent), kin = !row && ms.find((x) => x.lent && figured(x.gates));
  const DEPTH = { gates: " bits", d40: " at depth 2<sup>40</sup>", d64: " at depth 2<sup>64</sup>" }, fall = (p) => ["gates", "d64", "d40"].filter((k) => / to /.test(p[k] ?? "")).map((k) => ({ k, by: p[k].split(" to ").map(num).reduce((a, b) => a - b), say: p[k] + DEPTH[k] }))[0];
  const worst = (ps) => ps.map(fall).filter((x) => x?.by > 0).sort((a, b) => +(a.k !== "gates") - +(b.k !== "gates") || b.by - a.by)[0], slip = Math.min(...[...String(row?.online ?? "").matchAll(/2\^\{-(\d+)/g)].map((x) => +x[1]));
  const reading = !row ? (m ? esc(m.say) : kin ? "no row of its own; a related form has " + (kin.level ? "level " : "") + esc(kin.gates) + " bits at " + esc(sized(kin)) : "no row in the tables")
    : [(row.level ? "level " + esc(row.gates) + " of " + STOCK + " bits at " + esc(sized(row)) : esc(m.say + elsewise(m, l).replace(/^(.+), (.+)$/, ", at $1 with $2"))) + (m?.reading ? ", under " + m.reading + " corruption" : "") + (m?.dealt ? ", on a dealt key" : ""),
      figured(row.quantum) ? (row.level ? "levels " : "") + esc(row.quantum.replace(", ", " and ")) + " for quantum queries at depths 2<sup>40</sup> and 2<sup>64</sup>" + (m?.turned ? ", in the static row" : "") : row.quantum && "quantum queries: " + said(row, "quantum"), row.plateau && "plateau " + said(row, "plateau").split("; ")[0], slip < 100 && "online error " + said(row, "online")].filter(Boolean).join("; ");
  const ps = list(row?.premises), open = ps.filter((p) => p.open), aes = ps.filter((p) => p.kind === "streams"), rest = ps.length - open.length - aes.length;
  const takes = [open.length && (open.length > 1 ? open.length + " premises" : "a premise") + " that no step enforces" + (worst(open) ? " (level " + worst(open).say + " without " + (open.length > 1 ? "the largest" : "it") + ")" : ""),
    aes.length && "streams from KMAC (on AES, " + [worst(aes) && "level " + worst(aes).say, said(aes[0], "online") && "online error " + said(aes[0], "online")].filter(Boolean).join(", ") + ")", rest && (ps.length > rest ? rest + " more" : rest > 1 ? rest + " premises" : "one premise") + ", below"].filter(Boolean).join("; ");
  return '<dl class="three">' + [["Assumes", g && "core on rung " + g[0] + far(g[0]) + (g[1] === "–" ? "" : ", machinery on rung " + g[1] + (g[1] === g[0] ? "" : far(g[1])))], ["Margin", reading], ["Takes", takes], ["Evidence", rich(s.mark_note ?? MARKS[s.evidence] ?? s.evidence)]].filter((x) => x[1]).map(([a, b]) => "<dt>" + a + "</dt><dd>" + cap(b) + "</dd>").join("") + "</dl>";
}
function schemeCard(s) {
  const kin = D.schemes.filter((x) => x.parent === s.id), cells = D.cells.filter((c) => [c.schemes, c.tried, c.aside].some((x) => list(x).includes(s.id))), lines = pricesOf(s, cells), main = own(s) && !idea(s);
  const unpriced = cells.filter((c) => !lines.some((l) => l.cells.includes(c))), given = [s.must, s.cond].filter((x, i, a) => x && !(i === 0 && x.split(/[ ,;]+/).filter((w) => w.length > 2 && !a[1]?.includes(w)).length < 2 && a[1]));   // a condition that the longer one repeats is left out
  const top = !briefCard(s) && (main || lines.length) && lede(s, lines), para = (k, t) => (t ? "<p><u>" + k + "</u> " + t + "</p>" : "");   // the price and the catch follow the line
  const cond = para("Condition", given.map(rich).join("; ")) + para("Further", s.further && rich(s.further)) + para("Options", s.options && rich(s.options)), catches = s.catch ? '<p class="catch"><u>' + (s.kind === "dead" ? "The obstacle" : "The catch") + "</u> " + rich(s.catch) + "</p>" : "";
  const facts = D.attrs.filter((a) => !["rung", "evidence"].includes(a.id)).sort((a, b) => +!!a.means - +!!b.means).filter((a) => list(s.attrs?.[a.id]).length), aims = idea(s) || (lines.length && lines.every((l) => l.short));
  const kind = s.kind === "dead" ? "An idea that meets an obstacle" : idea(s) ? "An idea" : { ours: s.folklore ? "Folklore" : lines.length && lines.every((l) => l.short) ? "Our design, short of the goal" : "Our design", published: "Published scheme", classical: "Pre-quantum yardstick" }[s.kind];
  return '<p class="kind ' + tone(s) + '">' + icon(s) + "<span>" + kind + "</span>" + (main ? "<sup>" + esc(MARKS[s.evidence] ?? s.evidence) + "</sup>" : "") + "</p><h2>" + esc(cap(s.name)) + '</h2><p class="line">' + rich(s.line) + "</p>" + (top ? top.html + catches + (main ? brief(s, top.l) : "") + cond : "") +
    (S.has(s.pricing_of) ? para("The method", chip(S.get(s.pricing_of))) : "") + (s.citation ? paper(s) + (s.our_reading ? "<h3>Our reading</h3><p>" + rich(s.our_reading) + "</p>" : "") + sums(s) : "") +
    (top ? "" : catches + cond) + (s.citation ? "" : links(s.links)) + prices(s, lines) +
    (idea(s) ? "" : main ? security(s) : rungs(s) ? "<h3>Our reading: its rungs <small>rung 1 is nearest to ML-DSA, and 4b farthest</small></h3>" + placed(s) + (!briefCard(s) && rungs(s).includes("4b") ? '<p class="foot rule">' + RULE + "</p>" : "") : "") + builds(s) +
    (facts.length ? "<h3>" + (s.kind === "published" ? "Our reading: where we file it" : idea(s) ? "Where it aims" : "Where it is filed") + '</h3><dl class="facts">' + facts.map((a) => "<dt>" + esc(cap(a.name)) + "</dt><dd>" + s.attrs[a.id].map((o) => (a.id === "verifier" && s.verifier_note ? rich(s.verifier_note) : rich(a.options.find((x) => x.id === o)?.name ?? o) + (o === "l-unbounded" && aims && !idea(s) ? ", as its aim" : "") + list(s.reading).filter((r) => r.option === o).map((r) => "<small>" + rich(r.note) + "</small>").join(""))).join(" or ") + "</dd>").join("") + "</dl>" +
      (main && D.axes_note && facts.some((a) => ["adapt", "failure", "keygen"].includes(a.id)) ? '<p class="foot covers">' + rich(D.axes_note.text) + " " + out(D.axes_note.link, "What each proof covers") + "</p>" : "") : "") +
    (list(s.escapes).some((e) => B.has(e.bound)) ? "<h3>How it meets the bounds</h3>" + s.escapes.filter((e) => B.has(e.bound)).map((e) => '<p class="esc">' + wall(B.get(e.bound)) + "<u>" + (e.by === "price" ? "pays" : "goes round") + "</u> " + rich(e.note) + "</p>").join("") : "") +
    (cells.length ? "<h3>On the map</h3>" + stamp((c) => (cells.includes(c) ? "all" : lenders(c).includes(s.id) ? "part" : ""), true) + unpriced.map((c) => '<p class="esc">' + place2(c) + "</p>").join("") : "") + (S.has(s.parent) ? "<h3>" + (idea(s) ? "Grows from" : "A form of") + "</h3><p>" + chip(S.get(s.parent)) + "</p>" : "") +
    [["Its forms", kin.filter((x) => !idea(x))], ["Ideas around it", kin.filter((x) => idea(x) && own(x))], ["Dead ends around it", kin.filter((x) => x.kind === "dead")]].map(([h, xs]) => (xs.length ? "<h3>" + h + "</h3>" + few(xs, 8) : "")).join("");
}
function boundCard(b) {
  const cells = D.cells.filter((c) => list(c.bounds).some((x) => x.id === b.id));
  return '<p class="kind">' + esc(cap(boundSort(b))) + (b.published ? ", published" + (b.cite ? " (" + esc(b.cite) + ")" : "") : "") + (b.mark ? "<sup>" + esc(MARKS[b.mark] ?? b.mark) + "</sup>" : "") + "</p><h2>" + Rich(b.name) + '</h2><p class="line">' + rich(b.line) + "</p>" + (b.price ? "<p><u>Price</u> " + rich(b.price) + "</p>" : "") + (b.under ? "<p><u>Holds if</u> " + rich(b.under) + "</p>" : "") + (b.limit ? '<p class="limit"><u>Reach of the mark</u> ' + (HTML.get(b.limit) ?? esc(plain(b.limit)).replace(/\^(-?)([\w.]*\w)/g, (_, m, x) => "<sup>" + (m && "−") + x + "</sup>").replace(/_(\w+)/g, "<sub>$1</sub>")) + "</p>" : "") + links(b.links) + builds(b) +
    (list(b.doors).length ? "<h3>Ways round</h3><ul>" + list(b.doors).map((d) => "<li>" + Rich(d) + "</li>").join("") + "</ul>" : "") + list(b.also).map((x) => "<h3>A second form: " + esc(x.force) + "</h3><p>" + [x.price && "<u>Price</u> " + rich(x.price), x.under && "<u>Holds if</u> " + rich(x.under), list(x.doors).length && "<u>Ways round</u> " + list(x.doors).map(rich).join("; ")].filter(Boolean).join("</p><p>") + "</p>").join("") +
    (cells.length ? "<h3>Where it stands <small>dark: the whole cell; middle: after a further choice; pale: not reached</small></h3>" + stamp(reach(b), true) : "") +
    ["door", "price"].map((by) => { const xs = D.schemes.filter((s) => s.kind !== "dead" && list(s.escapes).some((e) => e.bound === b.id && e.by === by)).sort((x, y) => +idea(x) - +idea(y) || +own(x) - +own(y) || (x.lead ?? 3) - (y.lead ?? 3));
      return xs.length ? "<h3>" + (by === "door" ? "Schemes that go round it" : "Schemes that pay the price") + "</h3>" + xs.slice(0, 18).map((s) => '<p class="esc">' + chip(s, short(s)) + rich(s.escapes.find((e) => e.bound === b.id && e.by === by).note) + "</p>").join("") : ""; }).join("");
}
const questionCard = (q) => '<p class="kind">A question of the map</p><h2>' + rich(q.text) + '</h2><dl class="path">' + q.options.map((o) => "<dd>" + Rich(o.name) + "</dd><dt>" + rich(o.gloss) + "</dt>").join("") + "</dl>" + (q.why ? "<h3>How the answers divide the space</h3><p>" + rich(q.why) + "</p>" : "");
/** The marks of the page. The words of the subject stand in the data. */
const SIGNS = [["Hollow", "a ring marks published work."], ["Pale", "an idea, or a cell that ideas hold."], ["Σ, our sum", "a price that we added up from the authors' tables."], ["−66", "beside a design, its margin: the proof promises this many bits less than one stock ML-DSA-65 key has (estimated). Tiles print it from 5 bits on, in brackets where the row is a related form's."], ["*", "after a margin: its row has premises, a plateau, an online error or a dealt key, or is static where adaptive corruption is asked. The card names them."], ["†", "a condition or another setting stands on the card."], ["≈", "dominated by an estimate."], ["Beaten by, carried by", "the design that dominates a cell, and the design of another cell that serves it. Narrow tiles print “by” and “via”."], ["+4", "after a scheme, four more stand in the cell; after a bound, four more reach it."], ["Dots", "the prices of the other schemes in the cell."], ["Online", "the part that follows the message."], ["Stored", "the files that a party keeps. Any ready batch or pool in memory comes on top."], ["FROST's corner", "many signers, one long-term key, all but one corrupt, nobody to help, in kilobytes and milliseconds."], ["Numbers in rings", "questions: hollow for the reader's, filled for the designer's."]];
function guideCard() {
  const qs = (side) => D.questions.filter((q) => q.side === side).map((q) => '<button class="link" data-c="question:' + q.id + '">' + number(q.id) + rich(q.text) + "</button>").join("<br>"), words = (xs) => '<dl class="words">' + xs.map(([a, b]) => "<dt>" + a + "</dt><dd>" + b + "</dd>").join("") + "</dl>";
  return '<p class="kind">How to read the map</p><p class="line">' + rich(D.thesis) + '</p><ol class="guide"><li><b>You bring some answers.</b> Each question splits the space, and its answers are meant to cover every case.<p>' + qs("reader") + "</p></li><li><b>The designer gives the others.</b><p>" + qs("designer") + "</p><p>" + rich(D.not_asked) +
    "</p></li><li><b>A tile is a verdict.</b> A coloured tile holds one of our main designs, and a grey one published work alone. A cell that holds both counts under “both”. A pale tile is held by ideas, which we offer by name and with no price. A design that covers fewer attempts than its cell asks, or whose key restarts or its own records can end, is short of the goal and is never marked as best. A carried cell is served by a design from another cell, and a dominated cell names the design that does better in bytes and rung. Hatching marks a bar, by an attack or for key-free proofs, a dashed edge an open problem, and a dotted corner a lower bound on the price. The hue tells where the rejection test runs.<p>" +
    hues() + "</p></li><li><b>Price and rungs.</b> The bar ends at the scheme's price, on a scale of powers of ten. Bytes are what the busiest signer sends for one signature, with preprocessing spread evenly across a full batch and with no party cheating. Where each signer signs alone, the price is what the verifier reads. Grey type marks a price at another size or level. " + LEAD + " The badge gives the more distant of two rungs, core and machinery. " + RULE + ' See the <button class="link" data-v="ladder">ladder</button>.</li><li><b>Published work.</b> ' + AS_PUBLISHED + '</li><li id="rule1"><b>First place in the answer.</b> ' + Need.rule + "</li><li><b>State a need</b> in the sentence on top, and the tiles show what is left, and why the others drop out.</li><li><b>Where a design is filed.</b> " + rich(D.ties) + "</li></ol><h3>Marks</h3>" + words(SIGNS) + "<h3>Words</h3>" + words(D.words.map((w) => [Rich(w.word), rich(w.text)])) + links({ note: "README.md" }).replace(">Page<", ">The note<");
}
const HUES = [["short", "skips the test"], ["rime", "each signer tests alone"], ["moulin", "tests in MPC"], ["graupel", "tests under encryption"], ["gyre", "opens the test"], ["list", "stock signers"]];
const hues = () => HUES.map(([f, t]) => '<span class="chip ours t-' + TONE[f] + '">' + icon({ kind: "ours", tone: f }) + t + "</span>").join("");
/** The answer to the need. The last stop of a first visit closes the walk. */
const answer = () => '<div id="answer">' + Need.answer() + (st.only === "open" ? '<div class="answer closing"><button class="next" data-n="stop" data-to="0">Back to the whole map</button><p class="foot">Or state a need in the sentence on top, or read ' + out("tour.md", "the tour") + ".</p></div>" : "") + "</div>";
function drawCard() {
  const [k, id] = (st.c || "").split(":"), x = k === "guide" || { cell: C, scheme: S, bound: B, question: Q }[k]?.get(id), box = $("#card");
  document.body.classList.toggle("with-card", !!x);
  box.innerHTML = x ? '<button class="close" data-c="" aria-label="Back to the answer">×</button>' + { cell: cellCard, scheme: schemeCard, bound: boundCard, question: questionCard, guide: guideCard }[k](x) : innerWidth > 760 ? answer() : "";
  const rest = innerWidth <= 760 && !filtered() && !st.only;   // on a phone with no need stated, the map follows the thesis
  $("#first").innerHTML = innerWidth > 760 ? "" : rest ? '<div class="answer"><p class="thesis">' + rich(D.thesis) + '</p><button class="next first" data-n="stop" data-to="1">Start with FROST’s promise</button></div>' : answer();
  if (box.dataset.of !== st.c) box.scrollTop = 0;
  box.dataset.of = st.c || "";
}

const VIEWS = { atlas: ["Map", drawAtlas], frontier: ["Frontiers", drawFrontier], ladder: ["Ladder", drawLadder], walls: ["Bounds", drawWalls] };
const select = (key, now, opts, label) => '<select data-k="' + key + '" aria-label="' + label + '">' + opts.map(([v, n]) => '<option value="' + v + '"' + (v === now ? " selected" : "") + ">" + n + "</option>").join("") + "</select>";
/** What the price measures; the sentence holds the rest. */
const controls = (v) => (v === "frontier" ? "<label>Against " + select("x", st.x || "", [["", "rounds"], ["rung", "rung"]], "Level axis") + "</label>"
  : "<label>Price in " + select("y", st.y || "", [["", "bytes sent"], ["bytes-online", "bytes after the message"], ["rounds-online", "rounds"], ["verify-bytes", "bytes verified"]], "Price") + "</label>");

function draw() {
  found = new WeakMap();
  readState();
  const focus = document.activeElement?.closest?.("#view [data-c]")?.dataset.c;
  const v = VIEWS[st.v] ? st.v : "atlas", box = $("#view"), keep = box.dataset.v === v ? [box.scrollLeft, box.scrollTop] : [0, 0];
  $("#views").innerHTML = Object.entries(VIEWS).map(([k, [n]]) => '<button data-v="' + k + '" aria-current="' + (k === v) + '">' + n + "</button>").join("");
  $("#need").innerHTML = Need.sentence();
  document.body.classList.toggle("rail", v === "atlas" && st.d !== "1" && innerWidth > 760); box.onscroll = null;
  drawCard(); VIEWS[v][1](box); box.dataset.v = v; box.scrollTo(keep[0], v === "atlas" && box.dataset.go !== "" ? +box.dataset.go : keep[1]);
  if ($("#after") && !$("#answer")) { $("#after").innerHTML = '<div id="answer">' + Need.answer() + "</div>"; $("#after .thesis")?.remove(); $("#after .next.first")?.remove(); }
  if (focus) $('[data-c="' + focus + '"]', box)?.focus({ preventScroll: true });
  $(".tile.lit", box)?.scrollIntoView({ block: "nearest", inline: "nearest" });
}
document.addEventListener("click", (e) => {
  const t = e.target.closest("[data-c],[data-v],[data-only],[data-r],[data-all],[data-fix],[data-open],[data-dense]");
  if (!t || t.id === "view") return;
  const d = t.dataset;
  if ("c" in d) { $("#find").value = ""; $("#hits").innerHTML = ""; go({ c: d.c === st.c && !d.at ? "" : d.c }); if (d.at) setTimeout(() => $("#rule1")?.scrollIntoView({ block: "start" })); }
  else if (d.v) go({ v: d.v === "atlas" ? "" : d.v });
  else if (d.only) go({ only: st.only === d.only ? "" : d.only }, false);
  else if (d.r) go({ r: d.r === "*" ? "" : d.r });
  else if ("dense" in d) go({ d: d.dense }, false);
  else if ("open" in d) go({ open: d.open }, false);
  else if ("fix" in d) go({ fix: d.fix }, false);
  else if ("all" in d) go({ all: d.all }, false);
});
document.addEventListener("click", (e) => { if (innerWidth <= 760 && /^(stop|door)$/.test(e.target.closest?.("button[data-n]")?.dataset.n)) scrollTo(0, $("#need").offsetTop); });   // on a phone a step leads to its answer
document.addEventListener("change", (e) => { const d = e.target.dataset; if (d.k) go({ [d.k]: e.target.value }, false); });
document.addEventListener("pointerover", (e) => {   // a scheme under the pointer lights its tiles
  const id = e.target.closest?.("[data-s]")?.dataset.s;
  document.querySelectorAll(".tile.near").forEach((t) => t.classList.remove("near"));
  if (id) document.querySelectorAll('.tile[data-has*=" ' + id + ' "]').forEach((t) => t.classList.add("near"));
});
document.addEventListener("keydown", (e) => {
  if (e.key === "Escape" && st.c) go({ c: "" });
  else if (e.key === "/" && e.target.tagName !== "INPUT") { e.preventDefault(); $("#find").focus(); }
  else if (/^Arrow/.test(e.key) && e.target.matches(".atlas .tile")) {   // arrows walk from tile to tile
    const a = e.target.getBoundingClientRect(), [dx, dy] = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] }[e.key];
    const far = (b) => { const x = b.left - a.left, y = b.top - a.top; return x * dx + y * dy > 4 ? Math.abs(x) * (dx ? 1 : 9) + Math.abs(y) * (dy ? 1 : 9) : Infinity; };
    const next = [...document.querySelectorAll(".atlas button.tile")].map((t) => [far(t.getBoundingClientRect()), t]).sort((p, q) => p[0] - q[0])[0];
    if (next[0] < Infinity) { e.preventDefault(); next[1].focus(); }
  }
  else if (e.key === "Enter" && e.target.id === "find") $("#hits button")?.click();
  else if (e.key === "Enter" && e.target.getAttribute("role") === "button") e.target.dispatchEvent(new MouseEvent("click", { bubbles: true }));
});
const PRINTED = new Map(D.schemes.map((s) => [s.id, [Need.name(s)]]));
for (const s of D.schemes) for (const c of list(s.citation)) { const k = String(c.authors).split(/, | and /).map((a) => a[0]).join(""); if (k.length > 2 && k.length < 6) PRINTED.get(s.id).push(k, k + String(c.year).slice(-2)); }   // EKT, KRT24
for (const c of D.cells) for (const e of list(c.entries)) PRINTED.get(e.scheme)?.push(e.full, e.as, [e.name, e.qual].filter(Boolean).join(" "));
$("#find").addEventListener("input", (e) => {
  const raw = e.target.value.trim().toLowerCase(), t = { dkg: "key generation" }[raw] ?? raw;
  const score = (x) => { const names = [x.name, x.short, ...(PRINTED.get(x.id) ?? [])].filter(Boolean).map((n) => n.toLowerCase()), more = [x.line, x.cite, ...list(x.citation).flatMap((c) => [c.authors, c.title, c.venue])].join(" ").toLowerCase();
    return names.includes(t) ? 0 : names.some((n) => n.startsWith(t)) ? 1 : names.some((n) => n.includes(t)) ? 2 : more.includes(t) ? 3 : 9; };
  const rank = (h) => h.s / 2 + (h.x.lead ?? 2) / 2 + +idea(h.x) - +(h.k !== "scheme" || h.x.kind === "classical" || list(h.x.cells).length > 0);
  const hits = t ? [...D.schemes.map((x) => ["scheme", x]), ...D.bounds.map((x) => ["bound", x])].map(([k, x]) => ({ k, x, s: score(x) })).filter((h) => h.s < 9).sort((a, b) => rank(a) - rank(b)) : [], most = e.detail === "all" ? hits.length : 14;
  $("#hits").innerHTML = hits.slice(0, most).map(({ k, x }) => '<button data-c="' + k + ":" + x.id + '">' + (k === "scheme" ? icon(x) : '<i class="v barred"><i></i></i>') + "<b>" + Rich(x.name) + (x.cite ? " <small>" + esc(x.cite) + "</small>" : idea(x) ? " <small>" + (x.kind === "dead" ? "meets an obstacle" : "an idea") + "</small>" : "") + "</b></button>").join("") + (hits.length > most ? '<button class="rest">+' + (hits.length - most) + " more</button>" : "") || (t ? "<p>Nothing matches.</p>" : "");
});
$("#hits").addEventListener("click", (e) => { if (e.target.matches(".rest")) $("#find").dispatchEvent(new CustomEvent("input", { detail: "all" })); });
/** A new size of the window draws the page again, and what the reader opened stays open. */
let drawnAt = innerWidth;
function redraw() { const rows = [...document.querySelectorAll(".ranks .mgn:not([hidden])")].map((x) => x.closest("[data-s]").dataset.s), [folds, shut] = ["details[open]", "details:not([open])"].map((q) => [...document.querySelectorAll(q + " > summary")].map((x) => x.textContent));
  const top = $("#view").scrollTop, side = $("#card").scrollTop, page = scrollY, same = drawnAt === innerWidth, pans = [...document.querySelectorAll("[data-panel] .pan")].map((x) => [x.closest("[data-panel]").dataset.panel, x.scrollLeft]);   // a change of height alone keeps the reader's place
  drawnAt = innerWidth; draw();
  for (const i of rows) document.querySelector('.ranks [data-s="' + i + '"] .unfold[aria-expanded="false"]')?.click();
  for (const x of document.querySelectorAll("details > summary")) if (folds.includes(x.textContent)) x.parentNode.open = true; else if (shut.includes(x.textContent)) x.parentNode.open = false;
  if (same || !$("#view .tile.lit")) $("#view").scrollTop = top;
  $("#card").scrollTop = side; if (same) { scrollTo(scrollX, page); for (const x of document.querySelectorAll("[data-panel] .pan")) x.scrollLeft = pans.find(([k]) => k === x.closest("[data-panel]").dataset.panel)?.[1] ?? 0; } }
let timer; addEventListener("resize", () => { clearTimeout(timer); timer = setTimeout(redraw, 120); });
addEventListener("popstate", draw); addEventListener("hashchange", draw);
draw();
