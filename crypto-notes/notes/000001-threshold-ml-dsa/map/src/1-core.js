// Data, state and small parts that all views share.
/** The page holds its data packed (build.py): keys and repeated texts stand once, in tables. */
const D = ((p) => { if (!p.packed) return p; const texts = p.texts.split("\n\u0001"), open = (x) => (typeof x === "string" ? (x[0] === "~" ? texts[parseInt(x.slice(1), 36)] : x) : Array.isArray(x) ? x.map(open) : x && typeof x === "object" ? Object.fromEntries(Object.entries(x).map(([k, v]) => [k[0] === "~" ? p.keys[parseInt(k.slice(1), 36)] : k, open(v)])) : x); return open(p.packed); })(JSON.parse(document.getElementById("data").textContent));
{ const same = new Set(["note", "evidence", "pays", "corrupt", "machinery", "core", "premise", "adaptive", "counts", "proof"]), go = (x) => { if (Array.isArray(x)) x.forEach(go); else if (x && typeof x === "object") for (const k of Object.keys(x)) { if (same.has(k) && typeof x[k] === "number") x[k] = D.shared[x[k]]; go(x[k]); } };   // texts and bounds that several places share are written once
  if (D.shared) { for (const s of D.schemes) { go(s.security); go(s.credits); } for (const b of D.bounds) go(b.credits); for (const c of D.cells) if (c.bounds) c.bounds = c.bounds.map((b) => (typeof b === "number" ? structuredClone(D.covers[b]) : b)); } }
for (const x of [...D.schemes, ...D.bounds]) x.credits?.forEach((c, i) => { if (!c.name && D.works?.[c.id]) x.credits[i] = { id: c.id, ...D.works[c.id], ...c }; });
for (const { security: y } of D.schemes) if (y?.loss && !y.loss.row && y.ladder) y.loss = { row: y.ladder.row, link: y.ladder.link, proof: y.ladder.proof, ...y.loss };
const $ = (s, r = document) => r.querySelector(s);
const by = (xs) => new Map((xs || []).map((x) => [x.id, x]));
const Q = by(D.questions), S = by(D.schemes), B = by(D.bounds), C = by(D.cells), A = by(D.attrs);
// Rounds are read off the printed rows. The hypotheses of bounds name axes on which the map places no design, so their words stand here.
const axis = (id, name, means, os) => ({ id, name, means, options: os.map(([id, name]) => ({ id, name })) });
A.set("rounds", axis("rounds", "Rounds after the message", false, [["t-zero", "1, alone"], ["t-one", "1"], ["t-two", "2"], ["t-few", "under 10"], ["t-many", "10+"]]));
const TERMS = new Map([...by([
  axis("open", "What opens before the challenge", true, [["o-high", "high bits"], ["o-whole", "all of w"], ["o-stock", "stock"], ["o-none", "nothing"]]),
  axis("sharing", "How the key is shared", true, [["s-replicated", "replicated"], ["s-additive", "additive"], ["s-shamir", "Shamir"], ["s-packed", "packed"], ["s-short", "short"], ["s-none", "none"]]),
  axis("size", "Group size", false, [["z-thousands", "thousands"], ["z-hundred", "hundred"], ["z-handful", "handful"], ["z-two", "two"]]),
  axis("adapt", "When they are corrupted", false, [["d-mobile", "mobile"], ["d-adaptive", "adaptive"], ["d-static", "static"]]),
  axis("failure", "After a lie", false, [["b-robust", "robust"], ["b-public", "identified publicly"], ["b-local", "identified locally"], ["b-abort", "abort"]]),
  axis("state", "What a signer remembers", false, [["m-share", "share"], ["m-memory", "memory"], ["m-counter", "counter"], ["m-log", "shared log"]]),
  axis("life", "Life of a key", false, [["l-unbounded", "no cap"], ["l-capped", "capped"], ["l-short", "short-lived"]]),
  axis("keygen", "Who makes and moves the key", false, [["k-reshare-late", "reshared, no wait"], ["k-reshare-sealed", "reshared, sealed"], ["k-reshare", "reshared"], ["k-dkg", "joint"], ["k-new-key", "new key"], ["k-own", "own keys"], ["k-dealer", "dealer"]]),
  axis("hash", "How the proof treats the hash", false, [["h-plain", "left alone"], ["h-programmed", "programmed"], ["h-inside", "in a circuit"]]),
]), ...A]);
const list = (x) => (x == null ? [] : Array.isArray(x) ? x : [x]);
const esc = (s) => String(s ?? "").replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
const cap = (s) => (/^[a-z]{2,}|^a /.test(s) ? s[0].toUpperCase() + s.slice(1) : s);
/** Text with its formulas: the MathML made ahead, or plain characters. */
const HTML = new Map();
/** A field NAME_html that holds 1 or 2 is made from NAME and the table of formulas: 1 drops links, and 2 keeps them. */
const bare3 = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;"), formula = (p) => D.math?.[p.replace(/^\$\x60?|\x60?\$$/g, "")]?.replace(/"double-struck">Z/g, '"normal">ℤ') ?? "<i>" + bare3(p.slice(1, -1)) + "</i>";
const MAKE = [, (s) => s.split(/(\$\x60?[^$\x60]+\x60?\$)/).map((p, k) => (k % 2 ? formula(p) : bare3(p).replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>").replace(/\*([^*]+)\*/g, "<i>$1</i>").replace(/\[([^\]]+)\]\([^)]*\)/g, "$1"))).join(""),
  (s) => { const held = []; return bare3(s.replace(/\$\x60?[^$\x60]+\x60?\$/g, (p) => "\u0001" + (held.push(formula(p)) - 1) + "\u0002")).replace(/&lt;(\/?sup)&gt;/g, "<$1>").replace(/\[([^\]]+)\]\(([^)]*)\)/g, (_, t, u) => '<a href="' + (/^([a-z]+:|\.\.\/|#)/.test(u) ? "" : D.base ?? "../") + u + '" target="_blank" rel="noopener">' + t + "</a>").replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>").replace(/(?<![\w\\])\*([^*]+)\*/g, "<i>$1</i>").replace(/\\\*/g, "*").replace(/\u0001(\d+)\u0002/g, (_, k) => held[+k]); }];
(function unpack(x) {
  if (Array.isArray(x)) return x.forEach(unpack);
  if (x && typeof x === "object") for (const [k, v] of Object.entries(x)) if (k.endsWith("_html") && MAKE[v]) { const s = x[k.slice(0, -5)]; x[k] = Array.isArray(s) ? s.map(MAKE[v]) : MAKE[v](s); } else unpack(v);
})(D);
(function walk(x) {
  if (Array.isArray(x)) return x.forEach(walk);
  if (x && typeof x === "object") for (const [k, v] of Object.entries(x)) k.endsWith("_html") ? list(v).forEach((h, i) => HTML.set(list(x[k.slice(0, -5)])[i], h.replace(/<mi>([^<]{2,})</g, (g, t) => ([...t].length > 1 ? '<mi mathvariant="normal">' + t + "<" : g)))) : walk(v);
})(D);
const rich = (s) => typeset(s).replace(/\[([^\]]+)\]\(([^)]+)\)/g, (_, t, u) => '<a href="' + (/^[a-z]+:/.test(u) ? "" : D.base ?? "../") + u + '" target="_blank" rel="noopener">' + t + "</a>");
const typeset = (s) => (s == null ? "" : HTML.get(s) ?? esc(s).replace(/&lt;(\/?sup)&gt;/g, "<$1>").replace(/\$\x60?([^$\x60]+)\x60?\$/g, (_, t) => "<i>" + t.replace(/\\[a-zA-Z]+|[{}]/g, "") + "</i>").replace(/\^(-?\d+(?:\.\d+)?)/g, "<sup>$1</sup>"));
const Rich = (s) => cap(rich(s));
// A cell's bound takes its price, hypotheses and doors from the rule that it names.
const RULES = new Map(list(D.rules).map((r, i) => [r.rule ?? i, r]));
for (const c of D.cells) c.bounds = list(c.bounds).map((x) => { const { price, under, doors } = RULES.get(x.rule) ?? {}; return { price, under, doors, ...x, whole: x.whole === true }; });
for (const q of D.questions) for (const o of q.options) if (q.options.some((x) => x !== o && x.short === o.short)) o.twin = true;
for (const q of D.questions) for (const o of q.options) if (o.twin) o.short = o.name.replace(/^an? /, "");
// Where we entered no figure of a kind for a published scheme, its paper's own rows stand in, at their sizes and off the frontiers.
for (const s of D.schemes) if (s.kind === "published" && list(s.costs).length && !s.costs.some((c) => c.needs))
  for (const what of ["rounds-online", "verify-bytes"]) if (!s.costs.some((c) => c.what === what))
    s.costs.push(...list(s.stated).filter((r) => r.what === what && r.main && typeof r.value === "number").map(({ t, n, f, value, unit, how, form, level }) => ({ what, t, n, f, value, unit, how, apart: true, tag: [form, level !== "ML-DSA-65" && level].filter(Boolean).join(", ") || undefined })));
// A form that stands in a cell with an outsider counts only where an outsider is trusted.
for (const c of D.cells) if (list(c.region?.outside).join() === "yes") for (const e of list(c.entries)) { const s = S.get(e.scheme);
  if (s && (!s.trusts || s.trusts === "honest random string") && e.bytes != null && !D.cells.some((x) => list(x.region?.outside).join() !== "yes" && list(x.entries).some((y) => y.scheme === s.id && y.t === e.t && y.n === e.n))) for (const r of list(s.costs)) if (r.t === e.t && r.n === e.n) r.needs ??= "outside"; }
// The entries that the atlas prints in a cell, best first, are its leading rows.
for (const c of D.cells) if (c.entries) {
  c.size = c.column?.slice(0, 2) ?? c.size;
  for (const e of c.entries) { const s = S.get(e.scheme), n = [e.name, e.qual].filter(Boolean).join(", "); if (s && /( \+|…| under| with| on| of| an?)$/.test(s.short ?? " +") && n.length <= 20) s.short = n; }
  c.best = [...c.entries.filter((e) => e.show && !e.idea).map(({ scheme, what, t, n, f, bytes, how, tag, least, apart, on_size, rung, passive, long, ours, level, short }) => ({ ours, level, short, scheme, what: what ?? "bytes-later", t, n, f, value: bytes, how, tag: passive && !/passive/.test(tag ?? "") ? ["passive", tag].filter(Boolean).join(", ") : tag, long, least, apart, off: !on_size || !!passive, pair: rung, for: "lead" })), ...list(c.best).filter((b) => b.for !== "lead")];
}
/** An idea has a name and a place, and no price. */
const idea = (s) => s?.evidence === "idea";
// A price takes from its cell's entry whether it falls short of the goal, and whether it may lead.
for (const c of D.cells) for (const e of list(c.entries)) if (e.short || e.best) for (const r of list(S.get(e.scheme)?.costs)) if (r.t === e.t && r.n === e.n && r.f === e.f && !r.when && (r.what !== e.what || Math.abs(r.value / e.bytes - 1) < 0.02)) e.short ? (r.short = true) : delete r.apart;
const option = (q, o) => Q.get(q)?.options.find((x) => x.id === o);
const short = (x) => (x.short && !/( \+|…| under| with| on| of)$/.test(x.short) ? x.short : x.name);

// ----- state: it lives in the address -----
let st = {};
const readState = () => { st = Object.fromEntries(new URLSearchParams(location.hash.slice(1)));
  // An address may name a size, a measure or a need that the map does not hold.
  if (!SIZES.some((z) => z.join("-") === st.n)) delete st.n;
  if (!["rounds-online", "verify-bytes", "bytes-online"].includes(st.y)) delete st.y;
  if (st.x !== "rung") delete st.x;
  if (st.f) st.f = filters().map((x) => x.join(":")).join(",");
  if (!st.f) delete st.f;
  if (!["ours", "published"].includes(st.who)) delete st.who;
  for (const k of Object.keys(st)) if (/[^\w:.,|*+-]/.test(st[k])) delete st[k]; };   // no markup comes in by the address
function go(patch, step = true) {
  const p = new URLSearchParams(location.hash.slice(1));
  for (const [k, v] of Object.entries(patch)) v ? p.set(k, v) : p.delete(k);
  const h = p.toString().replace(/%3A/g, ":").replace(/%2C/g, ",");
  try { history[step ? "pushState" : "replaceState"](null, "", h ? "#" + h : location.pathname + location.search); draw(); } catch { location.hash = h; }
}

// ----- families: one hue and one marker each -----
const TONE = { rime: "secret", moulin: "shared", graupel: "encrypted", gyre: "public", short: "budget", aggregate: "stock", list: "stock", seed: "seed" };
const MARK = { rime: "circle", moulin: "square", graupel: "diamond", gyre: "triangle", short: "hexagon", aggregate: "down", list: "bars", seed: "star" };
const hueOf = (s) => (TONE[s.tone] ? s.tone : TONE[s.family] ? s.family : s.family === "glaze" ? "moulin" : "list");
const tone = (s) => "t-" + TONE[hueOf(s)];
function shape(m, x, y, r, cls) {
  const gon = (k, R, a0, dy = 0) => Array.from({ length: k }, (_, i) => (x + R * Math.cos(a0 + (i * 2 * Math.PI) / k)).toFixed(1) + "," + (y + dy + R * Math.sin(a0 + (i * 2 * Math.PI) / k)).toFixed(1)).join(" ");
  const poly = (p) => '<polygon class="' + cls + '" points="' + p + '"/>';
  if (m === "square") return '<rect class="' + cls + '" x="' + (x - r * 0.88) + '" y="' + (y - r * 0.88) + '" width="' + r * 1.76 + '" height="' + r * 1.76 + '" rx="1"/>';
  if (m === "diamond") return poly(gon(4, r * 1.22, 0));
  if (m === "triangle") return poly(gon(3, r * 1.25, -Math.PI / 2, r * 0.22));
  if (m === "down") return poly(gon(3, r * 1.25, Math.PI / 2, -r * 0.22));
  if (m === "hexagon") return poly(gon(6, r * 1.08, 0));
  if (m === "star") return poly(Array.from({ length: 10 }, (_, i) => { const R = i % 2 ? r * 0.55 : r * 1.25, a = -Math.PI / 2 + (i * Math.PI) / 5; return (x + R * Math.cos(a)).toFixed(1) + "," + (y + R * Math.sin(a)).toFixed(1); }).join(" "));
  if (m === "bars") return '<path class="' + cls + ' stroke" d="' + [-0.72, 0, 0.72].map((d) => "M" + (x - r * 0.9) + " " + (y + d * r) + "h" + r * 1.8).join("") + '"/>';
  if (m === "cross") return '<path class="' + cls + ' stroke" d="M' + (x - r * 0.75) + " " + (y - r * 0.75) + "l" + r * 1.5 + " " + r * 1.5 + "M" + (x - r * 0.75) + " " + (y + r * 0.75) + "l" + r * 1.5 + " " + -r * 1.5 + '"/>';
  return '<circle class="' + cls + '" cx="' + x + '" cy="' + y + '" r="' + r + '"/>';
}
/** Ours take the family's marker, published schemes a ring, pre-quantum ones a cross. Solid means measured. */
const own = (s) => s.kind === "ours", briefCard = (s) => !!s?.brief_card;
const markOf = (s) => (s.kind === "classical" ? "cross" : own(s) ? MARK[hueOf(s)] : "circle");
const glyph = (s, x, y, r, solid = true) => shape(markOf(s), x, y, own(s) ? r : r * 0.85, "mk " + (s.kind === "classical" ? "t-plain" : tone(s)) + (own(s) ? (solid && !idea(s) ? "" : " pale") : " hollow") + (s.kind === "dead" ? " dash" : ""));
const icon = (s) => '<svg class="ic" viewBox="0 0 14 14" aria-hidden="true">' + glyph(s, 7, 7, 5) + "</svg>";

// ----- prices -----
const three = (x) => String(+x.toPrecision(x >= 100 || (x >= 10 && Math.abs((x % 1) - 0.5) < 0.015) ? 3 : 2));   // a half keeps its digit
const MEASURES = {
  "bytes-later": { name: "bytes that a signer sends for one signature", axis: "Bytes for one signature", lo: 30, hi: 1e9, ticks: [1e2, 1e4, 1e6, 1e8], few: [1e3, 1e6], fine: [1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9],
    show: (v) => (v >= 1e9 ? three(v / 1e9) + " GB" : v >= 1e6 ? three(v / 1e6) + " MB" : v >= 1e3 ? three(v / 1e3) + " kB" : three(v) + " B") },
  "rounds-online": { name: "rounds after the message", axis: "Rounds after the message", lo: 0.6, hi: 200, ticks: [1, 4, 16, 64], few: [1, 4, 16, 64], fine: [1, 2, 4, 8, 16, 32, 64, 128], floor: 0.7,
    show: (v) => (v < 10 && Math.abs(v - Math.round(v)) > 0.045 && !/0$/.test((v + 1e-6).toFixed(1)) ? (v + 1e-6).toFixed(v < 3 && /5$/.test(v.toFixed(2)) ? 2 : 1) : String(Math.round(v))), unit: " rounds" },
  "cpu-party": { name: "CPU time of a signer for one signature", axis: "CPU time of a signer", lo: 0.05, hi: 1e6, ticks: [1, 1e2, 1e4], few: [1, 1e3], fine: [0.1, 1, 10, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8],
    show: (v) => (v >= 7.2e6 ? Math.round(v / 3.6e6) + " h" : v >= 1e3 ? three(v / 1e3) + " s" : three(v) + " ms") },
};
MEASURES["verify-bytes"] = { ...MEASURES["bytes-later"], name: "bytes that the verifier reads", axis: "Bytes that the verifier reads" };
MEASURES["bytes-online"] = { ...MEASURES["bytes-later"], name: "bytes that a signer sends after the message", axis: "Bytes after the message" };
/** The rows of one kind of cost. Bytes after the message are a field of the whole price. */
const costs = (s, what) => (what !== "bytes-online" ? list(s.costs) : (s.online ??= list(s.costs).filter((c) => c.what === "bytes-later" && c.online != null).map((c) => ({ ...c, what, value: c.online, whole: c.value, how: c.online_how ?? c.how, ...(c.online_how === "cited" ? { ours: undefined, tag: c.tag?.replace(/(^|; )our sum(?=;|$)/, "").replace(/^; /, "") } : {}), least: c.online_whole || /online/.test(c.tag ?? "") ? undefined : c.least })).concat(s.kind === "published" ? list(s.stated).filter((r) => r.what === what && r.main && r.t && r.n && !list(s.costs).some((c) => c.online != null || c.needs)).map(({ t, n, f, value, how, form, level }) => ({ what, t, n, f, value, how, apart: true, least: /^one (attempt|run)/.test(form ?? "") || undefined, tag: [/[a-z]/.test(form ?? "") && form, level !== "ML-DSA-65" && level].filter(Boolean).join(", ") || undefined })) : [])));
for (const c of D.cells) for (const e of list(c.entries)) if (e.online != null) { const x = e.online !== e.bytes && list(S.get(e.scheme)?.stated).find((y) => y.what === "bytes-online" && y.how === "cited" && !y.reported_by && !/one (attempt|run)/.test(y.form ?? "") && Math.abs(y.value / e.online - 1) < 0.01);   // the paper prints this part whole
  if (x && !e.online_how) Object.assign(e, { online_how: "cited", online_whole: true });
  for (const r of list(S.get(e.scheme)?.costs)) if (r.what === "bytes-later" && r.t == e.t && r.n == e.n && r.value === e.bytes) { r.online ??= e.online; if (e.online_whole) Object.assign(r, { online_how: "cited", online_whole: true }); } }
// A published scheme priced at 17 of 25 alone takes its row at 3 of 5 from the same formula, where its card prints one.
for (const s of D.schemes) if (s.kind === "published") { const big = list(s.costs).filter((c) => c.t === 17 && c.n === 25), b = big.find((c) => c.what === "bytes-later" && c.apart), row = (what, t) => list(s.stated).find((r) => r.what === what && r.main && r.t === t && r.n === (t > 3 ? 25 : 5));
  const r = b && !s.costs.some((c) => c.t === 3 && c.n === 5) && Math.abs(row("bytes-later", 17)?.value / b.value - 1) < 0.01 && row("bytes-later", 3);
  if (r) s.costs.push(...big.map((c) => ({ ...c, t: 3, n: 5, f: r.f, stated: undefined, work: undefined, store: undefined, reads_new: undefined, ...(c === b && { value: r.value, online: row("bytes-online", 3)?.value ?? (c.online === c.value ? r.value : c.online) }) }))); }
const measure = () => (MEASURES[st.y] ? st.y : "bytes-later");
const pos = (what, v) => { const m = MEASURES[what]; return Math.min(1, Math.max(0, Math.log(Math.max(v, m.floor ?? m.lo) / m.lo) / Math.log(m.hi / m.lo))); };
const SIZES = [[3, 5], [17, 25]];
const size = () => { const g = /^(\d+)-(\d+)$/.exec(st.n || ""); return g ? [+g[1], +g[2]] : [17, 25]; };
/** The headline row of a cost at T of N, or at the nearest size for which a figure exists (marked near). */
const BEARS = { "all-but-one": (t) => t - 1, helpers: (t, n) => Math.min(t - 1, Math.floor((n - 1) / 2)), majority: (t, n) => Math.min(Math.floor((t - 1) / 2), Math.floor((n - 1) / 3)) };
const bareSize = (x) => (x ?? "").replace(/(\d),(?=\d{3})/g, "$1").replace(/\$/g, "");   // sizes with no thousands comma and no marks of math
function price(s, what, [t, n], near = true, bears, outside = Need.trusting()) {
  const need = (c) => (typeof bears === "number" ? bears : BEARS[bears]?.(c.t, c.n) ?? 0);   // a price counts if it bears the corrupt parties that are asked
  const rows = costs(s, what).filter((c) => c.what === what && !c.when && typeof c.value === "number" && (c.f == null || !c.n || c.f >= need(c)) && (c.needs !== "outside" || outside));
  const rank = (a, b) => +!a.main - +!b.main || +!!a.other - +!!b.other || +!!a.tag - +!!b.tag || a.value - b.value;
  const hit = rows.filter((c) => c.t === t && c.n === n).sort(rank)[0] ?? rows.filter((c) => c.n == null && c.t == null && s.kind !== "published").sort(rank)[0];
  const told = !own(s) && /(\d+) of (\d+)|\b[TN] = \d+/.exec(bareSize(hit?.tag));   // a published figure taken from another size says so in its tag
  if (hit?.near || (told && (+told[1] !== t || +told[2] !== n))) return near ? { ...hit, near: true, told: !!told } : undefined;
  if (hit || !near || !rows.length) return hit;
  const far = (c) => Math.abs(Math.log((c.n ?? c.t ?? n) / n)) + Math.abs(Math.log((c.t ?? c.n ?? t) / t)) + (SIZES.some((z) => z[0] === c.t && z[1] === c.n) ? 0 : 1);
  return { ...rows.sort((a, b) => far(a) - far(b) || rank(a, b))[0], near: true };
}
const at = (c) => (c.stated ? c.stated : c.t && c.n ? c.t + " of " + c.n : c.n ? "N = " + c.n : c.t ? "T = " + c.t : "");
/** What a reader must know about a figure: its tag, and its size where that is another. */
const sizeTold = (p) => (!p.stated && !p.told ? new RegExp("(?<!key for )\\b" + at(p) + "\\b").test(bareSize(p.tag)) : /\d of \d|[TN] = /.test(p.tag || ""));   // the tag names the size of its own row
const caveat = (p) => (!p ? "" : p.near && at(p) && !sizeTold(p) ? ["at " + at(p) + (p.off && p.f ? ", " + p.f + " corrupt" : ""), p.tag].filter(Boolean).join(", ") : p.tag || "");
const bearing = (p) => (p?.f == null || !(p.n || p.t) ? "" : p.f ? p.f + " corrupt" : "passive");
/** The margin to one ML-DSA-65 key, from the security tables: the row on the rung that the map shows, at the size in view where there is one. */
const plain = (x) => String(x ?? "").replace(/\[([^\]]+)\]\([^)]*\)/g, "$1").replace(/\\binom\{([^}]*)\}\{([^}]*)\}/g, "C($1, $2)").replace(/\\tfrac12/g, "½ ").replace(/\\log_2 ?/g, "log ").replace(/\\(delta|eta|mu)(?![a-z])/g, (_, g) => ({ delta: "δ", eta: "η", mu: "μ" })[g]).replace(/\\lfloor ?/g, "⌊").replace(/ ?\\rfloor/g, "⌋").replace(/\\rm /g, "").replace(/\\gt\b/g, ">").replace(/\\lt\b/g, "<").replace(/\\[gl]e\b/g, (g) => (g === "\\ge" ? "≥" : "≤")).replace(/\\math[a-z]+|[$*\\{}\x60]/g, "");
const num = (x) => parseFloat(String(x ?? "").replace(/\*/g, "").trim().replace("−", "-")), figured = (x) => /^\**[+−-]?\d/.test(String(x ?? "").trim());
/** The level in bits of one stock ML-DSA-65 key. */
const STOCK = +/stands at (\d+\.\d)/.exec(D.security_key?.levels?.text ?? "")?.[1];
/** The farther rung that a row names for the core (0) or for the machinery (1). A proof that ends on rung 1 or 2 serves both. */
const rungOf = (row, i) => (String(row.rungs ?? "").split(";")[i]?.match(/2\\?\*|[1-3]|4[ab]/g) ?? []).at(-1)?.replace("\\", ""), either = (row) => /^1 or 2(;|$)/.test(row.rungs ?? "");
/** What data.options says of a design: where Lean reaches an option, what a need changes, and who can get the key. */
const optionsOf = (s) => D.options?.[s.id] ?? {};
const dealtRow = (s, row) => list(optionsOf(s).dealt_rows).includes(row.row);
// A form may share the premises of the designs on which it builds, as the note of its row says.
for (const s of D.schemes) for (const x of list(optionsOf(s).premises_of).map((i) => S.get(i)?.security?.margins?.[0]).filter(Boolean)) for (const r of list(s.security?.margins)) r.premises = [...list(r.premises), ...list(x.premises).filter((p) => !p.of).map((p) => ({ ...p, of: x.row }))];
function margin(s) {
  const rows = list(s.security?.margins).filter((r) => !r.level && !r.lent && figured(r.gates)), main = s.security?.main;
  if (!rows.length) return figured(main?.margin) ? { bits: num(main.margin), say: plain(main.margin).replace(/^\S*\d/, "$& bits"), setting: plain(main.row), link: main.link } : undefined;
  const need = new Map(filters()), adapt = need.has("adapt") && need.get("adapt") !== "d-static", top = need.get("rung")?.slice(2) ?? "4b", mine = list(s.rung?.core).at(-1);
  const p = (filtered() && Need.sent(s)) || price(s, "bytes-later", size(), true), moving = (x) => /^adaptive/.test(x.corruption ?? "") && !list(optionsOf(s).other_rows).includes(x.row), turned = (x) => adapt && !moving(x) && figured(x.adaptive);
  const told = (x) => (turned(x) ? x.adaptive.split(";")[0] : x.gates), reading = (x) => (!adapt ? "" : moving(x) || turned(x) ? "adaptive" : "static");
  const group = (x) => /^(\d+ of \d+|\d+ parties), (\d+)/.exec(x.setting ?? "")?.slice(1), far = (x) => { const g = group(x); return !g || !p?.t ? 2 : g[0] === p.t + " of " + p.n ? 0 : g[0].endsWith(" " + p.n) && +g[1] === p.f ? 1 : 2; };
  // The row for the need goes first, then the one on the design's own rung, then the one at the size of the price, then the first that the card lists.
  const keys = [(x) => (need.has("dealer") || need.has("keygen")) && dealtRow(s, x), (x) => reading(x) === "static", (x) => list(optionsOf(s).other_rows).includes(x.row), (x) => !adapt && moving(x) && rows.some((y) => !moving(y)), (x) => !(rungOf(x, 0) === mine || (either(x) && mine === "1")), far];
  const first = [...rows].sort((x, y) => keys.reduce((d, k) => d || +k(x) - +k(y), 0))[0];
  // A second reading prices the same form on another rung, where the two lie five bits apart or more. A need on the margin takes it if the need allows that rung.
  const second = rows.find((x) => x !== first && x.setting === first.setting && rungOf(x, 0) !== rungOf(first, 0) && Math.abs(num(told(x)) - num(told(first))) >= 5);
  const up = need.has("gap") && second && num(told(first)) <= -5 && num(told(second)) > -5 && reading(second) !== "static" && rungOf(second, 0) <= top && !(need.get("evidence") === "lean" && /on paper/.test(String(second.evidence).split("quantum:")[0]));
  const r = up ? second : first, alt = up ? first : second, on = (x) => " on rung " + rungOf(x, 0), gates = plain(told(r)).trim();
  return { bits: num(gates), gates, row: r, turned: turned(r), reading: reading(r), dealt: dealtRow(s, r), at: group(r), moved: up ? [rungOf(r, 0), rungOf(r, 1)] : undefined, link: r.link,
    alt: alt && { row: alt, gates: plain(told(alt)).trim(), rung: rungOf(alt, 0), on: on(alt) },
    say: gates + " bits" + (up || (rungOf(r, 0) !== mine && rungOf(r, 0)) ? on(r) : "") + (alt ? ", or " + plain(told(alt)).trim() + on(alt) : ""),
    setting: [plain(r.row), plain(r.setting).replace(/, (\d+)/, ", $1 corrupt"), plain(r.signatures).replace(/^[\d^.,]+$/, "$& signatures"), r.binds && "binds: " + plain(r.binds)].filter(Boolean).join("; ") };
}
const sized = (r) => plain(r.setting).replace(/, (\d+)\b/, " with $1 corrupt");
/** Bits below one stock key, where a row of the security tables stands five or more under it: a margin, or a level. With kin set, the row of a related form counts too. */
function under(s, kin) {
  const gap = (x) => num(x.gates) - (x.level ? STOCK : 0), low = (xs) => xs.sort((p, q) => gap(p) - gap(q))[0];
  const g = margin(s), rows = list(s.security?.margins), r = !g && (rows.find((x) => x.level && !x.lent) ?? (kin && low(rows.filter((x) => x.lent && figured(x.gates)))));
  const b = g ? g.bits : r ? gap(r) : 0;
  return b <= -5 ? { bits: b, lent: r?.lent, say: g ? "margin " + g.say + (g.at ? ", at " + g.at[0] + " with " + g.at[1] + " corrupt" : "") : (r.level ? "level " : "margin ") + r.gates + " bits" + (r.setting ? " at " + sized(r) : "") + (r.level ? ", against " + STOCK + " for one stock key" : "") + (r.lent ? " (the row of a related form)" : "") } : null;
}
/** The setting of a margin, where it is not that of the price beside it. */
const elsewise = (g, p) => (g?.at && p?.t && ((g.at[0] !== p.t + " of " + p.n && g.at[0] !== p.n + " parties") || (p.f != null && +g.at[1] !== p.f)) ? g.at[0] + ", " + g.at[1] + " corrupt" : "");
const lost = (s) => { const m = margin(s); return m?.bits <= -5 ? "margin −" + Math.round(-m.bits) + " bits" + (/^\S+ bits( on rung [\w*]+)/.exec(m.say)?.[1] ?? "") : ""; };
const ourSum = (s, p) => (s.kind !== "published" || !p || /our sum/.test(p.tag ?? "") ? "" : p.what === "rounds-online" ? ((rs) => (rs.length && rs.every((c) => c.how === "computed") ? "our count" : ""))([...list(s.costs), ...list(s.stated)].filter((c) => c.what === p.what && Math.abs(c.value / p.value - 1) < 0.01)) : p.ours ?? (p.how && p.how !== "cited" ? "our sum" : ""));
const tagged = (p) => HTML.get(caveat(p)) ?? (p.tag && HTML.has(p.tag) ? esc(caveat(p).slice(0, -p.tag.length)) + HTML.get(p.tag) : undefined) ?? esc(caveat(p)).replace(/\$([^$]+)\$/g, (_, t) => t.replace(/\\binom\{([^}]*)\}\{([^}]*)\}/g, "C($1, $2)").replace(/\\math[a-z]+/g, "").replace(/\\sqrt/g, "√").replace(/\\Gamma/g, "Γ").replace(/\\([gl]t)\b/g, "&$1;").replace(/\\ge\b/g, "≥").replace(/\\le\b/g, "≤").replace(/\\[,;]/g, " ").replace(/\^\{?(-?[\w.]+)\}?/g, (_, e) => "<sup>" + e.replace("-", "−") + "</sup>").replace(/_\{?(\w+)\}?/g, "<sub>$1</sub>").replace(/[\\{}]/g, ""));
const rungs = (s, p) => { const w = (x) => list(x).slice(-1)[0], worst = [s.rung?.core, s.rung?.machinery].filter(Boolean).sort().pop();
  const g = p?.pair?.core ? p.pair : p?.rung && p.rung !== worst ? { ...s.rung, machinery: p.rung } : s.rung;   // a figure may name the worst rung that it needs
  return s.kind !== "classical" && (g?.core || g?.machinery) ? raise(s, [w(g.core) ?? "–", w(g.machinery) ?? "–"]) : null; };
/** Where the margin is read on a farther rung, the design stands on that rung. */
const raise = (s, g) => { const m = /gap:/.test(st.f ?? "") && margin(s)?.moved; return m ? g.map((x, i) => (m[i] && (x === "–" || m[i] > x) ? m[i] : x)) : g; };
/** The farther of the two rungs, as a badge. */
const badge = (g) => (g ? '<i class="rg" title="core on rung ' + g[0] + ", machinery on rung " + g[1] + '">' + g.filter((x) => x !== "–").sort().pop() + "</i>" : "");
const leans = (s) => !!s.trusts && s.trusts !== "honest random string";   // a string drawn once is no outside party
const unproved = (p) => /outside the proof's bounds|past its proof|beyond its proof/.test(p?.tag ?? "");   // a price that no theorem covers
/** Why a design is not among the rows of a cell. */
const dropped = (cell, s) => Need.why(s, ownPace(cell, s) !== undefined && "rounds") || (ownPace(cell, s) !== undefined && !Need.inRounds(ownPace(cell, s)) ? (ownPace(cell, s) ? MEASURES["rounds-online"].show(ownPace(cell, s)) + " rounds" : "rounds not entered") : "") || (unproved(list(cell.entries).find((e) => e.scheme === s.id)) ? "outside the proof's bounds" : Need.allowed("rung") && filters().some(([a]) => a === "rung" || a === "gap") ? "another rung here" : "no figure here");
const firm = (s) => !idea(s) && (["lean", "proof", "cited"].includes(s.evidence) || s.kind !== "ours");   // proved or published, as against a sketch or an idea

// ----- the need: "at least as good as" on ranked attributes; the sentence keeps it -----
const filters = () => (st.f || "").split(",").filter(Boolean).map((x) => x.split(":")).filter(([a, o]) => A.get(a)?.options.some((x) => x.id === o));
const passes = (s) => !Need.fails(s).length, filtered = () => Need.asked();
/** Where each signer signs alone, the price that counts is what the verifier reads. */
const whatOf = (cell) => (!st.y && (cell.at?.travel || list(cell.best)[0]?.what === "verify-bytes") ? "verify-bytes" : measure());
const otherSize = (cell) => !!st.n && "size" in cell.at && cell.size[1] > 10 !== size()[1] > 10;   // a row for few when many sign, or for many when few do
const ownSize = (cell) => otherSize(cell) || (cell.bears === "helpers" && cell.size?.[1] === size()[1]) || ((!filtered() || cell.verdict === "dominated") && ("merge" in cell.at || cell.at.travel === "sample"));   // proofs and samples pay off in large groups alone
const sizeOf = (cell) => ((ownSize(cell) || (!st.n && (!filtered() || beyond(cell)))) && cell.size) || size();
const ownAt = (cell, text, soft) => { const z = cell.column?.slice(0, 2) ?? cell.size, x = bareSize(text), named = /\d of \d|[TN] = |up to \d+ (parties|signers)/.test(x); return !z || sizeOf(cell).join() === z.join() || (soft ? /key for \d/ : /fixed set|key for \d/).test(x) || x.includes(z.join(" of ")) || (named && !soft) ? "" : ", at " + z.join(" of ") + (named ? ", where no other size is named" : ""); };   // the words of a cell are for the size of its column, unless they name their own
/** The holders of a cell that meet the need. One rule orders them: proved or published, with a whole price at the cell's size, cheapest first; then sketches and other sizes. */
const LEVEL = /128-bit|123-bit|ML-DSA-(44|87)|passive/;
const offLevel = (s, p) => LEVEL.test(p?.tag ?? "") || LEVEL.exec(p?.level ?? "")?.[0] || (list(s.costs).filter((c) => c.what === "bytes-later" && !c.other && (!(p?.t || p?.n) || (c.t === p.t && c.n === p.n && !(p.other || list(s.costs).some((x) => x.other && x.what === p.what && x.t === p.t && x.n === p.n && x.value === p.value))))).map((c) => LEVEL.exec((c.tag ?? "") + (p?.t || p?.n ? c.level ?? "" : ""))?.[0]).find(Boolean) ?? "");   // a level is read at the size of the price
const whole = (h) => !!h.p && !h.p.short && !optionsOf(h.s).bar && !(own(h.s) && h.p.how === "estimated") && !h.p.near && !h.p.apart && !h.p.least && !/holds the key/.test(h.p.tag ?? "") && !offLevel(h.s, h.p) && firm(h.s) && h.s.kind !== "classical" && h.s.kind !== "dead";
/** The cheapest whole price among rows {s, p}. */
const leading = (rows) => rows.filter(whole).sort((a, b) => a.p.value - b.p.value || (a.s.lead ?? 3) - (b.s.lead ?? 3))[0];
/** The row of the form that a cell files, where it is not the scheme's main one at that size. */
const otherForm = (cell, s) => { const e = own(s) && list(cell.entries).find((x) => x.scheme === s.id && x.what === "bytes-later"); return e ? list(s.costs).find((x) => x.other && x.what === e.what && x.t === e.t && x.n === e.n && Math.abs(x.value / e.bytes - 1) < 0.02) : undefined; };
/** For TALUS, whose forms differ in rounds by cell: the rounds of the form that a cell files, or null if none is entered. */
const PACES = new Map();
for (const c of D.cells) for (const e of list(c.entries)) if (e.bytes != null && c.column) PACES.set(e.scheme + c.column[1], [...(PACES.get(e.scheme + c.column[1]) ?? []), e.rounds ?? null]);
const ownPace = (cell, s) => { const e = s.id === "talus" && cell.column && list(cell.entries).find((x) => x.scheme === s.id); return e && new Set(PACES.get(s.id + cell.column[1])).size > 1 ? e.rounds ?? null : undefined; };
function holders(cell, all = false) {
  const what = whatOf(cell), z = sizeOf(cell), own2 = z === cell.size, own = BEARS[cell.bears]?.(...z) ?? 0, f = all ? cell.bears : Math.max(own, Need.k()) > own ? Need.k() : cell.bears;
  const rows = list(cell.schemes).map((i) => S.get(i)).filter((s) => s && s.kind !== "dead" && (all || passes(s) || (Need.fails(s).join() === "rounds" && ownPace(cell, s) != null && Need.inRounds(ownPace(cell, s))))).map((s) => {
    const raw0 = price(s, what, z, true, f, list(cell.region?.outside).includes("yes")), alt = what === "bytes-later" && raw0 && otherForm(cell, s), raw = alt && alt.t === raw0.t && alt.n === raw0.n ? { ...alt, near: raw0.near } : raw0, p = Need.asPriced(s, raw, all), set = (!p || p.near || ((all || !filtered()) && own2)) && !st.y && list(cell.best).find((b) => b.scheme === s.id && typeof b.value === "number" && b.for === "lead" && /bytes/.test(b.what));
    const exact = set && set.off && p && !p.near && !p.apart;   // a figure at the column's size goes before one at another
    { const x = (filtered() || st.n) && list(cell.entries).find((y) => y.scheme === s.id && /^enclave/.test(y.tag ?? "")); if (x && what !== "verify-bytes") return { s, p: { what, value: what === "rounds-online" ? x.rounds : x.bytes, least: what !== "rounds-online", apart: x.apart, how: x.how, tag: x.tag, long: x.long, pair: x.rung } }; }   // the enclave form has no row of cost
    const pair = list(cell.entries).find((e) => e.scheme === s.id)?.rung;   // the rungs that the scheme needs in this cell
    const e = st.y === "bytes-online" && p && list(cell.entries).find((x) => x.scheme === s.id);
    if (e && e.online == null && e.what === "bytes-later" && p.whole != null && p.t == e.t && p.n == e.n && p.whole !== e.bytes) return { s, pair };   // the figure of a form that is filed in another cell
    if (!set || exact) return { s, pair, p: p && pair ? { ...p, pair } : p };   // with no figure at this size, the tile takes the one that the atlas prints
    const other = set.what === what || /online/.test(set.tag || "") ? null : set.what === "bytes-online" ? "online part" : "read by the verifier";
    return { s, p: Need.asPriced(s, { ...raw, ...(raw && (raw.t !== set.t || raw.n !== set.n) ? { online: undefined, work: undefined, store: undefined } : {}), ...set, rung: undefined, near: !!other || ((own2 ? set.off : undefined) ?? (!!(set.t || set.n) && (set.t !== z[0] || set.n !== z[1]))), tag: [set.tag, other].filter(Boolean).join(", ") }, all) };
  });
  const top = all ? null : Need.allowed("rung")?.at(-1)?.slice(2);
  if (top) for (let i = rows.length; i--; ) { const g = rungs(rows[i].s, rows[i].p ?? rows[i]); if (g && g.filter((x) => x !== "–").sort().pop() > top) rows.splice(i, 1); }
  if (!all) for (let i = rows.length; i--; ) if (unproved(list(cell.entries).find((e) => e.scheme === rows[i].s.id)) || (ownPace(cell, rows[i].s) !== undefined && !Need.inRounds(ownPace(cell, rows[i].s)))) rows.splice(i, 1);
  const led = (h) => { if (st.y || !own2 || (!all && filtered())) return 99; const k = list(cell.best).findIndex((b) => b.for === "lead" && b.scheme === h.s.id); return k < 0 ? 99 : k; };
  rows.sort((a, b) => +idea(a.s) - +idea(b.s) || +!whole(a) - +!whole(b) || +!!a.p?.short - +!!b.p?.short || (a.p?.short ? +!!a.p.near - +!!b.p.near || +!!offLevel(a.s, a.p) - +!!offLevel(b.s, b.p) : 0) || (whole(a) ? a.p.value - b.p.value : +(a.s.kind === "classical") - +(b.s.kind === "classical") || +!a.p - +!b.p || +!list(a.s.costs).length - +!list(b.s.costs).length || led(a) - led(b) || +(a.s.kind === "classical") - +(b.s.kind === "classical") || +!list(a.s.costs).length - +!list(b.s.costs).length || +!a.p - +!b.p || +!!a.p?.near - +!!b.p?.near || (a.p?.value ?? 0) - (b.p?.value ?? 0)) || (a.s.lead ?? 3) - (b.s.lead ?? 3));
  // With no need stated, the scheme that the atlas names leads. Else the cheapest does.
  const shown = (all || !filtered()) && !st.y && own2 ? rows.filter((h) => led(h) < 99).sort((a, b) => led(a) - led(b)) : [];
  const solid = (h) => h.p && firm(h.s) && h.s.kind !== "classical" && h.s.kind !== "dead";   // a proof or a paper goes before a sketch
  const bold = shown.find((h) => h.p && list(cell.entries).some((e) => e.best && e.scheme === h.s.id)), low = cell.entries && leading(shown);   // the entry in bold yields only to a cheaper one
  const head = shown.find((h) => h.s.id === cell.first) || (force(cell) === "idea" && rows.find((h) => h.s.id === cell.first)) || (low && bold && low.p.value >= bold.p.value ? bold : low) || shown.find(solid) || (shown.length && rows.find((h) => solid(h) && h.s.kind === "published")) || shown.find((h) => h.p && h.s.kind !== "classical") || shown[0] || leading(rows) || rows.find(solid);
  return head ? [head, ...rows.filter((h) => h !== head)] : rows;
}
const force = (c) => (c.verdict !== "barred" ? { "held by an idea": "idea", "held short of the goal": "short" }[c.verdict] ?? c.verdict : /proof/.test(c.force || "") ? "unproved" : c.force === "priced" ? "priced" : "barred");
/** The bounds that cover a cell under the stated needs: those that cover it whole, and those whose further conditions the needs imply. */
function standing(cell) {
  const f = new Map(filters()), allowed = (a) => { const t = TERMS.has(a) ? a : "rung", os = TERMS.get(t).options.map((o) => o.id); return f.has(t) ? os.slice(0, os.indexOf(f.get(t)) + 1) : null; };
  const shut = (o) => { const a = [...TERMS.values()].find((t) => t.options.some((y) => y.id === o))?.id; return [allowed(a), cell.region?.[a]].some((os) => os && !os.includes(o)); };   // a way out that the needs or the cell exclude
  return list(cell.bounds).filter((x) => B.has(x.id) && !x.condition && (x.whole !== false || (Object.entries(x.needs || {}).every(([a, os]) => allowed(a)?.every((o) => list(os).includes(o))) && list(x.not).every(shut))))
    .map((x) => ({ b: B.get(x.id), as: force({ verdict: "barred", force: x.force ?? B.get(x.id).force }) })).sort((x, y) => HARD.indexOf(x.as) - HARD.indexOf(y.as));
}
const HARD = ["barred", "unproved", "priced"];
/** The verdict that a tile shows: its own, or a bound's when the need leaves no scheme. A cell beyond the need keeps its own. */
const beyond = (cell) => otherSize(cell) || (cell.star && (size()[1] <= 10 || (filtered() && (st.rely !== "nobody" || !["one", "lasting", "any"].includes(st.ck))))) || (!!st.n && BEARS[cell.bears]?.(...size()) === 0) || (filtered() && Need.outside(cell)), kept = (cell) => { const hs = holders(cell, !filtered() || beyond(cell)), mine = st.who && !beyond(cell) ? hs.filter((h) => h.s.kind === st.who) : hs, out = mine.length ? mine : hs, paper = filtered() && unrefereed(out[0]?.s) === "thesis" && out.find((h) => h.p && h.s.kind === "published" && !unrefereed(h.s));
  return paper ? [paper, ...out.filter((h) => h !== paper)] : out; };
/** A preview, a slide or a thesis, by the tags of its prices. A thesis yields its tile to a paper, and a preview says what it is. */
const unrefereed = (s) => (s?.kind === "published" && /preview|thesis|slide/.exec(list(s.costs).filter((c) => c.what === "bytes-later").map((c) => c.tag).join())?.[0]) || "";
function seen(cell) {
  const v = force(cell), out = beyond(cell), hs = isHeld(v) ? kept(cell) : [], lent = v === "dominated" || v === "carried";
  if (/held|idea|short/.test(v) && st.who && !out && !hs.some((h) => h.s.kind === st.who)) return "empty";
  if (/held|short/.test(v) && filtered() && !out && hs.length && !hs.some(whole) && hs.every((h) => idea(h.s) || h.p?.short)) return hs.some((h) => h.p) ? "short" : "idea";   // what the need leaves may be less than what holds the cell
  if (v === "held" && hs.length && ((cell.as_published && !own(hs[0].s)) || (hs.some((h) => h.s.kind === "published") && hs[0].s.kind !== "ours" && hs.every((h) => !own(h.s) || !firm(h.s))))) return "cited";
  if (v === "void" || v === "open" || HARD.includes(v) || out || !filtered() || hs.length || (lent && (servers(cell).length || !lenders(cell).length))) return v;
  const s = raised(cell)[0];
  return s ? s.as : isHeld(v) ? "empty" : v;
}
/** The bounds that bar a cell only because of a need that the reader added. */
const raised = (cell) => { const asked = filters().map(([a]) => a); return Need.walls(cell).filter((w) => w.as !== "priced" && !w.x?.whole && Object.keys(w.x?.needs ?? {}).some((a) => asked.includes(TERMS.has(a) ? a : "rung"))); };
/** Where a tile's figure differs from the one in the answer, the tile says for which setting it holds. */
const setting = (h) => { const r = filtered() && !st.y && h.p && !h.p.near && Need.row(h.s); return r && r.value !== h.p.value ? bearing(h.p) || at(h.p) : ""; };
const lenders = (cell) => [...new Set([...list(cell.carried_by), ...list(cell.beaten_by), ...(D.corner ? [] : list(cell.inherits))])].filter((i) => S.has(i));
const servers = (cell) => holders({ ...cell, bears: null, best: list(cell.best).filter((b) => b.for !== "lead" || lenders(cell).includes(b.scheme)), schemes: lenders(cell) }, !filtered() || beyond(cell));
const isHeld = (v) => v === "held" || v === "idea" || v === "short" || v === "cited" || v === "dominated" || v === "carried";
const VERDICTS = [["held", "held by a main design of ours", "ours"], ["cited", "held by published work, with at most ideas of ours beside it", "published"], ["short", "held short of the goal", "short of the goal"], ["idea", "held by an idea", "idea"], ["carried", "carried", "carried"], ["", (list(D.verdicts).find((v) => v.id === "carried")?.text ?? "served by a design that relies on less, with no design of its own written here"), "carried"], ["dominated", "dominated in bytes and rung by a named design", D.cells.some((c) => c.by_estimate) ? "dominated (≈ estimate)" : "dominated"], ["priced", "priced by a bound", "priced"], ["barred", "barred by an attack or a theorem", "barred by attack or theorem"], ["unproved", "barred for key-free proofs", "for key-free proofs"], ["open", "open"], ["empty", "held, but not for this need", "not for this need"], ["void", "the answers exclude each other", "void"]];
const chip = (s, label) => '<button class="chip ' + (own(s) ? tone(s) + " ours" : s.kind) + (idea(s) ? " idea" : "") + '" data-c="scheme:' + s.id + '">' + icon(s) + esc(label ?? s.name) + "</button>";
const wall = (b) => '<button class="chip wall" data-c="bound:' + b.id + '">' + rich(b.name) + "</button>";
