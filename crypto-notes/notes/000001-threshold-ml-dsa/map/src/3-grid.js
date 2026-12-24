// The atlas: one tile for each cell, with nested questions along the rows and the columns.
// Where each cell is drawn. The place follows its answers, with a few questions folded into the heads of others.
const G = { rows: [...D.grid.rows], cols: [...list(D.grid.cols)] }, DRAWN = [...D.cells];
for (const c of D.cells) c.pos = { ...c.at };
if (!G.cols.length) {   // a tree has no columns, so the question on who must be honest is laid across
  G.cols = G.rows.filter((x) => Q.get(x).options.some((o) => o.bears)).slice(0, 1);
  G.rows = G.rows.filter((x) => x !== G.cols[0]);
}
for (const q of D.questions) for (const o of q.options) if (o.id.includes("+")) {   // an option that joins others is named by them, and stands after the first
  const parts = o.id.split("+").map((x) => q.options.find((y) => y.id === x)).filter(Boolean);
  const words = [...new Set(parts.map((x) => x.parent ?? short(x)))];
  o.name = o.short = words.length > 2 ? "any test" : words.join(" or ").length > 24 ? parts.map((x) => x.id).join(" or ") : words.join(" or "); o.after = parts.at(-1)?.id;
}
function fold(up, down, name) {
  const q = { ...SHOWN.get(up), options: [], with: SHOWN.get(up).with ?? down };
  for (const o of SHOWN.get(up).options) {
    q.options.push(o);
    for (const k of Q.get(down).options) q.options.push({ ...k, id: o.id + "|" + k.id, name: name(o, k), short: name(o, k), gloss: o.name, after: undefined, kin: o.after ?? o.kin ?? o.id });
  }
  for (const c of D.cells) if (typeof c.pos[up] === "string" && typeof c.pos[down] === "string") { c.pos[up] += "|" + c.pos[down]; delete c.pos[down]; }
  SHOWN.set(up, q); G.rows = G.rows.filter((x) => x !== down || D.cells.some((c) => x in c.pos));
}
const SHOWN = new Map(Q), shownOption = (q, o) => SHOWN.get(q).options.find((x) => x.id === o);
if (D.questions.some((q) => q.side)) {
  const under = (q) => Object.keys(Q.get(q).only ?? {}), used = (q) => D.cells.filter((c) => q in c.at).length, [first, second] = G.rows;
  if (under(second).join() === first && Q.get(second).side === Q.get(first).side) fold(first, second, (o, k) => short(o) + ": " + k.name);
  G.rows = [G.rows[0], ...G.rows.slice(1).sort((x, y) => used(y) - used(x))];
  for (const q of [...G.rows.slice(3)]) if (under(q).length === 1 && G.rows.indexOf(under(q)[0]) === 2) fold(under(q)[0], q, (o, k) => short(o) + ", " + short(k) + " sign");
  for (const q of G.rows.slice(3)) if (D.cells.some((c) => q in c.pos && G.rows[2] in c.pos)) fold(G.rows[2], q, (o, k) => short(o).replace(/ sign$/, "") + "; " + short(k).replace(/^an? /, ""));
}
for (const [id, q] of SHOWN) { const at = (o) => (o.after ? q.options.findLastIndex((x) => x.id.split("|")[0] === o.after) + 0.5 + o.id.length / 1e3 : q.options.indexOf(o)); SHOWN.set(id, { ...q, options: [...q.options].sort((x, y) => at(x) - at(y)) }); }
if (D.corner) {   // the corner that FROST holds is drawn as a last, narrow column
  const q = G.cols[0], last = Q.get(q).options.at(-1).id;
  SHOWN.get(q).options.push({ id: "corner", name: "FROST's corner", short: "FROST's corner", count: "in kB and ms", gloss: D.corner.line, narrow: true });
  for (const x of D.corner.cells) { const base = C.get(x.row + "." + last); if (!base) continue;
    const c = { id: "corner." + x.row, star: base, nearest: x.best, at: base.at, pos: { ...base.pos, [q]: "corner" }, verdict: x.verdict, force: x.force, say: x.say, brief: x.brief, note: D.corner.line, link: D.corner.link, region: base.region, size: base.size,
      bounds: list(x.bounds).map((id, i) => ({ ...base.bounds.find((y) => y.id === id), id, named: i + 1, whole: x.verdict === "barred", force: x.force ?? base.bounds.find((y) => y.id === id)?.force ?? B.get(id)?.force })) };
    C.set(c.id, c); DRAWN.push(c); }
}
const order = (qs) => (a, b) => { for (const q of qs) { const k = (p) => (q in p ? SHOWN.get(q).options.findIndex((o) => o.id === p[q]) : 999), d = k(a) - k(b); if (d) return d; } return 0; };
/** The answers of a cell to some questions; an answer that lists several options gives several paths. */
const cut = (cell, qs) => qs.filter((q) => q in cell.pos).reduce((ps, q) => ps.flatMap((p) => list(cell.pos[q]).map((o) => ({ ...p, [q]: o }))), [{}]);
const inside = (a, b) => Object.entries(a).every(([q, o]) => b[q] === o), distinct = (ps) => [...new Map(ps.map((p) => [JSON.stringify(p), p])).values()];
const finest = (ps, qs) => distinct(ps).filter((p, _, all) => !all.some((x) => x !== p && inside(p, x))).sort(order(qs));
/** Runs of neighbours that agree on the first k + 1 questions. */
function runs(ps, qs, k) {
  const key = (p) => qs.slice(0, k + 1).map((q) => p[q] ?? "").join("|"), out = [];
  ps.forEach((p, i) => { const l = out[out.length - 1]; if (l && l.key === key(p)) l.n++; else out.push({ key: key(p), from: i, n: 1, p }); });
  return out;
}
/** Rows and columns come from the cells. Rows that another question splits get heads of their own. */
function layout(fix) {
  const rq = G.rows, cq = G.cols, live = DRAWN.filter((c) => !fix || !(fix[0] in c.pos) || list(c.pos[fix[0]]).includes(fix[1]));
  const of = (r) => live.filter((c) => cut(c, rq).some((p) => inside(p, r)));   // a cell that leaves a question out serves all its answers
  const rows = finest(live.filter((c) => c.verdict !== "void").flatMap((c) => cut(c, rq)), rq), mine = rows.map(of);
  const kind = mine.map((cs) => cq.find((q) => cs.some((c) => q in c.pos)) ?? ""), main = [...new Set(kind)].filter(Boolean).sort((a, b) => kind.filter((k) => k === b).length - kind.filter((k) => k === a).length)[0];
  const colsOf = (k) => finest(mine.filter((_, i) => kind[i] === k).flat().flatMap((c) => cut(c, cq)).filter((p) => !fix || !(fix[0] in p) || p[fix[0]] === fix[1]), cq);
  const sets = new Map([...new Set(kind)].map((k) => [k, colsOf(k)])), cols = [...(sets.get(main) ?? [])], n = Math.max(3, ...[...sets.values()].map((x) => x.length));
  while (cols.length < n) cols.push({});
  const pick = (cs, p) => p && cs.filter((c) => cut(c, cq).some((x) => inside(x, p))).sort((a, b) => Object.keys(b.pos).length - Object.keys(a.pos).length)[0];
  const out = { rows: [], heads: [], other: [], across: [], cell: [], cols, qs: cq.filter((q) => cols.some((p) => q in p)) };
  const last = (r) => rq.filter((q) => q in r).pop(), parent = (r) => Object.fromEntries(Object.entries(r).filter(([q]) => q !== last(r)));
  for (let i = 0; i < rows.length; i++) {
    const beside = rows.some((r, j) => kind[j] === main && r[rq[0]] === rows[i][rq[0]]);   // its region has columns, so a cell with none runs across them
    let k = 1;   // rows that no column splits are laid side by side
    while (!kind[i] && !beside && k < n && i + k < rows.length && !kind[i + k] && last(rows[i + k]) === last(rows[i]) && JSON.stringify(parent(rows[i + k])) === JSON.stringify(parent(rows[i]))) k++;
    const q = last(rows[i]), turn = !kind[i] && !beside && Object.keys(rows[i]).length > 1 && (k > 1 || out.across[out.across.length - 1] === q);
    if (turn) {
      out.rows.push(parent(rows[i])); out.across.push(q); out.other.push(true); out.heads.push(rows.slice(i, i + k).map((r) => ({ [q]: r[q] })));
      out.cell.push(cols.map((_, j) => (j < k ? pick(mine[i + j], {}) : undefined))); i += k - 1;
    } else {
      out.rows.push(rows[i]); out.across.push(null); out.other.push(!!kind[i] && kind[i] !== main && kind[i] !== kind[i - 1]); out.heads.push(sets.get(kind[i]));
      out.cell.push(cols.map((_, j) => (!kind[i] && beside && Object.values(cols[j]).includes("corner") ? undefined : pick(mine[i], sets.get(kind[i])[!kind[i] && beside ? 0 : j]))));
    }
  }
  out.rows.forEach((_, i) => {   // a short row of single cells moves into the free columns of the rows below it
    const mine = out.heads[i], next = out.heads[i + 1], below = out.heads.filter((h) => h === next).length;
    if (!out.across[i] || !out.other[i + 1] || out.across[i + 1] || mine.length > below * (cols.length - next.length)) return;
    const wider = [...next];
    mine.forEach((p, x) => { const j = next.length + Math.floor(x / below); out.cell[i + 1 + (x % below)][j] = out.cell[i][x]; (wider[j] ??= { [out.across[i]]: [], stacked: true })[out.across[i]].push(Object.values(p)[0]); });
    out.heads = out.heads.map((h) => (h === next ? wider : h)); out.gone = i;
  });
  if (out.gone != null) for (const k of ["rows", "heads", "other", "across", "cell"]) out[k].splice(out.gone, 1);
  return tighten(out, last, parent);
}
/** Questions that split only some columns would leave long empty runs, so their rows are folded. */
function tighten(L, last, parent) {
  const rq = G.rows, out = { ...L, rows: [], heads: [], other: [], across: [], cell: [], label: new Map(), note: [] }, same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const push = (row, head, other, across, cell, note) => { out.rows.push(row); out.heads.push(head); out.other.push(other); out.across.push(across); out.cell.push(cell); out.note.push(note); };
  const uses = (is, q) => new Set(is.flatMap((i) => L.cell[i].map((c, j) => (c && q in c.pos ? j : -1)).filter((j) => j >= 0)));
  for (const top of runs(L.rows, rq, 0)) {
    const is = Array.from({ length: top.n }, (_, k) => top.from + k), q = last(L.rows[top.from]), plain = is.every((i) => !L.other[i] && !L.across[i] && L.heads[i] === L.heads[0]);
    const at = plain && is.every((i) => last(L.rows[i]) === q && Object.keys(L.rows[i]).length > 2) ? uses(is, q) : new Set(), opts = SHOWN.get(q).options.filter((o) => is.some((i) => L.rows[i][q] === o.id));
    if (at.size === 1 && opts.length <= L.cols.length && top.n > 6) {   // one column alone is split: its question goes across, and the other columns share one row
      const [j0] = at, heads = opts.map((o) => ({ [q]: o.id })), ups = distinct(is.map((i) => parent(L.rows[i])));
      ups.forEach((p, k) => push(p, heads, !k, null, L.cols.map((_, j) => { const i = is.find((x) => j < opts.length && same(parent(L.rows[x]), p) && L.rows[x][q] === opts[j].id); return i == null ? undefined : L.cell[i][j0]; }), k ? null : L.cols[j0]));
      const rest = [...new Set(is.flatMap((i) => L.cell[i].filter((c, j) => c && j !== j0)))];
      for (let k = 0; k < rest.length; k += L.cols.length) { const part = rest.slice(k, k + L.cols.length);
        push({ [rq[0]]: L.rows[top.from][rq[0]] }, part.map((c) => Object.fromEntries(Object.entries(c.pos).filter(([a]) => a !== rq[0]))), true, "", L.cols.map((_, j) => part[j])); }
      continue;
    }
    for (let a = 0; a < is.length; ) {   // two questions under one parent that split different columns share their rows
      let b = a; while (b < is.length && same(parent(L.rows[is[b]]), parent(L.rows[is[a]]))) b++;
      const kin = is.slice(a, b), qs = [...new Set(kin.map((i) => last(L.rows[i])))], sets = qs.map((x) => kin.filter((i) => last(L.rows[i]) === x)), cols = qs.map((x, k) => uses(sets[k], x));
      if (plain && qs.length === 2 && ![...cols[0]].some((j) => cols[1].has(j))) {
        const [big, small] = cols[0].size >= cols[1].size ? [0, 1] : [1, 0];
        if (sets[small].length <= sets[big].length) {
          sets[big].forEach((i, k) => push(L.rows[i], L.heads[i], false, null, L.cell[i].map((c, j) => { if (!cols[small].has(j)) return c; const x = L.cell[sets[small][Math.min(k, sets[small].length - 1)]][j];
            if (x && qs[small] in x.pos) out.label.set(x, list(x.pos[qs[small]]).map((o) => short(shownOption(qs[small], o))).join(" or ")); return x; })));
          a = b; continue;
        }
      }
      kin.forEach((i) => push(L.rows[i], L.heads[i], L.other[i], L.across[i], L.cell[i])); a = b;
    }
  }
  return out;
}
const joined = (L) => { const one = new Map(); L.cell = L.cell.map((row) => row.map((c) => (c?.tile ? one.get(c.tile) ?? (one.set(c.tile, c), c) : c))); return L; };
let L = joined(layout());
const WHOLE = L;
/** The last question of the columns can be fixed to one answer, which widens the tiles. */
const foldable = () => { const q = WHOLE.qs[WHOLE.qs.length - 1]; return WHOLE.qs.length > 1 && WHOLE.cols.every((p) => q in p) ? q : null; };
const where = (cell, as = rich) => Object.entries(cell.pos).map(([q, o]) => list(o).map((x) => as(short(shownOption(q, x)))).join(" or ")).join("; ");
const bare = (s) => esc(s.replace(/\\math[a-z]+|[$\\{}]/g, ""));

/** Under another measure a cell still prices the form that is filed in it, and not a form of another cell. */
const same2 = (a, b) => list(a).join() === list(b).join();
/** One rule picks the first entry of a tile, at each size and in each measure. */
const LEAD = "A tile leads with the design that the written map names. Under a need, or if that one has no figure here, the lowest whole price with a proof or a paper goes first, as in the rule for first place.";
const without = (keys, f) => { const was = st; st = { ...st }; keys.forEach((k) => delete st[k]); try { return f(); } finally { st = was; } };
const unsorted = holders;
let found = new WeakMap();   // the rows of a cell are asked for many times in one drawing
function byBytes(cell, all) {
  const k = !!all + JSON.stringify(st), m = found.get(cell) ?? found.set(cell, new Map()).get(cell);
  if (!m.has(k)) { if (m.size > 24) m.clear(); m.set(k, leadFirst(cell, all)); }
  return [...m.get(k)];
}
/** Ideas stand last, in the order in which the written map names them. */
function named(cell, all) {
  const order = [cell.first, cell.second, ...list(cell.entries).filter((e) => e.show).map((e) => e.scheme)], at = (h) => (order.includes(h.s.id) ? order.indexOf(h.s.id) : 99), rows = unsorted(cell, all);
  return [...rows.filter((h) => !idea(h.s)), ...rows.filter((h) => idea(h.s)).sort((a, b) => at(a) - at(b))];
}
function leadFirst(cell, all) {
  const rows = named(cell, all);
  if (!st.n || st.y || !cell.entries || (filtered() && !(all && beyond(cell)))) return rows;
  const home = without(["n", "rely", "ck", "who", "f"], () => named(cell, all));
  if (same2(sizeOf(cell), cell.size)) return home;
  const h = rows.find((x) => x.s === home[0]?.s);
  return h && ((h.p && !h.p.near) || !rows[0].p || (h.p && rows[0].p.near)) ? [h, ...rows.filter((x) => x !== h)] : rows;
}
/** A stock verifier reads one ML-DSA-65 signature, whatever the group. */
function stockRead(cell, h) {
  if (st.y !== "verify-bytes" || (h.p && !h.p.near) || briefCard(h.s) || idea(h.s)) return h;
  const reads = list(h.s.costs).filter((c) => c.what === "verify-bytes"), by = list(h.s.attrs?.verifier).join();
  if (by !== "v-one-key" && !(own(h.s) && !/list|proof|own/.test(by.replace("member-list", "")) && reads.length && reads.every((c) => c.value === 3309))) return h;
  const e = list(cell.entries).find((x) => x.scheme === h.s.id), rows = list(h.s.costs), b = without(["y"], () => byBytes(cell, true).find((x) => x.s === h.s)?.p);
  if (/ML-DSA-(44|87)|Falcon|HAWK|\d+-bit/.test([h.s.must, e?.tag, e?.level, b?.tag, ...rows.filter((c) => !c.other).map((c) => c.tag)].join()) || !(own(h.s) || rows.some((c) => c.what === "verify-bytes" && c.value === 3309))) return h;
  const [t, n] = sizeOf(cell);
  return { ...h, p: { what: st.y, value: 3309, t, n, f: b?.near ? undefined : b?.f, how: "cited", filled: true, tag: (own(h.s) && b?.near && (b.t !== t || b.n !== n) && at(b) && "priced at " + at(b)) || undefined, short: b?.short, apart: !b || b.apart || b.near || b.least, pair: e?.rung } };
}
let firstAt = {};
const firstNow = () => { const k = JSON.stringify(st); if (firstAt.k !== k) { const x = (firstAt = { k }); x.id = Need.first(); firstAt = x; } return firstAt.id; };   // the key is set first, since the answer asks for the tiles
const FIELD = { "bytes-online": (e) => e.online ?? (e.what === "bytes-online" ? e.bytes : null), "rounds-online": (e) => e.rounds, "verify-bytes": (e) => e.reads ?? (e.what === "verify-bytes" ? e.bytes : null) };
holders = function (cell, all = false) {
  const rows = byBytes(cell, all).map((h) => stockRead(cell, h)), lead = () => (filtered() && !(all && beyond(cell)) ? undefined : without(["y", "n", "rely", "ck", "who", "f"], () => byBytes(cell, all))[0]?.s);
  if (st.y === "verify-bytes" && !all && filtered()) {   // all stock signatures weigh the same, so the order of bytes sent decides
    const home = without(["y"], () => byBytes(cell, all));
    rows.push(...home.filter((h) => !rows.some((r) => r.s === h.s)).map((h) => stockRead(cell, { ...h, p: undefined })).filter((h) => h.p));
    const g = rows.find((r) => r.s === home[0]?.s), top = rows.find((r) => r.s.id === firstNow()), h = top?.p && !top.p.near && top.p.value === g?.p?.value ? top : g;   // a tie goes to the answer's first place
    if (h?.p && !h.p.near && !(rows[0].p?.value < h.p.value)) return [h, ...rows.filter((r) => r !== h)];
  }
  const away = (r) => r?.p?.near || (r?.p?.filled && /^priced at/.test(r.p.tag ?? "")), first = (hs, head, here) => { const x = lead(), h = hs.find((r) => r.s === x && r.p && !(here && away(r))) ?? head ?? here; return h ? [h, ...hs.filter((r) => r !== h)] : hs; };
  if (!st.y || !cell.entries || (!all && filtered())) return rows;
  if (!same2(sizeOf(cell), cell.size)) { const h = rows.find((r) => r.s === lead());   // a figure from another size yields to one at this size, and a stock read filled in for a design of ours counts at the size of its price
    return first(rows, undefined, away(h) ? leading(rows) ?? rows.find((r) => r.p && !away(r) && !r.p.short && /ours|published/.test(r.s.kind)) : undefined); }
  const mine = rows.map((h) => { const e = cell.entries.find((x) => x.scheme === h.s.id), value = e && FIELD[st.y](e);
    if (!e) return h;
    if (value == null) return h.p && !(h.p.whole != null && e.what === "bytes-later" && h.p.whole !== e.bytes) && (h.p.t == e.t && h.p.n == e.n || !h.p.near || e.bytes == null && !e.tag) ? h : { ...h, p: undefined };
    const { t, n, f, long, apart, ours, level, short } = e, online = st.y === "bytes-online", cited = !online && [...list(h.s.costs), ...list(h.s.stated).filter((c) => !c.t && !c.n).map((c) => ({ ...c, t, n }))].some((c) => c.what === st.y && c.how === "cited" && c.t == t && c.n == n && Math.abs(c.value - value) <= 0.01 * value && !/our sum/.test(c.tag ?? ""));   // a cited figure is no sum of ours
    const tag = cited ? e.tag?.split("; ").filter((x) => !/our sum/.test(x)).join("; ") : online && e.online_how === "cited" ? e.tag?.replace(/(^|; )our sum(?=;|$)/, "").replace(/^; /, "") : e.tag, same = h.p && h.p.t == t && h.p.n == n && h.p.value === value;
    return { ...h, p: { what: st.y, value, t, n, f, tag, long: cited && /our sum/.test(long ?? "") ? undefined : long, apart, level, short, how: cited || (online && e.online_whole) ? "cited" : same ? h.p.how : (online && e.online_how) || e.how, ours: cited || (online && e.online_how === "cited") ? undefined : same ? h.p.ours : ours, least: online && !e.online_whole && !/online/.test(tag ?? "") ? e.least : undefined, pair: e.rung, near: !e.on_size || !!e.passive, off: !e.on_size } }; }).map((h) => stockRead(cell, h));
  const late = (h) => +(h.s.kind === "classical") + 2 * idea(h.s), y = st.y;
  delete st.y; const home = byBytes(cell, all).map((h) => h.s); st.y = y;   // with no figure to order them, the rows keep the order of the map
  mine.sort((a, b) => +!whole(a) - +!whole(b) || late(a) - late(b) || +!a.p - +!b.p || (a.p ? +!!a.p.short - +!!b.p.short || +!!a.p.near - +!!b.p.near || a.p.value - b.p.value : 0) || home.indexOf(a.s) - home.indexOf(b.s));
  return first(mine, leading(mine));
};
/** The size that the heads of row and column state for a cell, and the size of a figure where it is another. */
let asks = {};
const resized = (id) => { const k = JSON.stringify(st); if (asks.k !== k) asks = { k }; return (asks[id] ??= option(G.cols[0], id)?.many?.[1] !== size()[1]); };   // the head of a column keeps its own size among as many holders as the sentence names
const framed = (cell) => ("travel" in cell.at || "merge" in cell.at ? (filtered() ? sizeOf(cell) : cell.size) : cell.at.size === "few" || otherSize(cell) ? option("size", cell.at.size).size : !cell.column ? sizeOf(cell) : resized(cell.at[G.cols[0]]) ? size() : cell.column.slice(0, 2));
const commas = (x) => x.replace(/\d{4,}/g, (g) => (+g).toLocaleString("en-US"));
const offSize = (cell, p) => { const [t, n] = framed(cell) ?? []; return p && (p.t || p.n) && !(p.value === 3309 && p.what === "verify-bytes") && ((p.t && p.t !== t) || (p.n && p.n !== n) || !p.t || !p.n) ? commas(at(p)) : ""; };
const sz = (x) => (x ? '<small class="sz">' + esc(x) + "</small>" : "");
const SHORT = "short of the goal";
/** Under a need, why the first entry of a lit tile cannot take first place. */
function aloof(cell, { s, p }) {
  if (!filtered() || (s.id === leadId && kept(cell)[0]?.s === s) || beyond(cell) || !/held|cited/.test(seen(cell)) || s.kind === "classical" || Need.cheapest([s])) return "";
  if (st.y) p = without(["y"], () => byBytes(cell).find((h) => h.s === s)?.p) ?? p;
  return !p ? "no price" : p.short ? SHORT : /passive/.test(p.tag ?? "") ? "passive" : offLevel(s, p) ? "other level" : offSize(cell, p) ? "other size" : p.least || p.near ? "part priced" : own(s) && p.how === "estimated" ? "an estimate" : without(["y"], () => Need.bar(s)).split(/[,;] /)[0] || "on a condition";
}
/** The first entry of a cell in the same row that relies on less, stands on no farther rung and sends a fifth less at the same size. */
function lesser(cell, head) {
  const q = G.cols[0], k = (c) => Q.get(q).options.findIndex((o) => o.id === c.at[q]), far = (h) => (rungs(h.s, h.p) ?? []).filter((x) => x !== "–").sort().pop() ?? "9";
  if (filtered() || st.y || !head.p || head.p.least || head.s.must || briefCard(head.s) || k(cell) < 0 || unmet(cell, head)) return;
  return D.cells.filter((c) => force(c) === "held" && k(c) > k(cell) && Object.keys({ ...c.at, ...cell.at }).every((a) => a === q || c.at[a] === cell.at[a])).map((c) => ({ ...kept(c)[0], c }))
    .filter((h) => h.s && h.s !== head.s && whole(h) && own(h.s) && h.p.t === head.p.t && h.p.n === head.p.n && h.p.value <= 0.8 * head.p.value && far(h) <= far(head)).sort((a, b) => a.p.value - b.p.value)[0];
}

/** The margin on a tile; brackets mark the row of a related form. */
const deficit = (s) => { const u = under(s, true); return u ? '<i class="mg" title="' + esc(cap(u.say)) + '">' + (u.lent ? "(−" + Math.round(-u.bits) + ")" : "−" + Math.round(-u.bits)) + "</i>" : ""; };
/** Whose work holds a cell. It follows what stands in the cell, and not the price that orders it. */
VERDICTS.splice(2, 0, ["both", "held by published work and by a main design of ours", "both"]);
function camp(cell) {
  const v = seen(cell);
  if (v !== "held" && v !== "cited") return v;
  const hs = kept(cell), mine = hs.some((h) => own(h.s) && firm(h.s) && !h.p?.short);
  return !hs.some((h) => h.s.kind === "published") && (!hs.length || hs.some((h) => h.s.kind !== "classical")) ? "held" : mine && (!cell.as_published || filtered()) ? "both" : "cited";
}
const mixed = (cell) => camp(cell) === "both";
const lights = (v) => st.only === v || (v === "both" && ["held", "cited"].includes(st.only));
function picked(cell) { return lights(camp(cell)); }
/** A text for a small tile, with the shorter forms that stand in where it has no room. */
const clause = (t) => { const c = /^[^;,(]+(?=[;,] | \()/.exec(t ?? "")?.[0]; return c ? rich(c.trim()) + "<sup>†</sup>" : ""; };
const fitting = (cell, last = "") => ' data-alt="' + esc(JSON.stringify([cell.brief && rich(cell.brief), clause(cell.say)].filter(Boolean).concat(last))) + '"';
const ourSigma = (s, p) => /^our/.test(ourSum(s, p)) || (s.kind === "published" && /our sum/.test(p?.tag ?? ""));
/** Where a published form does not meet its column, the words of its card that say so. */
function unmet(cell, { s, p }) {
  if (s.kind !== "published" || briefCard(s)) return "";
  const e = list(cell.entries).find((x) => x.scheme === s.id), tag = (e && (!p || p.filled || (e.t == null && e.n == null) || (p.t == e.t && p.n == e.n)) ? e.tag : p?.tag) ?? "";
  const pick = (t) => (t ?? "").split("; ").filter((x) => /^enclave$|not covered$|^passive(, ML-DSA-\d+)?$|^ML-DSA-\d+, passive$/.test(x)).join("; ");
  return pick(tag) || (st.y && /passive/.test(pick(e?.tag)) ? pick(e.tag) : "");
}
const fixedSet = (s) => own(s) && /fixed (set|signers)|serves only/.test([s.cond, s.catch].join());
/** What a tile must show beside its price: the condition, or a cost that the bytes leave out and that outweighs them. */
function must(cell, { s, p }) {
  if (idea(s)) return "";
  if (unmet(cell, { s, p })) return unmet(cell, { s, p });
  const e = p && list(cell.entries).find((x) => x.scheme === s.id && x.bytes === p.value), row = e ? extrasOf(s, { ...e, value: e.bytes }) : p, of = (k) => row?.[k], bytes = MEASURES["bytes-later"].show;   // the cell's own entry goes first, as on the card
  const mine = st.y && list(cell.entries).find((x) => x.scheme === s.id && same2(sizeOf(cell), cell.size)), sent = st.y && own(s) && !s.must ? without(["y"], () => byBytes(cell, !filtered() || beyond(cell)).find((h) => h.s === s)?.p) : p, filed = e || mine || list(cell.entries).find((x) => x.scheme === s.id && x.must && x.bytes === sent?.value);
  const anew = mine ? extrasOf(s, { ...mine, value: mine.bytes }).reads_new : st.y && !otherForm(cell, s) && list(s.costs).find((x) => x.reads_new != null && !x.other && x.t === p?.t && x.n === p?.n)?.reads_new;
  const bound = (own(s) && filed?.must) || s.must;   // a condition of the form that is filed here, or priced at this size
  if (anew && !briefCard(s) && (st.y === "verify-bytes" || (!s.must && anew > 1e4))) return [bound, bytes(anew) + " read for a new key"].filter(Boolean).join("; ");
  if (st.y === "verify-bytes" && own(s) && /certified-key|member-list/.test(list(s.attrs?.verifier).join()) && !list(s.attrs.verifier).includes("v-one-key")) return [bound, "new key not priced here"].filter(Boolean).join("; ");
  return (bound && plain(bound))?.replace(/\ball (\d+)\b/, (g, k) => (own(s) && p?.n && +k !== p.n ? "all N" : g)).replace(/^.* among (\d+)$/, (g, k) => (p?.n && +k !== p.n ? "" : g)) ?? (st.y ? "" : of("reads_new") > 1e4 ? (fixedSet(s) ? "fixed signers; " : "") + bytes(of("reads_new")) + " read for a new key" : [of("store") > 1e8 && bytes(of("store")) + " stored", of("work") >= 1e3 && MEASURES["cpu-party"].show(of("work")) + " of work"].filter(Boolean).join("; "));
}
const powers = (x) => esc(x).replace(/\b2\^(\d+)/g, "2<sup>$1</sup>");
const crowded = (hs) => hs[0]?.s.kind === "published" && hs.filter((h) => h.s.kind === "published").length > 20;

let terse = false, across = 170, dense = false, twoLines = false, leadCell = null, leadId = null;
function strip(rows, what, head) {
  const priced = [head, ...rows.filter((r) => r !== head)].filter((r) => r.p);
  if (!head.p) return '<span class="strip"></span>';
  const x = (r) => (pos(what, r.p.value) * 100).toFixed(1) + "%";
  return '<span class="strip"><b style="width:' + x(priced[0]) + '"></b><svg style="left:' + x(priced[0]) + '" viewBox="0 0 12 12">' + glyph(head.s, 6, 6, 4.6) + "</svg>" + priced.slice(1, 26).map((r) => '<i class="' + (r.s.kind === "ours" ? tone(r.s) : "pub") + (r.p.near ? " near" : "") + '" style="left:' + x(r) + '" title="' + esc(r.s.name + ", " + (r.p.least ? "≥ " : "") + MEASURES[what].show(r.p.value)) + '"></i>').join("") + "</span>";
}
/** The bounds that name a barred tile: those that the atlas names, else those that cover the cell. */
const naming = (cell, v) => { const own = force(cell) === v ? list(cell.bounds).filter((x) => x.named && B.has(x.id)).sort((a, b) => a.named - b.named).map((x) => B.get(x.id)) : []; return own.length ? own : (force(cell) === v ? Need.walls(cell) : raised(cell)).filter((w) => w.as === v).map((w) => w.b); };
const beside = (hs, head) => { const n = hs.filter((h) => h !== head && h.s.kind === "published").sort((a, b) => (a.s.lead ?? 3) - (b.s.lead ?? 3) || +!a.p - +!b.p); return n.length ? '<span data-alt="' + esc(JSON.stringify(["; " + esc(short(n[0].s)), ""])) + '">; ' + n.slice(0, 2).map((h) => esc(short(h.s))).join(", ") + "</span>" : ""; };
/** The design that the words of a dominated cell name. */
const briefed = (c) => S.get(list(c.beaten_by).find((i) => S.has(i) && c.brief.toLowerCase().includes(short(S.get(i)).toLowerCase().split(/[ ,]/)[0])));
/** A design that beats the cell's own, or that relies on less and sends less. */
function rival(cell, head, status) {
  const given = !filtered() && !st.y && same2(sizeOf(cell), cell.size) && cell.best_carried, less = !given && force(cell) === "held" ? lesser(cell, head) : undefined;
  if (less && must(cell, head)) status = [status, must(cell, head).split("; ")[0]].filter(Boolean).join("; ");
  const beaten = force(cell) === "dominated", x = beaten ? list(cell.beaten_by).map((i) => S.get(i)).find((s) => s && s !== head.s) : given ? S.get(given.scheme) : less?.s;
  const cost = given?.bytes ?? less?.p.value, bytes = !beaten && cost ? " " + MEASURES["bytes-later"].show(cost) : "", say = (beaten ? (cell.by_estimate ? "≈ " : "") + (st.y ? "beaten in bytes sent by " : "beaten by ") : head.p?.short ? "" : "less via ") + esc(x ? short(x) : "") + (!beaten && head.p?.short ? " meets it at" : "") + (beaten && offSize(cell, head.p) && cell.size ? " at " + cell.size.join(" of ") : ""), note = (less ? must(less.c, less) || caveat(less.p) || less.s.cond : x?.must || x?.cond) ? "<sup>†</sup>" : "";
  return !x || (beaten && cell.size && !same2(sizeOf(cell), cell.size)) ? "" : '<span class="c rival"><u data-alt="' + esc(JSON.stringify([(status && status + "; ") + say.replace(/ at$/, "") + note, (status && status + "; ") + say.replace(/ at$/, "").replace("beaten by", "by").replace(/beaten in bytes sent by (.*)/, "$1 sends less") + note, say.replace(/ at( \d+ of \d+)?$/, "").replace("beaten by", "by").replace(/beaten in bytes sent by (.*)/, "$1 sends less") + "<sup>†</sup>"])) + '">' + (status && status + "; ") + say + bytes + note + "</u>" + deficit(x) + "</span>";
}
/** A cell with many published schemes names those that the notes print there, cheapest first. */
function crowd(cell, hs, head, status) {
  const named = hs.filter((h) => h !== head && h.p && h.s.kind === "published" && list(cell.entries).some((e) => e.show && e.scheme === h.s.id)).sort((a, b) => a.p.value - b.p.value);
  const say = (k) => (status && "<u>" + status + ";</u> ") + named.slice(k).map((h) => esc(list(cell.entries).find((e) => e.scheme === h.s.id).name)).join(", ") + " +" + (hs.length - 1 - named.length + k);
  return '<span class="c crowd"><span data-alt="' + esc(JSON.stringify([say(1), say(2)])) + '">' + say(0) + "</span></span>";
}
/** The second line of a tile: the best published scheme of the cell, or the best of ours under a published one. */
function second(cell, hs, head, m) {
  const shown = (h) => list(cell.entries).some((e) => e.show && e.scheme === h.s.id), rest = hs.filter((h) => h !== head && (h.p || shown(h)));
  const first = (k) => rest.filter((h) => h.s.kind === k).sort((a, b) => +!a.p - +!b.p || (k === "ours" ? +!shown(a) - +!shown(b) : 0) || +!!a.p?.near - +!!b.p?.near || (a.s.lead ?? 3) - (b.s.lead ?? 3))[0];
  const papers = hs.filter((x) => x !== head && x.s.kind === "published").sort((a, b) => (a.s.lead ?? 3) - (b.s.lead ?? 3) || +!a.p - +!b.p);
  if (head.s.kind === "published" && !first("ours") && papers.length > 2) return '<span class="c t-plain" title="' + esc(papers.map((x) => x.s.name).join(", ")) + '">' + icon(papers[0].s) + '<span data-alt="' + esc(JSON.stringify([2, 1].map((k) => papers.slice(0, k).map((x) => esc(short(x.s))).join(", ")))) + '">' + papers.slice(0, 3).map((x) => esc(short(x.s))).join(", ") + "</span></span>";
  const named = rest.find((x) => x.s.id === (cell.paper?.scheme ?? cell.paper));
  const h = (cell === leadCell && rest.find((x) => x.s.id === leadId)) || (head.s.kind === "ours" ? named ?? first("published") ?? first("ours") : first("ours") ?? first("published"));   // the outlined tile names the first place
  return !h ? '<span class="c"></span>' : '<span class="c ' + (own(h.s) ? tone(h.s) : "t-plain") + '" title="' + esc(plain([h.s.name, caveat(h.p)].filter(Boolean).join(", "))) + '">' + icon(h.s) + "<span" + (idea(h.s) ? ' class="idea"' : "") + ">" + esc(short(h.s)) + "</span><em" + (h.p?.near || h.p?.short || idea(h.s) ? ' class="near"' : "") + ">" + (idea(h.s) ? "idea" : h.p ? (h.p.least ? "≥ " : "") + m.show(h.p.value) + (ourSigma(h.s, h.p) ? "<sup>Σ</sup>" : caveat(h.p) ? "<sup>†</sup>" : "") : "") + "</em>" + (h.p?.value < head.p?.value || (cell === leadCell && h.s.id === leadId) ? deficit(h.s) : "") + "</span>";   // a cheaper runner-up shows its margin
}
/** Neighbours that hold no scheme and share verdict, reason and bound are one stretch of the map. A barred or unproved corner cell need not share the reason of its base. */
const twin = (a, b) => !!b && a !== b && ["barred", "unproved", "open", "dominated", "void"].includes(seen(a)) && seen(a) === seen(b) && force(a) === seen(a) && force(b) === seen(b) && !onTop(a).length && !onTop(b).length &&
  (a.say === b.say || (b.star === a && HARD.includes(seen(a)))) && beyond(a) === beyond(b) && !list(a.aside).length && !list(b.aside).length && !lenders(a).length && !lenders(b).length && naming(a, seen(a))[0] === naming(b, seen(b))[0];
/** Where no main design meets the goal of a cell that is partly barred for key-free proofs, the bound and its count stand above the entry. */
const overhead = (cell) => { const x = /idea|short/.test(force(cell)) && cell.floor?.say && list(cell.bounds).find((y) => y.named && y.id === cell.floor.bound && y.force === "barred for proofs" && /-free proofs/.test(B.get(y.id)?.kind ?? "")); return x ? { b: B.get(x.id), say: plain(cell.floor.say) } : undefined; };
const overLine = (o) => { const kind = /\S+-free proofs/.exec(o.b.kind)[0], brief = o.say.replace(/ attempts or more.*/, "+ attempts"); return esc(kind + ": " + brief); };
/** The holders as a tile shows them: the outlined tile leads with the first place, and a cell that others carry or beat names them in place of its ideas. */
const standsIn = (cell, hs) => (/carried|dominated/.test(force(cell)) ? hs.filter((h) => !idea(h.s)) : hs);
const onTop = (cell) => { const hs = standsIn(cell, kept(cell)), h = cell === leadCell && hs.find((x) => x.s.id === leadId && x.p); return h ? [h, ...hs.filter((x) => x !== h)] : hs; };
/** The tile of a cell that ideas hold: their names, with no price and no rung. */
function ideas(cell, hs) {
  const names = hs.slice(1).map((h) => esc(short(h.s))), line = (k) => names.slice(0, k).join(" · ") + (names.length > k ? (k ? " +" : "+") + (names.length - k) + (k ? "" : " more") : ""), s = hs[0].s;
  const rest = (cls) => '<span class="' + cls + '"><span data-alt="' + esc(JSON.stringify([line(1), line(0)])) + '">' + line(2) + "</span></span>";
  return '<span class="a"><b data-short="' + esc(cap(short(s))) + '">' + esc(cap(Need.name(s))) + '</b><em class="near">idea</em></span>' + rest("b") + rest("c") + '<span class="strip"></span>';
}
function tile(cell, style, label, left, label2, group = [cell]) {
  if (!cell) return '<div class="tile none" style="' + style + '"></div>';
  if (cell.verdict === "void") return '<button class="tile void' + (st.c === "cell:" + cell.id ? " lit" : "") + (st.only && st.only !== "void" ? " dim" : "") + '" style="' + style + '" data-c="cell:' + cell.id + '" title="' + bare(cell.star ? "FROST's corner is for many signers, and this row is for few." : cell.note || "The answers exclude each other.") + '"><span class="b">' + (cell.star ? '<span data-alt="[&quot;for many only&quot;]">needs many signers' : "<span>" + rich(cell.say || "")) + "</span></span></button>";
  const v = seen(cell), what = whatOf(cell), m = MEASURES[what], hs = onTop(cell), [kind, id] = (st.c || "").split(":");
  const lit = (kind === "cell" && group.some((c) => c.id === id)) || (kind === "scheme" && list(cell.schemes).includes(id)) || (kind === "bound" && reach({ id })(cell) === "all");
  const held = isHeld(v), empty = v === "empty", head = hs[0], walls = Need.walls(cell);
  // a floor on the price is drawn only on a tile shown as held, cited, dominated, carried or open, and corner cells take none
  const met = D.corner ? !!cell.floor : walls.some((w) => w.as === "priced") || list(cell.bounds).some((x) => x.named && x.force === "priced");
  const dim = (st.only && !picked(cell)) || beyond(cell) || ((kind === "scheme" ? list(S.get(id)?.cells).length > 0 : kind === "bound") && !lit && !(kind === "bound" && reach({ id })(cell)) && !(kind === "scheme" && lenders(cell).includes(id)));
  const apart = held && head ? aloof(cell, head) : "";
  const cls = "tile " + v + (cell.star ? " star" : "") + (list(cell.aside).length ? " has-aside" : "") + (head && held ? " " + (own(head.s) ? tone(head.s) : "t-plain") : held ? " bare" : "") + (cell === leadCell ? " ahead" : "") + (apart && head.s.id !== leadId ? " aside" : "") + (lit ? " lit" : "") + (dim ? " dim" : "");
  const bounds = naming(cell, v), tag = label ? '<span class="col">' + label + "</span>" : "";
  const hint = (held && head ? [head.s.name, idea(head.s) && "an idea", head.p?.short && SHORT, apart && apart !== SHORT && !briefCard(head.s) && (head.s.id === leadId ? "" : "takes no first place: ") + apart, head.s.cond, head.p?.long ?? caveat(head.p), setting(head), !/our sum/.test(head.p?.long ?? "") && ourSum(head.s, head.p), under(head.s, true)?.say].filter(Boolean).join(", ") + ". " + head.s.line : [v === "unproved" && bounds[0] && "Barred by a " + boundSort(bounds[0]), bounds[0]?.name ?? VERDICTS.find((x) => x[0] === v)[1], cell.say].filter(Boolean).join(": ") + (held ? lenders(cell).map((i) => S.get(i)).filter((s) => under(s, true)).map((s) => ". " + cap(s.name) + ": " + under(s, true).say).join("") : "") + (bounds.length > 1 && HARD.includes(v) ? ". Other bounds on this cell: " + bounds.slice(1).map((b) => b.name).join("; ") : "")).replace(/\\math[a-z]+|[$\\{}]/g, "");
  let body, mark;
  const over = ((o) => (o && held && head ? '<span class="c over" title="' + esc(cap(boundSort(o.b)) + ": " + plain(o.b.name)) + '"><u>' + overLine(o) + "<sup>†</sup></u></span>" : ""))(overhead(cell));
  if (held && head && idea(head.s)) body = over + ideas(cell, hs);
  else if (held && hs.length) {
    const { s, p } = head, g = rungs(s, p ?? head), rest = hs.filter((r) => r !== head && !idea(r.s)).sort((a, b) => (a.s.lead ?? 3) - (b.s.lead ?? 3));
    const why = caveat(p) ? "<u>" + tagged(p) + "</u>" : "", main = rest.filter((r) => r.p && !r.p.near && ((r.s.lead ?? 3) < (s.lead ?? 3) || (r.s.lead ?? 3) <= 1)).slice(0, 2), more = rest.length - main.length;
    const low = hs.filter(whole).sort((a, b) => a.p.value - b.p.value)[0], from = low && p && low.p.value < 0.8 * p.value && !main.includes(low) ? "from " + m.show(low.p.value) : "";
    const sub = [p?.short && "<u>" + SHORT + "</u>", why, from, main.map((r) => "<span>" + esc(Need.name(r.s)) + "</span> " + (r.p.least ? "≥ " : "") + m.show(r.p.value) + (ourSigma(r.s, r.p) ? "<sup>Σ</sup>" : caveat(r.p) ? "<sup>†</sup>" : "")).join(", ")].filter(Boolean).join(" · ") + (more ? " +" + more : "");
    const far = terse ? (briefCard(s) ? (p?.near ? at(p) : "") : offSize(cell, p) || (("travel" in cell.at || "merge" in cell.at) && p?.t && p.n > 4 * size()[1] && (own(s) ? price(s, what, size(), false, 0, true) : dense) ? commas(at(p)) : "")) : briefCard(s) ? "" : offSize(cell, p);   // small tiles have no line for another size
    // The mark keeps clear of the marker. A condition that finds no room leaves a dagger.
    const cond = terse ? bare(p?.tag ?? offLevel(s, p) ?? "") : "", status = s.kind === "published" ? (briefCard(s) ? "as published" : unrefereed(s) ? "a " + unrefereed(s) : ourSigma(s, p) ? "our sum" : "as published") : s.kind === "classical" ? "pre-quantum" : "";
    const many = crowded(hs), given = [p?.short && SHORT, must(cell, head)].filter(Boolean).join("; "), grey = p && !p.short && !(own(s) && p.how === "estimated") && !p.near && !offLevel(s, p) && (briefCard(s) || !offSize(cell, p)) ? "" : ' class="near"', other = p && (!terse || !far || (!briefCard(s) && !offSize(cell, p))) && cell.column && same2(sizeOf(cell), cell.size) && !(what === "verify-bytes" && p.value === 3309) && p.f !== cell.column[2] ? bearing(p) : "";
    const x = p ? pos(what, p.value) : 0, room = /--span/.test(style) ? 99 : (Math.max(x, 1 - x) * (across - 16) - 9) / 4.6, parts = [label2, cond, /\d of \d|[TN] = /.test(cond) ? "" : far, setting(head) || other, status !== "our sum" && ourSum(s, p), status].filter(Boolean);
    if (apart && parts.includes(far)) parts.splice(parts.indexOf(far), 1);
    while (parts.join(", ").length > room && parts.length > (parts.includes(status) || (status && innerWidth <= 760) ? 1 : 0)) parts.shift();
    mark = parts.join(", ");
    if (dense) mark = "";
    const better = rival(cell, head, dense && !own(s) ? status : p?.short ? SHORT : ""), paper0 = own(s) && hs.find((h) => h.s.id === (cell.paper?.scheme ?? cell.paper) && !briefCard(h.s)), said = !many && ((dense && unmet(cell, head)) || (terse && !better)) ? given : "", dagger = [cond, !(s.must && said === s.must) && s.cond, !said && !(p?.tag ?? "").includes(given) && given, other, setting(head)].some((x) => x && !/^our sum$/.test(x) && (dense || !parts.includes(x))) ? "<sup>†</sup>" : "", sum = ourSigma(s, p) ? "<sup>Σ</sup>" : "";
    const cost = p ? (p.least ? "≥ " : "") + m.show(p.value) + (m.unit && m.show(p.value) === "1" ? " round" : m.unit ?? "") + (what !== measure() ? " <u>read</u>" : "") + sum + dagger : "no figure";
    const short2 = unmet(cell, head), form = dense && /^enclave(?=; )|ML-DSA-\d+$/.test(short2) ? ", " + /^enclave|ML-DSA-\d+$/.exec(short2)[0] : "", ahead = !st.y && !own(s) && /online$/.test(list(cell.entries).find((e) => e.scheme === s.id && e.bytes === p?.value)?.mini ?? "") ? p.tag.match(/[\d.]+ \w+ online/)?.[0] : "";
    const lack = form ? short2.replace(/^enclave; |, ML-DSA-\d+$/, "") : short2, mustLine = dense && short2 ? '<span class="c must"><u data-alt="' + esc(JSON.stringify([lack.replace(" signers", ""), (/passive/.exec(lack)?.[0] ?? lack.replace(" signers", "").split(", ")[0]) + "<sup>†</sup>"].map((x) => status + "; " + x))) + '">' + status + "; " + esc(lack) + "</u></span>" : "";
    // The reason that bars first place opens the second line, and another size closes it.
    const noted = (c) => { const text = c.replace(/ (data-alt|title)="[^"]*"|<[^>]+>/g, " "), word = apart.replace(/^an? /, ""), w = briefCard(s) || many || !p || short2 || !word || text.includes(word) || (apart === "other size" && far) || (/ key$/.test(apart) && /(get|hold|have) the key/.test(text)) ? "" : '<small class="why">' + (apart === "on a condition" && s.must && c.includes("c must") ? "not first:" : apart === "fewer corrupt" && /^\s*\d+ corrupt/.test(text) ? "only" : apart) + "</small>";
      const z = far && !many && !commas(text).includes(far) && !parts.includes(far) ? far : "", next = /<em[^>]*>[^<]/.test(c);   // before a runner-up, the size stands first
      return c.replace(/>/, () => ">" + w + (next && z ? sz(z + ";\u00a0") : "")).replace(/<\/span>$/, () => (next ? "" : sz(z)) + "</span>"); };
    if (dense) parts.length = 0;
    body = over + '<span class="a"><b data-short="' + esc(cap(short(s)) + form) + '">' + esc(cap(Need.name(s)) + form) + "</b>" + (dense && !twoLines && v === "cited" ? '<small class="aspub">' + status + "</small>" : "") + "<em" + grey + ">" + cost + "</em>" + badge(g) + deficit(s) + "</span>" +
      '<span class="b"><strong' + grey + ">" + cost + '</strong><span class="n">' + (rest.length ? "+" + rest.length : "") + '</span><span class="sub">' + sub + "</span>" + badge(g) + deficit(s) + "</span>" + noted(many ? crowd(cell, hs, head, dense ? status : "") : mustLine ? mustLine : better ? better : given && terse ? '<span class="c must"><u data-alt="' + esc(JSON.stringify([esc(given.replace(" read for a", " a")), esc(given.split("; ").at(p?.short ? 0 : -1)) + (given.includes("; ") ? "<sup>†</sup>" : ""), ...(given.includes(": ") ? [given.split(", ")[0], given.split(": ")[0]].map((x) => esc(x) + "<sup>†</sup>") : [])])) + '">' + powers(given) + "</u>" + (paper0 ? '<span class="mate">; ' + esc(short(paper0.s)) + "</span>" : "") + "</span>" : dense && (!own(s) || far || other || setting(head)) ? '<span class="c"><u data-alt="' + esc(JSON.stringify([[status, far, ahead], [status, far]].map((x) => x.filter(Boolean).join(", ")).concat(apart && status && far && !briefCard(s) ? [status + ", " + far.replace(" of ", "/"), status + "<sup>†</sup>"] : []))) + '">' + [status === "our sum" ? "published, our sum" : status, sum && !ahead && status !== "our sum" && "our sum", far || (/\d+ of \d+|[TN] = \d+/.exec(cond) ?? [])[0], ahead, own(s) && (setting(head) || (!far && other))].filter(Boolean).join(", ") + "</u>" + beside(hs, head) + "</span>" : second(cell, hs, head, m)) + strip(hs, what, head) + (mark ? '<small class="mark' + (p && pos(what, p.value) > 0.5 && !/--span/.test(style) ? " left" : "") + '">' + mark + "</small>" : "");
  } else if (empty) {   // with one side asked, the tile names a scheme of that side alone, from its own cell first
    const side = (h) => !st.who || h.s.kind === st.who, mine = (st.who ? without(["n", "rely", "ck", "who", "f"], () => kept(cell)) : holders(cell, true)).find(side), w = mine ?? lenders(cell).map((i) => ({ s: S.get(i) })).find(side);
    body = w ? '<span class="b"><span>' + esc(st.who && !mine ? "via " + short(w.s) : cap(short(w.s))) + '</span></span><span class="b"><span data-alt="' + esc(JSON.stringify([/^margin .+?(?= without)|$/.exec(Need.why(w.s) || "")[0]].filter(Boolean).map((x) => "<u>" + esc(x) + "<sup>†</sup></u>"))) + '"><u>' + (st.who && briefCard(w.s) ? "" : esc([st.who && mine?.p?.t && !/\d/.test(Need.why(w.s)) && commas(at(mine.p)), dropped(cell, w.s)].filter(Boolean).join("; "))) + "</u></span></span>" : ""; }
  else if (held) {   // nobody builds here, since a scheme of another cell serves
    const basis = without(["y"], () => whatOf(cell)), kind = basis === "verify-bytes" ? "read" : "sent", won = v === "dominated" && !!st.y && st.y !== basis;   // the verdict was won in bytes sent, so it prints no figure of another measure
    const lent = (won ? without(["y"], () => servers(cell)) : servers(cell)).filter((h) => h.p || h.s.kind !== "published"), w = (won ? without(["y"], () => leading(lent)) : leading(lent)) ?? lent.filter((h) => h.p && !h.p.near).sort((a, b) => +!!a.p.short - +!!b.p.short || a.p.value - b.p.value)[0] ?? lent[0];   // the cheapest server is named, unless the atlas words the cell itself
    const told = (long, ...brief) => '<span class="b"><span data-alt="' + esc(JSON.stringify(brief)) + '">' + long + "</span>";
    const worded = v === "dominated" && cell.brief && briefed(cell), shown = !won && w?.p && !w.p.near && !(v === "dominated" && cell.brief && cell.by_estimate), alike = shown && list(w.s.costs).some((c) => c.what === w.p.what && same2([c.t, c.n], framed(cell)) && m.show(c.value) === m.show(w.p.value)), how = w && idea(w.s) ? "idea" : !shown ? "" : (!alike && offSize(cell, w.p)) || (filtered() && !beyond(cell) && framed(cell) && !same2(framed(cell), size()) && "merge" in cell.at && commas(at(w.p))) || (w.p.short ? "short of goal" : w.p.how === "estimated" ? "estimate" : ""), by = cell.by_estimate ? "≈ " : "";
    body = v === "dominated" && cell.brief && (!filtered() || beyond(cell)) && !st.y && same2(sizeOf(cell), cell.size) ? told(rich(cell.brief).replace(/^≈ by /, "≈ beaten by "), rich(cell.brief)) + (worded?.must ? '<em><sup class="fl">†</sup></em>' : "") + (worded ? deficit(worded) : "") + "</span>" : w ? told(...(v === "carried" ? ["carried by ", "via "] : won ? [by + "beaten in bytes " + kind + " by ", by + "beaten in bytes by ", by + "#"] : [by + "beaten by ", by + "by "]).map((x) => (x.endsWith("#") ? x.slice(0, -1) + esc(short(w.s)) + (kind === "sent" ? " sends less" : ", fewer bytes") : x + esc(short(w.s))))) + sz(how) + "<em>" + (shown ? m.show(w.p.value) + (m.unit && m.show(w.p.value) === "1" ? " round" : m.unit ?? "") : "") + ((w.s.must && !idea(w.s)) || (shown && !whole(w) && !how) ? '<sup class="fl">†</sup>' : "") + "</em>" + deficit(w.s) + "</span>" : '<span class="b"><span>' + rich(cell.say || "") + "</span></span>";
  }
  else if (v === "open") body = (cell.star && cell.say ? "" : '<span class="a"><b>Open</b></span>') + '<span class="b"><span' + fitting(cell, cell.star ? "<b>Open</b>" : "") + ">" + rich(cell.brief && cell.say.length > 44 ? cell.brief : cell.say) + "</span></span>";
  else if (left && seen(left) === v && naming(left, v)[0] === bounds[0] && beyond(left) === beyond(cell)) body = "";   // a bound is named once, where it begins
  else if (v === "unproved" && force(cell) === v && /^[\w -]+ proofs: /.test(cell.say ?? "")) body = '<span class="a"><b>' + cap(cell.say.split(": ")[0]) + '</b></span><span class="b"><span class="sub"' + fitting({ brief: rich(cell.say).replace(/^[^:]+: /, "") }) + ">" + rich(cell.say).replace(/^[^:]+: /, "on " + esc(short(bounds[0])) + " need ") + "</span></span>";   // the kind of proof that the bound bars goes first
  else if (cell.star && v === "unproved" && force(cell) === v && cell.say?.length < 40) body = '<span class="b said"><span data-alt="' + esc(JSON.stringify([rich(cell.brief ?? cell.say)])) + '">' + rich(cell.say) + "</span></span>";
  else body = '<span class="a"><b>' + Rich(bounds[0] ? short(bounds[0]) : "Barred") + (bounds.length > 1 ? " +" + (bounds.length - 1) : "") + "</b></span>" + (cell.say && force(cell) === v ? '<span class="b"><span class="sub"' + fitting(cell) + ">" + rich(cell.say).replace(/^<(b|strong)>.*?<\/\1>\s*/, "") + "</span></span>" : "");
  const aside = list(cell.aside).map((i) => S.get(i)).filter(Boolean);
  if (aside.length && !(held && head)) body += '<small class="mark aside">also made for it: ' + aside.map((s) => esc(short(s))).join(", ") + "</small>";
  return '<button class="' + cls + '" style="' + style + '" data-c="cell:' + cell.id + '" data-cells="' + group.map((c) => c.id).join(" ") + '" data-has=" ' + list(cell.schemes).join(" ") + ' " title="' + esc(hint) + '" aria-label="' + where(cell, bare) + ": " + esc(hint) + '">' + tag + (label2 && !(held && head) ? body.replace("</b>", " <small>" + rich(label2) + "</small></b>") : body) + (met && (held || v === "open") ? '<s title="Price floor' + ownAt(cell, cell.floor?.say) + (cell.floor?.say ? ": " + bare(cell.floor.say) : "") + '"></s>' : "") + "</button>";
}
const ticks = (what, set = "ticks") => '<span class="ticks">' + MEASURES[what][set].map((t) => '<i style="left:' + (pos(what, t) * 100).toFixed(1) + '%">' + MEASURES[what].show(t).replace(" ", "&thinsp;") + "</i>").join("") + "</span>";
const number = (q) => (Q.get(q).side ? '<i class="no ' + Q.get(q).side + '">' + (Q.get(q).n ?? D.questions.indexOf(Q.get(q)) + 1) + (D.questions.find((x) => x.n === Q.get(q).n) === Q.get(q) ? "" : "b") + "</i>" : "");
const ask = (q) => [q, SHOWN.get(q).with].filter(Boolean).map((x) => '<button class="ask" data-c="question:' + x + '">' + number(x) + rich(Q.get(x).text) + "</button>").join(" ");
/** The rungs, and what the map leaves out: both stand on each plate. */
const typeKey = () => '<p><u>Grey</u>: another size or level, an estimate, or short of the goal</p><p>†: a note on the card</p><p>Σ: our sum</p><p><i class="rg">2</i><i class="mg">−34</i>: bits under a stock key</p><p>≈: by an estimate</p><p class="floor"><s></s>price floor</p>';
const rungKey = (aside) => '<p class="rungkey"><button class="link" data-v="ladder" title="Opens the ladder of rungs">Ladder ›</button>' + list(D.rungs).filter((r) => r.id !== "classical").map((r) => '<span><i class="rg">' + r.id + "</i>" + rich(RUNG[r.id]) + "</span>").join("") + '<span class="type" title="' + esc(RULE) + '">' + (aside ? 'A loss keeps its rung, and shows beside it: <i class="rg">2</i><i class="mg">−34</i> bits.' : '<u title="Another size or level, an estimate, or short of the goal">Grey</u> does not lead. † note. Σ our sum. <i class="rg">2</i><i class="mg">−34</i> bits under a stock key.') + "</span></p>";
const leadKey = () => '<p class="leadrule">' + rich(LEAD.replace("written map", "[written map](map.md)")).replace("rule for first place", '<button class="link" data-c="guide:map" data-at="rule">$&</button>') + (filtered() ? " A dashed tile takes no first place." : "") + ' <span class="hues">' + HUES.map(([f, t]) => '<span class="t-' + TONE[f] + '" title="' + cap(t) + '"><i></i>' + HUE[f] + "</span>").join("") + "</span></p>";
const HUE = { short: "no test", rime: "own tests", moulin: "MPC", graupel: "FHE", gyre: "open test", list: "stock signers" };
/** Why a loss keeps its rung (security/ladder.md), and what stands on 4b (ideas/ground/assumptions.md and the notes on published schemes). */
const RULE = "A rung names the problem at which a proof ends, so a loss on the way keeps the rung and shows in the margin. Rung 4b holds a premise with no known reduction, such as a new problem, a hash that is both oracle and circuit, or sizes and caps set from the best known attack where no reduction reaches them.";
const RUNG = Object.fromEntries(list(D.rungs).map((r) => [r.id, r.short ?? r.text]));
const notAsked = () => '<p class="unasked">“We” and “ours” mean these notes. “As published” gives the authors\' claims. The cells and rungs are our reading, and many prices are our arithmetic on their tables.</p><p class="unasked">' + "<b>No question of the map:</b> rounds, what follows a lie, state, key generation and resharing, passive or active, static or adaptive.</p>";

/** The first place of the answer, and the cell that is outlined for it. */
function findLead() {
  const heads = filtered() ? D.cells.filter((c) => !beyond(c) && ["held", "cited"].includes(seen(c))).map((c) => ({ ...kept(c)[0], c })) : [];
  const top = (leadId = Need.first?.());
  leadCell = (heads.find((h) => h.s?.id === top) ?? heads.find((h) => kept(h.c).some((x) => x.s.id === top)))?.c;
  return heads;
}
/** The map opens compact if it does not fit the window. Under a need it goes to the answer. */
function drawAtlas(box) {
  const asked = filtered() || Boolean(st.only), key = [st.n, st.rely, st.ck, st.who, st.f, st.only].join(), heads = findLead(), top = leadId;
  dense = st.d === "1"; drawMap(box);
  const span = () => { const r = [...box.querySelectorAll(".atlas button.tile:not(.dim):is(.held, .cited, .short, .idea, .open, .barred, .unproved):not(.star)")].map((t) => t.getBoundingClientRect()); return r.length ? [Math.min(...r.map((x) => x.top)), Math.max(...r.map((x) => x.bottom))] : null; };
  let s = asked && $(".atlas", box) && span();
  const over = box.scrollHeight > box.clientHeight + 8 && $(".atlas", box);
  if (st.d == null && over) { dense = true; document.body.classList.remove("rail"); drawMap(box); s = s && span(); }
  const v = box.getBoundingClientRect();
  box.dataset.go = box.dataset.key === key ? "" : s && s[1] + box.scrollTop > v.bottom - 46 ? Math.round(box.scrollTop + Math.min(s[0] - v.top - 80, s[1] - v.bottom + 56)) : 0;
  if (box.dataset.go !== "" && $(".atlas", box)) {   // the first entry tile comes into view, and the legend is shown whole or not at all
    const lead = $(".atlas .tile.ahead", box)?.getBoundingClientRect(), g0 = Math.round($(".atlas", box).getBoundingClientRect().top - v.top + box.scrollTop), need = lead ? Math.round(lead.bottom - v.bottom + box.scrollTop + 56) : 0, to = Math.max(+box.dataset.go, need > 10 ? need : 0);
    box.dataset.go = to > 0 && to < g0 ? (need > 10 ? g0 : 0) : to;
  }
  box.dataset.key = key;
}
function drawMap(box) {
  const rq = G.rows, what = measure(), narrow = box.clientWidth < 720;
  const fq = foldable(), near = (o) => Math.abs(Math.log((o.size?.[1] ?? 1e9) / size()[1]));   // where all columns would be too narrow, the size of the sentence is shown
  const auto = fq && !narrow && (box.clientWidth - 320) / WHOLE.cols.length < 100 ? [...Q.get(fq).options].sort((a, b) => near(a) - near(b))[0].id : null;
  const fix = fq && st.fix !== "*" && (option(fq, st.fix)?.id ?? auto) ? [fq, option(fq, st.fix)?.id ?? auto] : null;
  L = fix ? joined(layout(fix)) : WHOLE;
  const cq = L.qs;
  const depth = Math.max(...L.rows.map((p) => Object.keys(p).length)), lead = depth > 3 ? 76 : box.clientWidth < 1000 ? 80 : box.clientWidth < 1040 ? 87 : 92;
  const each = (box.clientWidth - 34 - depth * (lead + 3)) / (L.cols.length - (D.corner ? 0.34 : 0)), slim = narrow || each < 190, mini = !narrow && each < 90, set = slim ? "few" : "ticks";
  twoLines = dense;
  terse = (slim && !mini) || dense; across = narrow ? 170 : each;
  const guides = MEASURES[what][set].map((t) => "linear-gradient(var(--tick),var(--tick)) " + (pos(what, t) * 100).toFixed(2) + "% 0/1px 100% no-repeat").join(",");
  if (narrow) {
    box.innerHTML = '<div class="slips slim" style="--guides:' + guides + '"><div id="tally">' + tally() + '<button class="link" data-c="guide:map">How to read</button><p class="unasked type"><u>Grey</u>: another size or level, an estimate, or short of the goal. †: a note. Σ: our sum. <i class="rg">2</i><i class="mg">−34</i>: bits under a stock key, on the same rung.</p></div>' + rungKey() + leadKey() + mosaic() + '<div class="notes">' + notAsked() + '</div><div id="controls">' + controls("atlas") + '</div><div id="after"></div>' + key() + L.rows.map((r, i) => {
      const had = new Set(), head = rq.filter((q) => r[q]).map((q) => rich(shownOption(q, r[q]).name));
      const body = L.cols.map((c, j) => { const x = L.cell[i][j]; if (!x || x.verdict === "void" || had.has(x.id) || (["dominated", "carried"].includes(seen(x)) && !onTop(x).length) || seen(x) === "empty" || beyond(x)) return ""; had.add(x.id);
        return tile(x, "", Object.keys(x.pos).filter((q) => r[q] !== x.pos[q]).map((q) => list(x.pos[q]).map((o) => rich(short(shownOption(q, o)))).join(" or ")).join(", ") + (same2(framed(x), size()) ? "" : " " + sz(commas(framed(x).join(" of "))))); }).join("");
      return body && "<h3>" + cap(head.join(", ")) + "</h3>" + body;
    }).join("") + "</div>";
    return fitNames(box);
  }
  const steps = (p) => rq.filter((q) => p[q]), H = cq.length + 2, W = Math.max(...L.rows.map((p) => steps(p).length)), out = [];   // header rows: the question line, one for each column question, the scale
  const area = (r, c, rs = 1, cs = 1) => "grid-area:" + r + "/" + c + "/span " + rs + "/span " + cs;
  // The heads that follow the fate of the test take its hue, and so serve as the key of colours.
  const hue = (cs) => { const t = new Set(cs.filter((c) => c && /held|short/.test(force(c))).map((c) => holders(c, true)[0]?.s).filter((s) => s?.kind === "ours").map(tone)); return t.size === 1 ? " hue " + [...t][0] : ""; };
  const first = L.cell.slice(0, runs(L.rows, rq, 0)[0].n), byRow = first.filter((row) => hue(row)).length / first.length >= L.cols.filter((_, j) => hue(first.map((row) => row[j]))).length / L.cols.length;
  out.push('<div class="mask" style="' + area(2, 1, H - 1, W) + '"></div>');
  out.push('<div class="corner" style="' + area(1, 1, H - 1, W) + '">' + key() + "</div>");
  out.push('<div class="asks" style="' + area(1, W + 1, 1, L.cols.length) + '">' + cq.filter((q) => L.cols.every((p) => q in p || !Object.keys(p).length)).map(ask).join("<span>then</span>") +
    (fq ? '<span class="fold">' + [...Q.get(fq).options, { id: "*", name: "all" }].map((o) => '<button data-fix="' + o.id + '" aria-pressed="' + ((fix?.[1] ?? "*") === o.id) + '">' + rich(short(o)) + "</button>").join("") + "</span>" : "") + '<span id="controls"><span class="fold">' + [["0", "Full"], ["1", "Compact"]].map(([k, n]) => '<button data-dense="' + k + '" aria-pressed="' + (dense === (k === "1")) + '">' + n + "</button>").join("") + "</span>" + controls("atlas") + "</span></div>");
  cq.forEach((q, k) => runs(L.cols, cq, k).forEach((r) => { const o = r.p[q] && shownOption(q, r.p[q]); if (!o) return;
    const deep = cq.slice(k + 1).some((x) => x in r.p) ? 1 : cq.length - k;
    out.push('<div class="ch l' + (k ? 0 : cq.length > 1 ? 1 : 0) + (o.narrow ? " narrow" : "") + (byRow ? "" : hue(first.map((row) => row[r.from]))) + '" style="' + area(2 + k, W + 1 + r.from, deep, r.n) + '" title="' + bare(o?.gloss || "") + '">' + (o ? (k && r.from && !(q in L.cols[r.from - 1]) && !slim ? ask(q) + " " : "") + "<b>" + Rich(o.count ? short(o) : o.name) + (dense && BRIEFLY[o.id] ? " <i>" + BRIEFLY[o.id] + "</i>" : "") + "</b>" + (k === 0 ? (r.n * each > 110 || o.count ? (RELY[o.id] && !dense ? "<small>" + RELY[o.id] + "</small>" : "") + "<small>" + counts(o) + "</small>" : "") : o.size && !st.n ? "<small>" + o.size.join(" of ") + "</small>" : "") : "") + "</div>"); }));
  out.push('<div class="rq" style="' + area(H, 1, 1, W) + '">' + ask(rq[0]) + "</div>");
  const third = steps(L.rows[0]).length === W - 1 && steps(L.rows[1] ?? {})[W - 1];   // the last level of rows is headed beside the first row, which it does not split
  if (third) out.push('<div class="third" style="' + area(H + 1, W) + '">' + [third, SHOWN.get(third).with].filter(Boolean).map((q) => '<button class="ask" data-c="question:' + q + '" title="' + bare(Q.get(q).text) + '">' + number(q) + (TOPIC[q] ?? rich(Q.get(q).text)) + "</button>").join("") + "</div>");
  L.cols.forEach((_, j) => out.push('<div class="scale" style="' + area(H, W + 1 + j) + '">' + ticks(what, set) + "</div>"));
  const asking = L.cell.map((row) => new Set(row.filter((c) => c?.verdict === "open" && !c.star).map((c) => c.say)).size > 1);   // open cells that say what is missing keep two lines
  const wordy = L.cell.map((row) => row.some((c) => c?.verdict === "dominated" && (c.brief ?? "").length * 4.3 > each - 14));   // a verdict too long for one line takes two
  const low = L.cell.map((row, i) => !asking[i] && !wordy[i] && row.every((c) => !c || !standsIn(c, holders(c, true)).length));   // rows in which nothing stands
  const tallest = L.cell.map((row) => row.some((c) => c && force(c) === "held" && crowded(kept(c)))), lofty = L.cell.map((row) => row.some((c) => c && overhead(c) && isHeld(seen(c)) && onTop(c).length));
  const high = L.cell.map((row, i) => twoLines && row.some((c) => asking[i] || wordy[i] || (c?.star && c.verdict === "open" && !!c.say && !low[i]) || (c && isHeld(seen(c)) && onTop(c)[0] && (aloof(c, onTop(c)[0]) || offSize(c, onTop(c)[0].p) || onTop(c)[0].p?.short)) || c && isHeld(force(c)) && (onTop(c).length || force(c) === "held") && [onTop(c)[0], ...standsIn(c, holders(c, true))].filter(Boolean).some((h, k) => (!k && (must(c, h) || rival(c, h, ""))) || (k && --k >= 0 && force(c) === "held" && (h.s.kind === "published" && (!k || h.s.id === (c.paper?.scheme ?? c.paper)))) || (!k && h.p && (h.p.near || (c.column && h.p.f != null && h.p.f !== c.column[2] && !st.n))))));
  const quiet = L.cell.map((row) => !row.some((c) => c && /held|short/.test(force(c)) && own(holders(c, true)[0]?.s ?? {}))), bands = [];   // ideas do not keep a row open
  L.rows.forEach((p, i) => { const l = bands.at(-1); if (!quiet[i] || L.other[i]) return; if (l && l.to === i && L.rows[l.from][rq[0]] === p[rq[0]]) l.to++; else bands.push({ from: i, to: i + 1, id: p[rq[0]] }); });
  const short2 = box.clientHeight - 170 < 25 * L.rows.length - 9 * low.filter(Boolean).length, long = bands.filter((b) => b.to - b.from > 3 && short2 && L.cell.slice(b.from, b.to).flat().filter((c) => c?.verdict === "held").length < 3);
  const wanted = (b) => L.cell.slice(b.from, b.to).flat().some((c) => c && (st.c === "cell:" + c.id || list(c.schemes).some((i) => st.c === "scheme:" + i) || (st.only && picked(c)) || (filtered() && !beyond(c) && /held|short/.test(force(c)) && kept(c).some((h) => !idea(h.s)))));
  const shut = long.filter((b) => st.open !== b.id && !wanted(b)), band = (i) => shut.find((b) => i >= b.from && i < b.to);
  const back = (i) => i > 0 && !L.other[i] && L.heads[i] === L.heads[0] && L.heads[i - 1] !== L.heads[0] && !band(i), other = L.rows.map((_, i) => L.other[i] || back(i));
  const tops = runs(L.rows, rq, 0), gap = (i) => tops.findIndex((t) => i < t.from + t.n), extra = (i) => other.slice(0, i + 1).filter(Boolean).length;
  const again = (i) => L.cols.map((p, j) => (L.cell[i][j] ? '<div class="oh" style="' + area(line(i) - 1, W + 1 + j) + '">' + Rich(short(shownOption(cq[0], p[cq[0]]))) + "</div>" : "")).join("");
  const line = (i) => H + 1 + i + gap(i) + extra(i), tall = (r) => line(r.from + r.n - 1) - line(r.from) + 1;   // an empty track parts the outer groups, and one holds each row of other heads
  L.rows.forEach((_, i) => { if (back(i)) out.push(again(i)); if (!L.other[i]) return; const q = Object.keys(L.heads[i][0])[0];
    const names = ({ stacked, ...p }) => Object.entries(p).map(([a, o]) => list(o).map((x) => shownOption(a, x)).map((x) => rich(x.name.length * 6.4 > each ? short(x) : x.name)).join(" or ")).join(", ");
    const head = (p, j) => (!p.stacked ? cap(names(p)) : (L.heads[i][j - 1].stacked ? "" : "No proof: ") + list(Object.values(p)[0]).join(" / ").replace(/^sum$/, "a sum").replace("all / sample", "all, or a sample"));
    out.push(L.across[i] != null ? "" : '<div class="oq" style="' + area(line(i) - 1, 2, 1, W - 1) + '">' + (L.note[i] ? "<b>" + cap(names(L.note[i])) + ":</b> " : "") + '<span class="ask" role="button" tabindex="0" data-c="question:' + q + '">' + number(q) + rich(Q.get(q).text) + "</span></div>", ...L.heads[i].map((p, j) => '<div class="oh' + (p.stacked ? " tuck" : "") + '" style="' + area(line(i) - 1, W + 1 + j) + '">' + head(p, j) + "</div>"));
  });
  const sized = (i) => { const z = L.cell[i][0]; return z?.size && "travel" in z.at && !same2(framed(z), size()) ? (st.y ? "at " : "read, ") + commas(framed(z).join(" of ")) : ""; };
  const gloss = (q, o) => BRIEF[o.id.split("|")[0]];
  // A question is printed once in each region, in the head with the most room and the fewest words.
  const roomiest = (r, k, next) => runs(L.rows, rq, k).filter((x) => x.p[rq[k]] && x.p[rq[0]] === r.p[rq[0]] && (steps(x.p)[steps(x.p).indexOf(rq[k]) + 1] ?? L.across[x.from]) === next).sort((a, b) => b.n - a.n)[0].from === r.from;
  const unfolded = (r) => ({ from: r.from, n: Math.min(r.n, ...shut.filter((b) => b.from > r.from).map((b) => b.from - r.from)) });   // a head ends where folded rows start
  rq.forEach((q, k) => runs(L.rows, rq, k).forEach((r) => { const o = r.p[q] && shownOption(q, r.p[q]); if (!o || (k && band(r.from))) return;
    const d = steps(r.p).indexOf(q), next = steps(r.p)[d + 1] ?? L.across[r.from], lift = other[r.from] && (!d || L.across[r.from]) ? 1 : 0;   // each head asks the question that splits it further
    out.push('<div class="rh l' + d + (next ? "" : " leaf") + (d && byRow ? hue(L.cell.slice(r.from, r.from + r.n).flat()) : "") + '" style="' + area(line(r.from) - lift, 1 + d, tall(k ? unfolded(r) : r) + lift, (third && d && !r.from) || (next && !L.across.slice(r.from, r.from + r.n).every(Boolean)) ? 1 : W - d) + '" title="' + bare(o.gloss || "") + '"><b>' + Rich((mini && (next || W - d === 1)) || (W - d === 1 && (o.name.length > 24 || Q.get(q).side)) || (!d && Q.get(q).side) || ((!d || r.n === 1) && o.name.length > 20) ? short(o).replace(/^an? /, "") : o.name).replace(/(few|many) sign$/, (x, w) => { const z = framed(L.cell[r.from].find(Boolean)); return same2(z, size()) ? x : w + " (" + z.join(" of ") + ")"; }).replace(/(few|many); cap$/, (x) => { const z = framed(L.cell[r.from].find(Boolean)); return same2(z, size()) ? x : x + '<br><span class="sz">' + z.join(" of ") + "</span>"; }) + "</b>" +
      (!d && long.some((b) => b.id === o.id && st.open === b.id) ? '<button class="link" data-open="">Fold rows</button>' : "") + (next ? (d && gloss(q, o) ? '<small class="gl">' + gloss(q, o) + "</small>" : "") + (roomiest(r, k, next) && !(band(r.from) && !d) ? ask(next) : "") : sized(r.from) ? '<small class="note">' + sized(r.from) + "</small>" : gloss(q, o) ? '<small class="gl">' + rich(gloss(q, o)) + "</small>" : "") + "</div>"); }));
  const opens = (b) => L.cell.slice(b.from, b.to).flat().filter((c) => c?.verdict === "open").length;
  const named = (b) => [...new Set(L.cell.slice(b.from, b.to).flat().flatMap((c) => list(c?.entries)).filter((e) => e.show && e.kind === "published" && S.get(e.scheme)).sort((x, y) => (S.get(x.scheme).lead ?? 3) - (S.get(y.scheme).lead ?? 3)).map((e) => e.name))].filter((x) => x.length < 9);
  for (const b of shut) { const verbs = [...new Set(L.rows.slice(b.from, b.to).map((p) => steps(p)[1]).map((q, k) => short(shownOption(q, L.rows[b.from + k][q])).split(/,| or /)[0]))].filter((x) => x !== "any test");
    out.push('<div class="rh band" style="' + area(line(b.from), 2, b.to - b.from, W - 1) + '"><b>' + cap((named(b).length > 2 ? named(b) : verbs).slice(0, 4).map(rich).join(", ")) + '</b><button class="link" data-open="' + b.id + '">Show these ' + (b.to - b.from) + " rows" + (opens(b) ? ", with " + opens(b) + " open" : "") + "</button></div>"); }
  const done = new Set();
  L.rows.forEach((_, i) => L.cols.forEach((_, j) => {
    if (done.has(i + "," + j)) return;
    const x = L.cell[i][j]; let w = 1, h = 1;
    while (x && (L.cell[i][j + w] === x || twin(x, L.cell[i][j + w]))) w++;
    if (dense && tallest[i] && x && crowded(kept(x)) && j + w === L.cols.length - 1 && !L.cell[i][j + w]) w++;   // the names of a crowded cell take the free place beside it
    while (x && i + h < L.rows.length && line(i + h) === line(i) + h && Array.from({ length: w }, (_, k) => L.cell[i + h][j + k] === x).every(Boolean)) h++;
    for (let a = 0; a < h; a++) for (let b = 0; b < w; b++) done.add(i + a + "," + (j + b));
    out.push(tile(x, area(line(i), W + 1 + j, h, w) + (w > 1 ? ";--span:" + w : "") + (L.heads[i]?.[j]?.stacked && !L.heads[i][j - 1].stacked ? ";margin-left:10px" : x?.star ? ";margin-left:6px" : "") + (band(i) ? ";--band:1" : low[i] ? ";--low-row:1" : high[i] ? ";--high-row:1" : ""), "", L.cell[i][j - 1], L.label.get(x), L.cell[i].slice(j, j + w).filter(Boolean)));
  }));
  // The key to the type stands where FROST's corner has no cells.
  const free = dense && D.corner && !shut.length && tops.find((t) => t.n > 7 && L.cell.slice(t.from, t.from + t.n).every((row) => !row[L.cols.length - 1]));
  if (free) out.push('<div class="typekey" style="' + area(line(free.from), W + L.cols.length, tall(free)) + '">' + typeKey() + "</div>");
  const broad = dense && L.cell.some((row, i) => tallest[i] && !row[L.cols.length - 1]);
  const tracks = "repeat(" + H + ",auto) " + tops.map((t) => L.rows.slice(t.from, t.from + t.n).map((_, k) => (other[t.from + k] ? (dense ? "13px " : "18px ") : "") + (band(t.from + k) ? "5px" : low[t.from + k] ? "var(--low)" : tallest[t.from + k] ? "calc(var(--h) + " + (broad ? 21 : dense ? 31 : 22) + "px)" : high[t.from + k] ? "calc(var(--h) + " + (lofty[t.from + k] ? 21 : dense ? 9.5 : 10) + "px)" : lofty[t.from + k] ? "calc(var(--h) + 14px)" : "var(--h)")).join(" ")).join(dense ? " 1px " : " 2px ");
  box.innerHTML = rungKey(free) + leadKey() + '<div class="atlas' + (slim ? " slim" : "") + (mini ? " mini" : "") + (dense ? " compact" : "") + (slim && each >= 160 ? " mid" : "") + '" style="--guides:' + guides + ";grid-template:" + tracks + "/" + Array.from({ length: W }, (_, k) => (mini ? 62 : W === 3 ? lead + [-9, -12, 22][k] : lead) + "px").join(" ") + " " + L.cols.map((p) => (shownOption(cq[0], p[cq[0]])?.narrow ? "minmax(72px,0.66fr)" : "minmax(72px,1fr)")).join(" ") + '">' + out.join("") + '</div><div id="tally" role="group" aria-label="Cells by verdict">' + tally() + notAsked() + "</div>";
  const grid = $(".atlas", box), top = $(".rh", grid).getBoundingClientRect().top - box.firstChild.getBoundingClientRect().top, thin = L.rows.filter((_, i) => band(i)).length, rowsN = L.rows.length - thin, lows = low.filter((x, i) => x && !band(i)).length;
  const spare = box.clientHeight - top - 12 - $("#tally").offsetHeight - 14 - 5 * (tops.length - 1) - 21 * extra(L.rows.length) - 3 * L.rows.length - 5 * thin - 11 * high.filter((x, i) => x && !band(i)).length - (dense ? 21 : 22) * tallest.filter(Boolean).length - 12 * lofty.filter(Boolean).length, even = spare / rowsN;
  const cut2 = dense ? 0.2 : 0.5, room = even >= 48 ? even : (spare + L.rows.length) / (rowsN - cut2 * lows);   // thin rows stand a point closer
  grid.style.setProperty("--low", even >= 48 ? "var(--h)" : dense ? "max(15px, calc(var(--h) * 0.8))" : "max(17px, calc(var(--h) * 0.5))");
  grid.classList.toggle("flat", room < 39.5);
  grid.classList.toggle("thin", dense || (each > 143 && (slim || room < 33)));
  grid.classList.toggle("tiny", dense && room < 19);
  grid.style.setProperty("--h", Math.max(dense ? 15 : each > 143 ? 40 : 52, Math.min(64, Math.floor(room * 2) / 2)) + "px");
  const left = box.getBoundingClientRect().bottom - 7 - grid.getBoundingClientRect().bottom - $("#tally").offsetHeight - box.scrollTop;   // what is left goes to the rows, and a map with too little room scrolls
  if (left > 4 && room < 48) grid.style.setProperty("--h", parseFloat(grid.style.getPropertyValue("--h")) + Math.floor((2 * left) / (rowsN - cut2 * lows)) / 2 + "px");
  else if (left < 0 && dense) grid.style.setProperty("--h", Math.max(15, parseFloat(grid.style.getPropertyValue("--h")) + Math.floor((2 * left) / (rowsN - cut2 * lows)) / 2) + "px");
  const side = $(".typekey", grid);   // a key that the foot would cut goes up to the line of rungs
  if (side && side.lastChild.getBoundingClientRect().bottom + box.scrollTop > box.getBoundingClientRect().bottom - $("#tally").offsetHeight) { const d = document.createElement("div"); d.innerHTML = rungKey(false); $(".rungkey .type", box).replaceWith($(".type", d)); side.remove(); }
  const type = $(".rungkey .type", box);
  if (type.offsetTop > type.parentNode.offsetTop + 8) $(".leadrule", box)?.append(type);
  const floor = $("#tally .floor");
  if (floor.offsetWidth && floor.offsetTop > floor.previousSibling.offsetTop + 8) type.prepend(floor);
  const heads = [...grid.querySelectorAll(".ch, .scale")], y = (h) => h.getBoundingClientRect().top, from = y(heads[0]), down = heads.map((h) => y(h) - from);
  heads.forEach((h, i) => (h.style.top = down[i] + "px"));   // the heads of the columns stay in sight when the map scrolls
  grid.querySelectorAll(".rh").forEach((h) => { for (const c of ["terse", "numbered", "bald", "small", "least"]) if (h.scrollHeight > h.clientHeight + 1 || h.scrollWidth > h.clientWidth || h.firstChild.getBoundingClientRect().top < h.getBoundingClientRect().top + 0.5) h.classList.add(c); });
  fitNames(grid);
  locate(box, grid);
  cue(box, grid);
}
/** Who signs and how many may be corrupt, in the head of a column. */
const counts = (o) => (o.many && resized(o.id) ? size().join(" of ") + " sign, " + BEARS[o.bears ?? "all-but-one"](...size()) + " corrupt" : rich(o.count ?? o.gloss).replace(/\d+ sign,/, (x) => (o.many && !same2(o.many.slice(0, 2), size()) ? '<b class="sz">' + x + "</b>" : x)));
/** The whole map on a phone: colour gives the verdict, and the bar the price. */
function mosaic() {
  const rq = G.rows, cq = L.qs, name = (q, o) => rich(short(shownOption(q, o)).replace(/^in (an? )?| sign$/g, "")), out = [];
  const steps = (p) => rq.slice(1).filter((q) => p[q]), low = (row) => row.every((c) => !c || !standsIn(c, holders(c, true)).length);
  let y = 2;
  runs(L.cols, cq, 0).forEach((r) => { const o = r.p[cq[0]] && shownOption(cq[0], r.p[cq[0]]); out.push('<b style="grid-area:1/' + (3 + r.from) + "/auto/span " + r.n + '">' + (o ? name(cq[0], o.id) + (o.count ? "<small>" + counts(o) + "</small>" : "") : "") + "</b>"); });
  for (const t of runs(L.rows, rq, 0)) {
    out.push('<h4 style="grid-row:' + y++ + '">' + Rich(short(shownOption(rq[0], t.p[rq[0]]))) + ((z) => (z && "travel" in z.at && !same2(framed(z), size()) ? " " + sz("at " + commas(framed(z).join(" of "))) : ""))(L.cell[t.from][0]) + "</h4>");
    L.rows.slice(t.from, t.from + t.n).forEach((r, k) => {
      const i = t.from + k, [q, ...rest] = steps(r), row = L.cell[i], again = k && q && L.rows[i - 1][q] === r[q];
      if (L.other[i]) L.heads[i].forEach(({ stacked, ...p }, j) => out.push('<b class="sub" style="grid-area:' + y + "/" + (3 + j) + '">' + Object.entries(p).map(([x, o]) => list(o).map((v) => (stacked ? v : name(x, v))).join(" / ")).join(", ") + "</b>"));
      const back = i > 0 && !L.other[i] && L.heads[i] === L.heads[0] && L.heads[i - 1] !== L.heads[0];
      if (back) L.cols.forEach((p, j) => row[j] && out.push('<b class="sub" style="grid-area:' + y + "/" + (3 + j) + '">' + name(cq[0], p[cq[0]]) + "</b>"));
      if (L.other[i] || back) y++;
      if (q && !again) out.push('<strong style="grid-area:' + y + "/1/span " + (rest.length ? L.rows.slice(i, t.from + t.n).filter((x) => x[q] === r[q]).length : 1) + "/span " + (rest.length ? 1 : 2) + '">' + cap(name(q, r[q])) + "</strong>");
      if (rest.length) out.push('<span style="grid-area:' + y + '/2">' + rest.map((x) => name(x, r[x])).join(", ") + ((z) => (z && "size" in z.at && !same2(framed(z), size()) ? " " + sz("(" + framed(z).join(" of ") + ")") : ""))(row.find(Boolean)) + "</span>");
      for (let j = 0, w; j < row.length; j += w) {
        const c = row[j]; w = 1;
        while (c && (row[j + w] === c || twin(c, row[j + w]))) w++;
        if (!c || c.verdict === "void") continue;
        const v = seen(c), what = whatOf(c), h = onTop(c)[0], held = h && isHeld(v);
        const paper = held && own(h.s) && kept(c).filter((x) => x.s.kind === "published").sort((a, b) => +(b.s.id === (c.paper?.scheme ?? c.paper)) - +(a.s.id === (c.paper?.scheme ?? c.paper)) || +!a.p - +!b.p || (a.s.lead ?? 3) - (b.s.lead ?? 3))[0];
        const z = sizeOf(c) ?? [], note = held && !briefCard(h.s) && [aloof(c, h).replace(/^other size$/, (x) => (offSize(c, h.p) ? "" : x)) || (h.p?.short && SHORT), offSize(c, h.p) || h.p && c.column && same2(z, c.size) && h.p.f !== c.column[2] && bearing(h.p), must(c, h), h.s.kind === "published" && (unrefereed(h.s) ? "a " + unrefereed(h.s) : ourSigma(h.s, h.p) ? "our sum" : "as published")].filter(Boolean).join("; ").replace(/fewer corrupt; (\d+ corrupt)/, "only $1");
        const worded = v === "dominated" && c.brief && (!filtered() || beyond(c)) && same2(sizeOf(c), c.size), by = !held && isHeld(v) && lenders(c).length && without(["y"], () => { const x = servers(c).filter((k) => k.p || k.s.kind !== "published"); return (leading(x) ?? x.find((k) => k.p && !k.p.near) ?? x[0])?.s ?? S.get(lenders(c)[0]); });
        const word = held ? "" : worded ? rich(c.brief).replace(/^≈ by /, "≈ beaten by ") : HARD.includes(v) ? (v === "unproved" && /^[\w -]+ proofs: /.test(c.say ?? "") ? "barred for " + c.say.split(": ")[0] : v === "unproved" ? "barred for key-free proofs" : v) : ({ dominated: (c.by_estimate ? "≈ " : "") + "beaten", empty: "" }[v] ?? v) + (v === "open" && (c.brief ?? c.say)?.length < 30 ? ": " + rich(c.brief ?? c.say) : "") + (by ? " by " + esc(short(by)) + (idea(by) ? ", an idea" : "") : "");
        out.push('<button class="tile ' + v + (held ? " " + (own(h.s) ? tone(h.s) : "t-plain") : isHeld(v) ? " bare" : "") + (low(row) ? " low" : "") + (c === leadCell ? " ahead" : "") + (held && h.s.id !== leadId && aloof(c, h) ? " aside" : "") + (st.c === "cell:" + c.id ? " lit" : "") + ((st.only && !picked(c)) || beyond(c) ? " dim" : "") +
          '" style="grid-area:' + y + "/" + (3 + j) + "/auto/span " + w + '" data-c="cell:' + c.id + '" aria-label="' + where(c, bare) + '">' +
          (held ? (overhead(c) ? "<small>" + overLine(overhead(c)) + "</small>" : "") + "<b>" + esc(cap(short(h.s))) + "</b>" + (idea(h.s) ? "<small>idea</small>" : "") : word ? '<small class="word">' + word + "</small>" : "") + (held && h.p ? (L.cols.length < 7 ? '<em class="' + (h.p.near || h.p.short || (own(h.s) && h.p.how === "estimated") || offLevel(h.s, h.p) || (!briefCard(h.s) && offSize(c, h.p)) ? "near" : "") + '">' + (h.p.least ? "≥" : "") + MEASURES[what].show(h.p.value) + (ourSigma(h.s, h.p) ? "<sup>Σ</sup>" : caveat(h.p) || (h.s.cond && !h.s.must) ? "<sup>†</sup>" : "") + "</em>" : "") + '<span class="ru">' + badge(rungs(h.s, h.p)) + deficit(h.s) + "</span>" + (note ? "<small>" + powers(note) + "</small>" : "") + (paper ? "<small class=nm>○\u00a0" + esc(short(paper.s)) + "</small>" : crowded(kept(c)) ? "<small class=nm>" + crowd(c, kept(c), h, "").replace(/ data-alt="[^"]*"|<[^>]+>/g, "").replace(/^<span>/, "") + "</small>" : "") + '<u style="width:' + ((pos(what, h.p.value) * 88) / w).toFixed(0) + '%"></u>' : "") + "</button>");
      }
      y++;
    });
  }
  return '<div class="mosaic" style="--n:' + L.cols.length + '">' + out.join("") + "</div>";
}
/** The whole map at the size of a bookmark, with the part in view. A press scrolls to it. */
function locate(box, grid) {
  const rail = $("#locator"), tiles = [...grid.querySelectorAll("button.tile")], g = grid.getBoundingClientRect(), rects = tiles.map((t) => t.getBoundingClientRect());
  if (!rail.offsetWidth) return;
  const x0 = Math.min(...rects.map((r) => r.left)), y0 = rects[0].top, kx = 40 / (g.right - x0), ky = Math.min(0.32, (rail.clientHeight - 24) / (g.bottom - y0));
  rail.innerHTML = '<svg width="46" height="' + Math.ceil((g.bottom - y0) * ky + 6) + '" role="img" aria-label="The whole map">' + tiles.map((t, i) => { const r = rects[i];
    return '<rect class="' + t.className.replace("tile ", "") + '" x="' + (3 + (r.left - x0) * kx).toFixed(1) + '" y="' + (3 + (r.top - y0) * ky).toFixed(1) + '" width="' + Math.max(1, r.width * kx - 0.6).toFixed(1) + '" height="' + Math.max(1, r.height * ky - 0.2).toFixed(1) + '"/>'; }).join("") + '<rect class="seen" x="0.8" width="44.4" rx="2"/></svg>';
  const top = y0 - box.getBoundingClientRect().top + box.scrollTop, head = $(".scale", grid).getBoundingClientRect().bottom - $(".ch", grid).getBoundingClientRect().top + 8, foot = $("#tally").offsetHeight, seenBox = $(".seen", rail);
  const mark = () => { const a = Math.max(0, box.scrollTop + head - top), b = Math.min(g.bottom - y0, box.scrollTop + box.clientHeight - foot - top); seenBox.setAttribute("y", 1 + a * ky); seenBox.setAttribute("height", Math.max(4, (b - a) * ky + 4)); };
  const move = (e) => box.scrollTo({ top: top + (e.clientY - rail.firstChild.getBoundingClientRect().top) / ky - box.clientHeight / 2 });
  box.onscroll = mark; mark();
  rail.onpointerdown = (e) => { rail.setPointerCapture(e.pointerId); move(e); rail.onpointermove = move; };
  rail.onpointerup = () => (rail.onpointermove = null);
}
/** A name that is too long for its tile takes smaller type, then two lines. */
function fitNames(root) {
  const range = document.createRange(), over = (b) => (range.selectNodeContents(b), range.getBoundingClientRect().width > b.getBoundingClientRect().width + 0.02 || b.scrollHeight > b.clientHeight + 3), names = [...root.querySelectorAll(".tile .a b")].filter(over);
  names.forEach((b) => b.dataset.short && (b.textContent = b.dataset.short));
  names.filter(over).forEach((b) => b.closest(".tile").classList.add("long"));
  names.filter(over).forEach((b) => b.closest(".tile").classList.add("plain"));
  names.filter(over).forEach((b) => b.closest(".tile").classList.add("two"));
  names.filter(over).forEach((b) => b.closest(".tile").classList.add("least"));
  if (st.y === "rounds-online") { const all = names.filter(over).length > 4;   // the menu names the unit, so it gives way to the names
    (all ? [...root.querySelectorAll("button.tile .a b")] : names.filter(over)).forEach((b) => { const e = $("em", b.parentNode); if (e) e.innerHTML = e.innerHTML.replace(/ rounds?/, ""); b.closest(".tile").classList.remove("two", "least"); });
    for (const c of ["two", "least"]) names.filter(over).forEach((b) => b.closest(".tile").classList.add(c)); }
  names.filter(over).forEach((b) => (b.textContent = b.textContent.replace(/(, [^,]+), [^,]+$/, "$1 …").replace(/^([^,]+, \S+) \S+$/, "$1")));
  names.filter(over).forEach((b) => (b.textContent = b.textContent.replace(/(,| with| on) .*/, " …")));
  fitTexts(root);
}
/** A text that its tile would cut gives way to a shorter one. */
function fitTexts(root) {
  for (const z of root.querySelectorAll(".tile .c > .sz")) { const at = $(".b strong", z.closest(".tile")), home = z.parentNode, next = z.nextSibling; if (at?.offsetWidth) { at.after(z); if (at.parentNode.scrollWidth > at.parentNode.clientWidth + 1) home.insertBefore(z, next); else z.textContent = z.textContent.replace(/;\s*$/, ""); } }   // a size stands beside its price where that has a line of its own
  const range = document.createRange(), over = (e) => { if (!e.offsetWidth) return false; const t = e.closest(".tile").getBoundingClientRect(); range.selectNodeContents(e); const r = range.getBoundingClientRect(), z = e.closest(".b, .c")?.lastElementChild;
    return (z !== e && z?.offsetWidth > 0 && z.getBoundingClientRect().right > t.right - 2) || r.width > e.getBoundingClientRect().width + 0.02 || e.scrollHeight > e.clientHeight + 2 || r.right > t.right - 2 || r.bottom > t.bottom + 0.3 || r.top < t.top - 0.3; };
  for (const pass of [1, 2]) for (const e of [...root.querySelectorAll(".tile [data-alt], .tile.bare .b span, .tile .c u, .tile .c span, .tile.empty .b span, .tile.void .b span")].filter(over)) {
    const line = e.closest(".b, .c"); if (!line) continue;
    line.classList.add("tight"); if (over(e)) $(".mate", line)?.remove();   // a paper gives way to a condition
    for (const t of JSON.parse(e.dataset.alt ?? "[]")) {
      if (t.endsWith("†</sup>") && e.matches(".c:not(.must) > u") && over(e)) { line.classList.add("tighter"); const mate = $(":scope > span[data-alt]", line); if (mate && over(e)) mate.textContent = ""; }   // other names give way before the size does
      if (over(e)) e.innerHTML = t; }
    if (over(e) && e.closest('.compact .tile.bare[style*="--high-row"]')) line.classList.add("wrap");
    const z = $(".sz", line);   // beside a size or a reason, a text that has no room leaves a mark, and its words stand on the card
    if (z && over(e)) z.textContent = z.textContent.replace(/^(\d+) of (\d+)$/, "$1/$2");
    if (($(".why, .sz", line) || e.matches(".c.must u")) && over(e)) line.classList.add("tighter");
    if (e.matches(".c.must u") && $(".why, .sz", line) && over(e)) { const head = /\b(not?|never|only)\b/.test(e.textContent) ? "" : /^.+(?= (under|for|on|with|in) )/.exec(e.textContent)?.[0]; for (const t of [head, "a condition"]) if (t && over(e)) e.innerHTML = esc(t) + "<sup>†</sup>"; if ($(".why", line) && over(e)) e.innerHTML = "<sup>†</sup>"; }
    if (over(e)) line.classList.add("bald");
  }
  for (const line of root.querySelectorAll(".atlas .tile .c:has(> .why, > .sz):has(> .ic)")) {   // beside a reason or a size, a runner-up that has no room gives up its price, then its place
    const cut = () => line.offsetWidth > 0 && (((z) => z.offsetWidth < 24 && (!z.offsetWidth || z.scrollWidth > z.clientWidth))($(":scope > span", line)) || [...line.children].some((x) => x.offsetWidth > 0 && x.getBoundingClientRect().right > line.closest(".tile").getBoundingClientRect().right - 1));
    if (cut()) line.classList.add("tight", "tighter", "bald");
    if (cut()) { line.querySelectorAll(":scope > :is(.ic, span, em, .mg)").forEach((x) => x.remove()); const z = $(".sz", line); if (z) z.textContent = z.textContent.replace(/;\s*$/, ""); }
  }
}
/** Where regions of the map lie below the window, a button names them. */
function cue(box, grid) {
  const foot = $("#tally"), heads = [...grid.querySelectorAll(".rh.l0")], before = box.onscroll;
  foot.insertAdjacentHTML("afterbegin", '<button class="below" hidden></button>');
  const b = foot.firstChild, below = () => heads.filter((h) => h.getBoundingClientRect().top > foot.getBoundingClientRect().top - 34);
  const more = () => grid.getBoundingClientRect().bottom - foot.getBoundingClientRect().top;
  const mark = () => { const hs = below(); b.hidden = more() < 2; b.textContent = hs.length ? "↓ Below: " + hs.map((h) => $("b", h).textContent).join(", ") : "↓ More rows"; b.classList.toggle("few", !hs.length); };
  b.onclick = () => box.scrollBy({ top: below().length ? below()[0].getBoundingClientRect().top - box.getBoundingClientRect().top - 70 : more(), behavior: "smooth" });
  box.onscroll = () => { before?.(); mark(); }; mark();
}
/** The map at the size of a stamp, with some cells marked. */
function stamp(mark, live) {
  const u = (live ? 150 : 84) / WHOLE.rows.length;
  const tops = runs(WHOLE.rows, G.rows, 0), y = (i) => i * u + 2 * tops.findIndex((t) => i < t.from + t.n), w = (live ? 130 : 46) / WHOLE.cols.length;
  return '<svg class="stamp" width="' + WHOLE.cols.length * w + '" height="' + (y(WHOLE.rows.length - 1) + u) + '">' +
    WHOLE.cell.flatMap((row, i) => row.map((c, j) => (!c || c.verdict === "void" ? "" : '<rect x="' + j * w + '" y="' + y(i) + '" width="' + (w - 1) + '" height="' + (u - (live ? 1 : 0.7)) + '" class="' + (mark(c) || "") + '"' + (live ? ' data-c="cell:' + c.id + '"' : "") + ">" + (live ? "<title>" + where(c, bare) + "</title>" : "") + "</rect>"))).join("") + "</svg>";
}
const reach = (b) => (c) => { const x = list(c.bounds).find((y) => y.id === b.id); return x ? (x.whole === false || x.condition ? "part" : "all") : ""; };
const RELY = { outsider: "a party that is no signer", majority: "a majority of the T signers", helped: "a majority of all N holders", unaided: "nobody else", corner: "unaided, many" };
const TOPIC = { nonce: "Nonce in", size: "signers" };
const BRIEFLY = { outsider: "who is no signer", majority: "of the T signers", helped: "by most holders", unaided: "nobody else" };
const BRIEF = { skip: "there is no test", split: "each signer tests its own part", std: "run on hidden values", one: "one hidden number decides", publish: "the response wraps, and anyone tests",
  pieces: "each signer draws one", shares: "made jointly, ahead", cipher: "an encrypted seed", cap: "a fixed number of uses", vouch: "each signs the new key", root: "a long-term key signs it", inside: "a circuit runs SHAKE", sum: "signatures add up, as in BLS" };
const unit = () => ({ "rounds-online": "rounds" })[st.y] ?? "bytes";
/** How to read a tile. */
const key = () => '<div class="key"><div class="tile held t-shared sample"><span class="a"><b>' + (filtered() ? "Lead" : "Named lead") + "</b><em>" + unit() + '</em><i class="rg">2</i></span><span class="b"><strong>' + unit() + '</strong><span class="n">+ others</span><span class="sub">setting, others</span><i class="rg">2</i></span><span class="c t-plain">' + icon({ kind: "published" }) + '<span>best published, or runner-up</span></span><span class="strip"><b style="width:38%"></b><svg style="left:38%" viewBox="0 0 12 12">' +
  shape("square", 6, 6, 4.6, "mk") + '</svg><i class="t-shared" style="left:58%"></i><i class="pub" style="left:80%"></i></span></div><button class="link" data-c="guide:map">How to read</button></div>';
function tally() {
  const all = D.cells.filter((c) => !beyond(c)).map(camp), n = (v) => all.filter((x) => x === v).length;
  const star = DRAWN.filter((c) => c.star && c.verdict === "open" && !beyond(c)).length, plainOpen = n("open");
  all.push(...Array(star).fill("open"));
  return '<span class="cells">Cells:</span>' + VERDICTS.filter(([v]) => v && n(v)).map(([v, long, name = long]) => '<button class="v ' + v + '" title="' + cap(long) + '" data-only="' + v + '" aria-pressed="' + lights(v) + '"><i></i><b>' + n(v) + "</b> " + name + (v === "open" && star ? " <small>(" + (plainOpen ? star + " in the " : "") + "corner)</small>" : "") + (st.only === v ? " ×" : "") + "</button>").join("") + '<span class="floor"><s></s>price floor</span>';
}
