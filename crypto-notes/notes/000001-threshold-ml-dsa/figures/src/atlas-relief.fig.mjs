// The design space on one screen, in relief: the more bytes a signer sends, the higher and deeper in colour its ground. Prices, marks and verdicts come from data/atlas.json.
import { figure } from "./kit.mjs";
import { bytes } from "./designs.mjs";
import { VERB, VERB_NAME, SEPARATE, lookOf, patterns, ice as iceOf } from "./atlas-marks.mjs";
import { coast, smooth } from "./atlas-coast.mjs";
import { A, EARNED, TRIES, RELY, helper, block as ahead, ground, star, sea as seaOf } from "./atlas-sheet.mjs";

const CELL = Object.fromEntries(A.cells.map((c) => [c.id, c]));
const cell = (id) => { if (!CELL[id]) throw new Error("no cell " + id); return CELL[id]; };
const entry = (id, s) => { const c = cell(id), e = (c.entries ?? []).find((x) => x.scheme === s && !x.idea && (x.kind !== "ours" || x.level !== "ML-DSA-87")) ?? (c.best_carried?.scheme === s ? { ...c.best_carried, kind: "ours", on_size: true } : null); if (!e) throw new Error(s + " stands not in " + id); return e; };
const size = (e) => e.t + " of " + e.n, sends = (id, s) => { const e = entry(id, s); return (e.how === "estimated" ? "≈" : "") + bytes(e.bytes); };
const level = (b) => (b < 1e4 ? 0 : b < 1e5 ? 1 : b < 1e6 ? 2 : 3), LIFT = [3, 9, 15, 21];
const kind = (far) => (far === "4b" ? 2 : far === "1" || far === "2" ? 0 : 1);
// A place holds our designs [scheme, name, remark] and published names [scheme, name], or the words for ground that ideas hold.
const L = "lasting.";
const ROWS = [
  { id: "skip", verb: "skip", h: 33, bar: L + "skip" },
  { id: "few", verb: "split", label: "few sign,\n" + cell(L + "split.few.unaided").column.slice(0, 2).join(" of "), lines: 2, row: L + "split.few", at: [
    [[["rime", "Rime"]], [["ml-dsaas", "ML-DSaaS"]]], [[["rime", "Rime", () => "short: " + sends(L + "split.few.majority", "rime-majority")]]], "ideas", [[["rime", "Rime"]], [["mithril", "Mithril"], ["pebble", "Pebble"]]]] },
  { id: "many", verb: "split", label: "many sign", lines: 2, row: L + "split.many", least: 66, at: ["ideas", [[["rime-majority", "Rime on a ramp"]]], "ideas", null] },
  { id: "joint", verb: "split", say: "on a joint nonce, other designs serve", cells: L + "split.joint", h: 25 },
  { id: "pieces", verb: "hide", label: "local\nnonces", lines: 2, row: L + "one.many", at: [
    "ideas", [[["pingo", "Pingo"]]], [[["glaze-dealt-check", "Pingo", "all 25 take part"]]], [[["glaze-lasting-levers", "Glaze on samples"]]]] },
  { id: "mpc", verb: "hide", label: "in MPC", lines: 4, row: L + "one.shares", pub: L + "std.shares", at: [
    [[["outside-tables", "Frazil", (e) => "a helper: " + helper(e)]], [["trilithium", "Trilithium"]]],
    [[["frazil", "Frazil"], ["moulin-packed", "packed Moulin"]], [["quorus", "Quorus"], ["beskar", "Beskar"]]],
    [[["moulin-helped", "Moulin", () => "Frazil: " + sends(L + "one.shares.helped", "frazil-alone")]]],
    [[["moulin-unaided", "Moulin", () => "in blocks: " + sends(L + "one.shares.unaided", "block-sessions-ring")]], [["shield", "SHIELD"], ["triptych", "Triptych"]]]] },
  { id: "fhe", verb: "hide", label: "encrypted,\nfor seconds", lines: 2, row: L + "one.cipher", pub: L + "std.cipher", at: [
    ...Array(3).fill("ideas, and Graupel serves here too"), [[["graupel", "Graupel"]], [["thed", "THED"]]]] },
  { id: "wrap", verb: "publish", say: "on local nonces, other designs serve", look: "dominated", h: 24 },
  { id: "open", verb: "publish", label: "in MPC", lines: 3, row: L + "publish.shares", at: [
    [[["gyre-keyless-helpers", "Gyre", (e) => "a helper: " + helper(e)]]],
    [[["nunatak-cores", "Nunatak on cores"], ["gyre", "Gyre"]]],
    [[["gyre-helped", "Gyre"], ["nunatak", "Nunatak", (e) => "at " + size(e)]]], "ideas"] },
  { id: "sealed", verb: "publish", label: "encrypted", say: "ideas", look: "idea", h: 28, face: 14 },
];
const GLOSS = { outsider: "a server or helpers", majority: "most signers honest", helped: "other holders help", unaided: "nobody else" };
const W = 830, X = [120, 274, 428, 582, 736, 820], S = 14, N = 15, PITCH = 15.5;

export default figure({ w: W, pad: 8, alt: "A relief map of threshold ML-DSA. Across, a design relies on an outsider, an honest majority, other key holders or nobody, and a last column is FROST's corner. Down, under one long-term key, the rejection test is skipped, split, hidden or opened. Higher and more deeply coloured ground means more bytes per signature. Skipping is excluded by an attack, and local testing for many unaided signers is partly excluded, for key-independent simulation over 2 to the 64 signatures on fresh pieces. In MPC the ground climbs from kilobytes or tens of kilobytes with an outsider or a majority to megabytes unaided. Under encryption it stays at tens of kilobytes, on an assumption with no known reduction. FROST's corner is empty. Three smaller regions lie below: short-lived keys, separate keys and modified verifiers." }, (f) => {
  const dark = f.theme === "dark", ice = iceOf(f), sea = seaOf(f), B = { layer: "back" }, tw = (s, z = S, w = 400) => f.measure(s, { size: z, weight: w }).w;
  const mix = (a, b, k) => "#" + [1, 3, 5].map((i) => Math.round(parseInt(a.slice(i, i + 2), 16) * (1 - k) + parseInt(b.slice(i, i + 2), 16) * k).toString(16).padStart(2, "0")).join("");
  const SHADE = dark ? [0.1, 0.24, 0.4, 0.56] : [0.07, 0.2, 0.36, 0.54], base = dark ? f.c.bg : "#ffffff";
  // A block of ground whose foot is at y, with a broken outline if its design is short of the goal. It returns its upper face.
  const block = (x, y, w, face, lv, tone, short) => { const c = f.tone(tone).line, lift = LIFT[lv], top = y - lift - face;
    f.rect(x, top, w, face + lift, { fill: mix(base, c, short ? (dark ? 0.45 : 0.42) : dark ? 0.8 : 0.86), r: 5 });
    for (let i = 1; i <= lv; i++) f.line([x + 2, y - 3.5 - 6 * (i - 1)], [x + w - 2, y - 3.5 - 6 * (i - 1)], { stroke: base, sw: 0.9, opacity: 0.6, cap: "butt" });
    f.rect(x, top, w, face, { fill: mix(base, c, SHADE[lv] * (short ? 0.6 : 1)), r: 5 }); f.rect(x, top, w, face + lift, { stroke: c, sw: short ? 1.6 : 1.2, r: 5, dash: short ? "6 4" : undefined });
    return { l: x, t: top, r: x + w, b: top + face }; };
  const dot = (x, y, k, under) => { if (k === 2) return f.poly([[x, y - 5.6], [x + 5.6, y], [x, y + 5.6], [x - 5.6, y]], { fill: under, stroke: "ink", sw: 1.5, layer: "top" });
    f.circle(x, y, 4.6, { fill: k ? under : "ink", stroke: "ink", sw: 1.5, layer: "top" }); if (k) f.path("M" + x + " " + (y - 4.6) + "a4.6 4.6 0 0 0 0 9.2Z", { fill: "ink", sw: 0, layer: "top" }); };
  // The words on a face: a line for each design, its remark, and the published names.
  const lay = (ours, pubs, w) => { const out = [];
    for (const [e, name, note] of ours) { const p = bytes(e.bytes), one = tw(name, N, 700) + 6 + tw(p, S, 500) <= w;
      out.push({ e, name, p: one && p, size: tw(name, N, 700) > w ? S : N }); if (!one) out.push({ p, note }); else if (note) out.push({ note }); }
    if (pubs.length) out.push({ pub: pubs.join(", ") }); return out; };
  const write = (r, lines, lv) => { let y = (r.t + r.b) / 2 - (lines.length - 1) * PITCH / 2; const soft = lv > 1 ? "ink" : "ink2";
    for (const d of lines) { let x = r.l + 23;
      if (d.e) { dot(r.l + 12.5, y, kind(d.e.far), base); x = f.text(x, y, d.name, { size: d.size, weight: 700 }).r + 6; }
      if (d.p) x = f.text(x, y + 0.3, d.p, { size: S, weight: 500 }).r + 6;
      if (d.note) f.text(x, y + 0.3, d.note, { size: S, color: soft });
      if (d.pub) f.text(x, y + 0.3, "*" + d.pub + "*", { size: S, color: soft });
      y += PITCH; } };
  const place = (id, pubCell, [ours, pubs = []], x, y, w, face, tone) => { const es = ours.map(([s, name, note]) => { const e = entry(id, s); return [e, name, typeof note === "function" ? note(e) : note]; });
    pubs.forEach(([s]) => entry(pubCell ?? id, s)); const lv = level(es[0][0].bytes), r = block(x, y, w, face, lv, tone, es[0][0].short); write(r, lay(es, pubs.map((p) => p[1]), w - 27), lv); return r; };

  // ---- the sheet -----------------------------------------------------------------------------------
  let y = 131; const Y = {};
  ROWS.forEach((r, i) => { if (i && r.verb !== ROWS[i - 1].verb) y += 6; if (r.row) { r.face = r.lines * PITCH + 5.5; r.h = Math.max(r.least ?? 0, r.face + Math.max(...r.at.map((p, j) => (Array.isArray(p) ? LIFT[level(entry(r.row + "." + RELY[j], p[0][0][0]).bytes)] : 0))) + 4); } Y[r.id] = [y, (y += r.h)]; });
  const foot = y, south = foot + 53, bottom = south + 73;
  patterns(f); f.rect(7, 7, W - 14, bottom + 7, { fill: sea, r: 0, ...B });
  const shore = (rects, seed, amp = 3.4) => { const c = coast(rects, { levels: [-5, -10], amp, wave: 56, soft: 7, seed, step: 2.5 }); f.path(smooth(c[1]), { stroke: "seed", sw: 0.9, opacity: 0.5, ...B }); f.path(smooth(c[0]), { fill: ice, sw: 0, ...B }); f.path(smooth(c[0]), { stroke: "ink2", sw: 1.4, ...B }); };
  shore([[X[0], Y.skip[0], X[4], foot], [X[0], Y.skip[0], X[5] - 6, Y.skip[1]], [X[0], Y.many[0], X[5] - 6, foot]], 3);

  // ---- head and key --------------------------------------------------------------------------------
  f.text(20, 27, "Threshold ML-DSA", { size: 22, weight: 700 }); f.text(20, 49, "Bytes that the busiest signer", { size: S, color: "ink2" }); f.text(20, 65, "sends for one signature", { size: S, color: "ink2" });
  { let x = 240; ["to 10 kB", "tens", "hundreds", "MB"].forEach((s, i) => { const w = tw(s) + 16, r = block(x, 73, w, 20, i, "stock"); f.text((r.l + r.r) / 2, (r.t + r.b) / 2, s, { size: S, anchor: "middle" }); x += w + 2; });
    f.text(240, 22, "**Height:** bytes", { size: S });
    const k = 540; f.text(k, 21, "**Mark:** what the proof assumes", { size: S });
    ["the standards, or ML-DSA's problems", "other sizes, or well-studied problems", "something with no known reduction"].forEach((s, i) => { dot(k + 6, 37.5 + 15.5 * i, i, ice); f.text(k + 18, 37.5 + 15.5 * i, s, { size: S, color: "ink" }); }); }
  f.line([14, 80], [W - 14, 80], { stroke: "ink3", sw: 0.8 });
  f.text(20, 101, "Long-term\nkey", { size: 16, weight: 700, leading: 1.08 });
  RELY.forEach((c, j) => { const cx = (X[j] + X[j + 1]) / 2, [t, n, k] = cell(L + "one.shares." + c).column, a = f.text(cx, 92, "**" + c + ":** " + k + " corrupt", { size: N, anchor: "middle" }); f.text(cx, 108, GLOSS[c], { size: S, anchor: "middle", color: "ink2" }); });
  f.text((X[4] + X[5]) / 2 - 4, 100, "FROST's\ncorner", { size: N, weight: 700, anchor: "middle", leading: 1.08 });

  // ---- rows ----------------------------------------------------------------------------------------
  for (const v of Object.keys(VERB)) { const rs = ROWS.filter((r) => r.verb === v), a = Y[rs[0].id][0] + 3, b = Y[rs[rs.length - 1].id][1] - 2;
    f.line([22, a], [22, b], { stroke: VERB[v], sw: 3 }); f.text(30, v === "skip" ? (a + b) / 2 : a + 8, VERB_NAME[v][0].toUpperCase() + VERB_NAME[v].slice(1), { size: 17, weight: 700, tone: VERB[v] }); }
  const say = (x, yy, s, o = {}) => f.text(x, yy, s, { size: S, anchor: "middle", leading: 1.12, ...o });
  for (const r of ROWS) { const [a, b] = Y[r.id], tone = VERB[r.verb];
    if (r.label) f.text(X[0] - 13, b - (r.id === "few" || r.id === "pieces" ? 16 : 8 + r.face / 2), r.label, { size: S, color: "ink2", anchor: "end", leading: 1.1 });
    if (r.row) r.at.forEach((p, j) => { const id = r.row + "." + RELY[j]; if (Array.isArray(p)) return place(id, r.pub && r.pub + "." + RELY[j], p, X[j] + 3, b - 2, X[j + 1] - X[j] - 6, r.face, tone);
      if (!p || r.at[j - 1] === p) return; if (lookOf(cell(id)) !== "idea") throw new Error("no idea holds " + id);
      let k = j; while (r.at[k + 1] === p) k++;
      const t = b - 5 - r.face; ground(f, [[X[j], t - 3, X[k + 1], b + 1]], "idea", tone, { layer: "mid", inset: 3.5, amp: 1.4 }); say((X[j] + X[k + 1]) / 2, (t + b) / 2 - 1, p, { color: "ink2" }); });
    if (r.say) { const looks = RELY.map((c) => r.look ?? lookOf(cell(r.cells + "." + c)));
      looks.forEach((look, j) => { if (looks[j - 1] === look) return; let k = j; while (looks[k + 1] === look) k++; ground(f, [[X[j], a - 1, X[k + 1], b + 1]], look, tone, { layer: "mid", inset: 2.5, amp: 1 }); });
      say(X[2], (a + b) / 2, r.say, looks[1] === "dominated" ? { halo: ice } : { color: "ink2" }); } }
  const gate = (x, yy, [dx, dy]) => { f.circle(x, yy, 9, { fill: ice, layer: "top" }); f.arrow([x - 9 * dx, yy - 9 * dy], [x + 12 * dx, yy + 12 * dy], { color: "ink", sw: 1.6, gap: 0, layer: "top" }); };
  const way = (from, to) => "*" + A.ways.find((w) => w.from === from && w.to === to).say + "*";
  { const [a, b] = Y.skip, c = cell(L + "skip.unaided"); ground(f, [[X[0], a - 2, X[5] - 6, b + 1]], lookOf(c), VERB.skip, { layer: "mid", tick: 4, amp: 2 });
    say(510, (a + b) / 2, "**Barred:** the key leaks, and " + c.say.replace(" give the key", " give it away"), { halo: ice }); const t = f.text(X[0] + 30, (a + b) / 2, way(L + "skip.outsider", "ending"), { size: S, halo: ice }); gate(X[0] + 6, (a + b) / 2, [-1, 0]);
    f.arrow([X[0] - 8, (a + b) / 2], [36, south - 26], { via: [[86, (a + b) / 2], [86, b + 2], [13, b + 2], [13, south - 26]], tone: VERB.skip, sw: 2, dash: "0.1 5", r: 6, gap: 0 }); }
  { const [a, b] = Y.many, e = EARNED.find((x) => x.scheme === "rime-earned"); ground(f, [[X[3], a, X[4], b + 1]], "proofs", VERB.split, { layer: "mid", amp: 2 });
    say((X[3] + X[4]) / 2 + 6, (a + b) / 2 + 1, "**Partly barred:**\n" + TRIES + "+ attempts\nif unsteered;\nshort-life: " + bytes(e.bytes), { halo: ice, leading: 1 }); gate(X[3] + 2, (a + b) / 2 + 2, [-1, 0]); gate(X[3] + 22, a + 3, [0, -1]); }
  // FROST's corner.
  { const l = X[4], r = X[5] - 6, cx = (l + r) / 2, frost = entry("own.skip.unaided", "frost"), floor = cell(L + "one.cipher.unaided").floor.to;
    say(cx + 7, (Y.few[0] + Y.few[1]) / 2 - 1, "FROST:\n**" + bytes(frost.bytes) + "**");
    ground(f, [[l, Y.many[0], r, Y.fhe[1] + 1]], "open", "stock", { layer: "mid", amp: 2 }); ground(f, [[l, Y.wrap[0] - 1, r, Y.wrap[1] + 1]], "proofs", "stock", { layer: "mid", inset: 3.5, amp: 1.4 }); ground(f, [[l, Y.open[0], r, foot + 1]], "open", "stock", { layer: "mid", amp: 2 });
    const m = (Y.many[0] + Y.fhe[1]) / 2; star(f, cx, m - 62, 17); const g = say(cx, m - 38, "**Empty**", { size: 16, v: "top" }), h = say(cx, g.b + 3, "a few kB\nand ms", { v: "top" }); say(cx, h.b + 9, "key-free\nproofs:\n≥" + bytes(floor), { v: "top", color: "ink2" }); }

  // ---- three more lands ----------------------------------------------------------------------------
  const face = 2 * PITCH + 5, ground0 = south + 68, I = [[44, 322], [350, 640], [668, 808]];
  I.forEach(([l, r], i) => shore([[l, south + 9, r, ground0 + 1]], 9 + i, 2.6));
  const head = (i, s, t) => { const a = f.text(I[i][0] - 2, south - 26, s, { size: 16, weight: 700 }); f.text(I[i][0] - 2, south - 10, t, { size: S, color: "ink2" }); };
  const uses = (e) => (+(+e.life).toPrecision(2)).toLocaleString("en-US") + " uses a key";
  head(0, "Keys that end: skip the test", "renew the key, or cap it as *TALUS* does");
  place("ending.vouch.skip.unaided", null, [[["nilas", "Nilas", uses]]], I[0][0] + 3, ground0, 140, face, VERB.skip);
  place("ending.vouch.skip.majority", null, [[["freshet", "Freshet", (e) => e.f + " corrupt"]]], I[0][0] + 146, ground0, 129, face, VERB.skip);
  entry("ending.cap.skip.majority", "talus");
  head(1, "Separate keys", "what a verifier reads for " + cell("separate.all").column[0] + " signers");
  place("separate.all", null, [[["plain-list", "a plain list"]]], I[1][0] + 3, ground0, 111, face, SEPARATE);
  place("separate.inside.never", null, [[["moraine-flat", "flat Moraine"]], [["geode", "Geode"], ["zz26", "Zhang-Zhang"]]], I[1][0] + 117, ground0, 170, face, SEPARATE);
  head(2, "A verifier of its own", "not ML-DSA's");
  { const e = entry("own.skip.unaided", "raccoon-t"), r = block(I[2][0] + 3, ground0, 134, face, level(e.bytes), "stock"); say((r.l + r.r) / 2, (r.t + r.b) / 2, "*threshold Raccoon*\n" + bytes(e.bytes) + ", as published", { color: "ink2", leading: 1.16 }); }
  f.rect(7, 7, W - 14, bottom + 7, { stroke: "ink2", sw: 1.4, r: 0 });
  const [t, n] = cell(L + "one.shares.unaided").column, [ht] = cell(L + "one.shares.helped").column;
  f.text(12, bottom + 20, t + " of " + n + " sign (" + ht + " if helped) unless a row or block says otherwise. A dashed block is short of the goal, pale ground holds ideas, which have no price, on dotted ground a design from elsewhere does better, and arrows are ways out of a bound. The height is that of the first design in a block, and an unaided design serves all four columns. *Italic names* are published work, placed by our reading. ≈ is an estimate with no run at this size. The short price beside Rime is for Rime on a ramp at " + size(entry(L + "split.few.majority", "rime-majority")) + ". Glaze's price is that of a first signature, a block of Moulin takes " + ahead(entry(L + "one.shares.unaided", "block-sessions-ring")) + " ahead, and Graupel ran on a dealt key. The short-life form is Rime with earned responses at 17 of 17, for $2^{44}$ attempts.", { size: S, color: "ink2", v: "top", width: W - 24, leading: 1.2 });
});
