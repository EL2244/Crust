// The key of the atlas: every path through the questions, and the cell of data/atlas.json that judges it.
import fs from "node:fs";
import { VERB, VERB_NAME, SEPARATE, question, patterns, paint, lookOf } from "./atlas-marks.mjs";
export const ATLAS = JSON.parse(fs.readFileSync(new URL("./data/atlas.json", import.meta.url)));
export const Q = Object.fromEntries(ATLAS.questions.map((q) => [q.id, { ...q, options: q.options.filter((o) => !o.joins) }]));
export const opt = (q, o) => Q[q].options.find((x) => x.id === o);
export const verbOf = (t) => (t && opt("test", t).parent) || t;
export const answers = (c, q) => (c.at[q] ? c.at[q].split("+") : null);
const toneOf = (p) => (p.test ? VERB[verbOf(p.test)] : SEPARATE);

// A path answers each question that applies. It lies in exactly one cell, or the build stops.
const order = [], todo = Object.values(Q);
while (todo.length) order.push(...todo.splice(todo.findIndex((q) => Object.keys({ ...q.only, ...q.unless }).every((k) => order.some((x) => x.id === k))), 1));
const fits = (w, p) => Object.entries(w ?? {}).every(([k, os]) => os.includes(p[k]));
let ps = [{}];
for (const q of order) ps = ps.flatMap((p) => (fits(q.only, p) && !(q.unless && fits(q.unless, p)) ? q.options.filter((o) => fits(o.only, p)).map((o) => ({ ...p, [q.id]: o.id })) : [p]));
export const PATHS = ps.map((p) => { const cs = ATLAS.cells.filter((c) => Object.keys(c.at).every((q) => answers(c, q).includes(p[q])));
  if (cs.length !== 1) throw new Error("the path " + Object.values(p).join(".") + " lies in " + cs.length + " cells");
  return { ...p, cell: cs[0], look: lookOf(cs[0]) }; });
export const some = (o) => PATHS.filter((p) => Object.entries(o).every(([k, v]) => [v].flat().includes(p[k])));

export const LOOKS = [
  ["held", "held", "by a main design"], ["published", "held, as published", "authors' claims; our filing"], ["short", "held short of the goal", "its proof or its key ends early"], ["idea", "held by an idea", "named, with no price"],
  ["carried", "carried", "from another cell"], ["dominated", "dominated", "in bytes and rung"], ["attack", "barred", "by an attack"], ["proofs", "barred", "for key-free proofs"],
];
export const rr = (x, y, w, h, r = 3) => { r = Math.min(r, w / 2, h / 2); const n = (v) => +v.toFixed(1);
  return "M" + n(x + r) + " " + n(y) + "h" + n(w - 2 * r) + "q" + r + " 0 " + r + " " + r + "v" + n(h - 2 * r) + "q0 " + r + " " + -r + " " + r + "h" + n(2 * r - w) + "q" + -r + " 0 " + -r + " " + -r + "v" + n(2 * r - h) + "q0 " + -r + " " + r + " " + -r + "Z"; };

// The ground of a verdict.
export const ground = (f, d, look, tone, layer = "back") => paint(f, d, look, tone, { k: 0.6, layer });
// One piece of a bar: the paths with one verdict, and their number. Held and carried paths show the hues of their verbs.
function piece(f, x, y, w, h, look, paths, label = paths.length) {
  const d = rr(x, y, w, h), dark = f.theme === "dark";
  if (/^(held|short|idea|carried)$/.test(look)) { const full = look === "held" || look === "short";
    f.path(d, { fill: "bg", sw: 0 }); let cx = x;
    for (const t of [...Object.values(VERB), SEPARATE]) { const u = w * paths.filter((p) => toneOf(p) === t).length / paths.length; if (!u) continue;
      f.rect(cx, y, u, h, { fill: f.tone(t).line, r: 0, opacity: full ? (dark ? 0.5 : 0.4) : look === "idea" ? (dark ? 0.27 : 0.2) : dark ? 0.12 : 0.07 });
      if (look === "held") f.rect(cx, y + h - 3, u, 3, { fill: f.tone(t).line, r: 0 }); cx += u; }
    f.path(d, { held: { stroke: "ink2", sw: 1 }, short: { stroke: "ink2", sw: 1.3, dash: "5 3", cap: "butt" }, idea: { stroke: "ink2", sw: 1.3, dash: "0.1 3" }, carried: { stroke: "ink3", sw: 0.9 } }[look]);
  } else if (look === "dominated") { f.path(d, { fill: "rule", sw: 0 }); f.path(d, { fill: "url(#beaten)", sw: 0 }); }
  else ground(f, d, look, "stock", "mid");
  const s = String(label), tw = f.measure(s, { size: 14, weight: 600 }).w, cx = x + w / 2, cy = y + h / 2 - (look === "held" ? 1 : 0);
  if (["attack", "proofs", "dominated"].includes(look)) f.rect(cx - tw / 2 - (look === "attack" ? 3.5 : 1.5), cy - (look === "attack" ? 8 : 6.5), tw + (look === "attack" ? 7 : 3), look === "attack" ? 16 : 13, { fill: { attack: "ink", proofs: "bg", dominated: "rule" }[look], r: 3 });
  f.text(cx, cy, s, { size: 14, weight: 600, anchor: "middle", color: look === "attack" ? "bg" : "ink" });
}
// A bar of width w. Pieces follow their counts, but each keeps room for its number and its pattern.
function bar(f, x, y, w, h, paths) {
  const gs = LOOKS.map(([k]) => [k, paths.filter((p) => p.look === k)]).filter((g) => g[1].length), gap = 2, room = w - gap * (gs.length - 1);
  const base = gs.map((g) => 6 + 8.5 * String(g[1].length).length), wide = gs.map((g) => ["attack", "proofs", "dominated"].includes(g[0])), spare = room - base.reduce((a, u) => a + u);
  if (spare < -0.5) throw new Error("no room for the counts near " + x + "," + y);
  const least = base.map((u, j) => u + (wide[j] ? Math.min(10, spare / wide.filter(Boolean).length) : 0)); let ws = gs.map((g) => room * g[1].length / paths.length);
  for (let i = 0; i < gs.length; i++) { const low = ws.map((u, j) => u <= least[j] + 0.01), rest = room - least.reduce((a, u, j) => a + (low[j] ? u : 0), 0), n = gs.reduce((a, g, j) => a + (low[j] ? 0 : g[1].length), 0);
    ws = gs.map((g, j) => (low[j] ? least[j] : rest * g[1].length / n)); }
  gs.forEach((g, j) => { piece(f, x, y, ws[j], h, g[0], g[1]); x += ws[j] + gap; });
}

// The words on the answers: a name, a gloss, and the answers that hang under it.
const WORDS = {
  life: [["it lasts", "no count, $2^{60}$ attempts"], ["it ends", "next key:", ["none: cap", "members vouch", "a root key"]]],
  rely: [["outsider", "none of the $N$"], ["majority", "of the signers"], ["helped", "other key holders"], ["unaided", "nobody"]],
  size: [["few", "priced at 3 of 5"], ["many", "17 of 25; 13 if helped"]],
  test: [["skip", "no test"], ["split", "own part"], ["hide", "unseen:", ["standard's tests", "one number"]], ["open", "all see"]],
  nonce: [["pieces", "their makers know them"], ["shares", "MPC; nobody knows"], ["ciphertexts", "FHE; nobody knows"]],
  travel: [["all signatures"], ["a sample"], ["a sum"], ["a proof", "", ["hash outside", "hash inside"]]],
  merge: [["never"], ["once"], ["more than once"]],
};
// The words must cover the answers of the data, or the build stops.
const leaves = (q) => WORDS[q].reduce((a, w) => a + (w[2]?.length ?? 1), 0), due = { life: 1 + Q.next.options.length, travel: Q.travel.options.filter((o) => !o.silent).length };
for (const q of Object.keys(WORDS)) if (leaves(q) !== (due[q] ?? Q[q].options.length)) throw new Error("the key has other answers to " + q + " than the data");

export function key(f) {
  patterns(f, 0.75);
  const RAIL = { shared: 30, separate: 54, own: 78 }, QX = 96, TX = 134, AX = 368, R1 = 920, small = { size: 14, color: "ink2" }, pen = { stroke: "ink2", sw: 2.2, cap: "butt" };
  const stop = (v, y, hollow) => f.circle(RAIL[v], y, 5.5, hollow ? { fill: "bg", stroke: "ink2", sw: 2, layer: "top" } : { fill: "ink2", layer: "top" });
  f.text(20, 30, "Eight questions, " + PATHS.length + " paths, a verdict for each", { size: 25, weight: 700 });
  f.text(20, 58, "Follow one line down from Q1. It stops at the questions that apply to it, and each set of answers is a path.", { size: 15, color: "ink2" });

  // Q1: the three lines start here.
  let y = 96; question(f, 20, y, 1); f.text(60, y, Q.verifier.text, { size: 16, weight: 700 }); f.text(R1, y, "THE READER BRINGS Q1 TO Q4", { ...small, weight: 600, anchor: "end" });
  const top = {}; for (const v of ["shared", "separate", "own"]) { y += 24; top[v] = y; f.path("M" + (TX - 8) + " " + y + "H" + (RAIL[v] + 8) + "q-8 0 -8 8", pen); f.circle(TX - 8, y, 3.5, { fill: "ink2" });
    const t = f.text(TX, y, opt("verifier", v).name, { size: 15, weight: 600 }); f.text(t.r + 10, y, { shared: "threshold signing", own: "the neighbours", separate: "lists and aggregates" }[v], small); }

  // A row: the stops, the question, and its answers.
  const H = 40, answer = (x, cy, [name, gloss, under], tone) => { const t = f.tone(tone ?? "stock"), w0 = Math.max(f.measure(name, { size: 15, weight: 700 }).w, gloss ? f.measure(gloss, small).w : 0) + 18;
    const subs = (under ?? []).map((s) => [s, f.measure(s, { size: 14, weight: 600 }).w + 14]), w = w0 + subs.reduce((a, s) => a + s[1] + 5, subs.length ? -2 : 0);
    f.rect(x, cy - H / 2, w, H, { fill: tone ? t.fill : "bg", stroke: tone ? t.line : "ink3", sw: 1.2, r: 7 });
    f.text(x + 9, cy - (gloss ? 8.5 : 0), name, { size: 15, weight: 700, ...(tone ? { tone } : {}) }); if (gloss) f.text(x + 9, cy + 9.5, gloss, small);
    let u = x + w0 - 3; for (const [s, sw] of subs) { f.rect(u, cy - 13, sw, 26, { fill: "bg", stroke: tone ? t.line : "ink3", sw: 1, r: 5 }); f.text(u + sw / 2, cy, s, { size: 14, weight: 600, anchor: "middle" }); u += sw + 5; }
    return x + w + 7; };
  const row = (q, stops, note) => { y += H + 10; for (const [v, hollow] of stops) stop(v, y, hollow); question(f, QX, y, Q[q].n);
    f.text(TX, y, Q[q].text, { size: 15, weight: 700, width: q === "test" ? 170 : AX - TX - 4, leading: 1.15 });
    let x = AX; WORDS[q].forEach((w) => { x = answer(x, y, w, q === "test" ? VERB[Object.keys(VERB).find((v) => VERB_NAME[v] === w[0])] : undefined); }); if (x > R1 + 8) throw new Error("no room for the answers to " + q);
    if (note) f.text(x + 3, y, note, { ...small, width: R1 - x, leading: 1.15 }); };
  y -= 8; row("life", [["shared"]]); row("rely", [["shared"], ["own"]]); row("size", [["shared", true]], "asked only of a nonce in pieces (Q6)");
  y += 42; const yD = y; f.text(R1 - 6, y + 2, "THE DESIGNER ANSWERS Q5 TO Q8", { ...small, weight: 600, anchor: "end" }); y -= 12;
  row("test", [["shared"], ["own"]]); row("nonce", [["shared"]]); row("travel", [["own", true], ["separate"]]); row("merge", [["separate", true]], "asked only of a proof");
  f.rect(10, yD - 13, 920, y + H / 2 + 9 - yD + 13, { fill: "panel", r: 10, layer: "back" }); f.layers.back.unshift(f.layers.back.pop());

  // Each line ends in its verdicts.
  const k = (q) => Q[q].options.length, sum = some({ verifier: "own" }).filter((p) => !p.test), lone = some({ verifier: "separate" }).filter((p) => !p.merge).length;
  const count = { shared: [leaves("life"), k("rely"), k("test"), k("size") + k("nonce") - 1].join(" × "), own: k("rely") + " × " + k("test") + (sum.length ? ", and a sum" : ""), separate: lone + " + " + Q.merge.only.travel.length + " × " + k("merge") };
  y += H / 2 + 10; for (const [v, w] of [["shared", R1 - AX], ["separate", 150], ["own", 230]]) { y += 27; const mine = some({ verifier: v });
    f.path("M" + RAIL[v] + " " + (top[v] + 8) + "V" + (y - 8) + "q0 8 8 8", { ...pen, layer: "back" }); f.line([RAIL[v] + 12, y], [QX - 4, y], { stroke: "bg", sw: 8, cap: "butt" }); f.line([RAIL[v] + 8, y], [QX - 4, y], pen); f.poly([[QX + 3, y], [QX - 5, y - 4.5], [QX - 5, y + 4.5]], { fill: "ink2", sw: 0 });
    const t = f.text(QX + 9, y, opt("verifier", v).short + ": **" + mine.length + "**", { size: 15 }); f.text(t.r + 9, y, count[v], small); bar(f, AX, y - 10, w, 20, mine); }

  // The verdicts, with their totals.
  y += 26; f.line([20, y], [R1, y], { stroke: "rule", sw: 1.2 }); const shown = LOOKS.filter(([look]) => PATHS.some((p) => p.look === look));
  shown.forEach(([look, a, b], i) => { const x = [20, 206, 450, 726][i % 4], v = y + 10 + 41 * Math.floor(i / 4);
    piece(f, x, v + 6, 42, 20, look, PATHS.filter((p) => p.look === look)); f.text(x + 50, v + 7, a, { size: 15, weight: 700 }); f.text(x + 50, v + 25, b, small); });
  y += 10 + 41 * Math.ceil(shown.length / 4) + 4;
  f.text(20, y, "**Numbers count paths, and not cells,** in the hues of Q5. Neighbouring paths with one reason share a cell, and " + PATHS.filter((p) => p.cell.by_estimate).length + " dominated paths rest on an estimate. A hollow stop is asked on some paths only, so Q4 and Q6 give the last 4 together: pieces for few, pieces for many, shares, ciphertexts." + (PATHS.some((p) => p.look === "proofs") ? "" : " No whole path is barred for key-free proofs, and the charts hatch parts of cells that are.") +
    " Held says nothing of the price: **FROST's corner** (a long-term key, many unaided signers, in kilobytes and milliseconds) is an open problem.", { ...small, v: "top", width: R1 - 20, leading: 1.24 });
}
