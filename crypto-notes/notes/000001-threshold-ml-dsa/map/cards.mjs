#!/usr/bin/env node
// Copies rungs, losses and margins from the tables of security/ into the cards of data.json.
//
//     node cards.mjs            renews the block security of each card, unless it finds a fault; build.py then makes the page
//     node cards.mjs --check    changes nothing, and exits with 1 if it finds a fault or a file would change
//     node cards.mjs --accept   also lets a card lose its block, or words that a rule gave it
//
// cards/keys.json names the rows of each card: ladder (the table and the row in ladder*.md, or a section that has no row, in which
// case the card keeps its own cells and the section must print their figures), margins (rows and sizes in margins*.md),
// form (its row among the forms with no row of their own), lent (the same cells, for a form that this table lacks), mark (in place of
// the evidence of the form), main (its row in README.md) and remarks (sentences added to the note of a row, or of all rows). A remark
// may be a list: the sentences, then the rows, or pairs of a file and its words, that print their figures in place of its own row.
// cards/uses.json counts how often each rule served each card, so that a reworded sentence cannot drop a limit unseen.
// A formula that data.json lacks is typeset by KaTeX, which npm ci fetches.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import * as rules from "./cards/rules.mjs";

const here = path.dirname(fileURLToPath(import.meta.url)), note = path.dirname(here);
const kept = new Map();
const read = (file) => kept.get(file) ?? kept.set(file, fs.readFileSync(path.join(note, file), "utf8").replaceAll("\r\n", "\n")).get(file);
const faults = new Set(), applied = new Set(), uses = {};
const FORMULA = /\$[^$]+\$/g, SENTENCE = /(?<=[.]) (?=[A-Z[$])/;

/** A page with plain marks of math, and with links that start at the folder of the note and have no title. */
function page(file) {
  const GREEK = { ρ: "rho", μ: "mu", σ: "sigma", η: "eta", τ: "tau", γ: "gamma", β: "beta", ω: "omega", λ: "lambda", κ: "kappa" };
  const words = (text) => text
    .replace(/(\d+)<sup>([^<]*)<\/sup>/g, (_, base, power) => "$" + base + "^{" + power.replace("−", "-") + "}$")
    .replace(/<i>(\w)<\/i>( [−+] \d+)?/g, (_, letter, more = "") => "$" + letter + more.replace("−", "-") + "$")
    .replace(/<b>(\w)<\/b>/g, (_, letter) => "$\\mathbf{" + letter + "}$")
    .replace(/[ρμσητγβωλκ]/g, (letter) => "$\\" + GREEK[letter] + "$");
  const place = (to) => (/^https?:/.test(to) ? to : to.startsWith("#") ? file + to : path.posix.join(path.posix.dirname(file), to));
  return read(file).replace(/\[([^\[\]]*)\]\(([^) ]*)(?: "[^"]*")?\)/g, (_, text, to) => "[" + words(text) + "](" + place(to) + ")")
    .replace(/\$\x60(.*?)\x60\$/g, (_, formula) => "$" + formula + "$");
}
const slug = (head) => head.replace(/<[^>]*>/g, "").replace(/\[([^\]]*)\]\([^)]*\)/g, "$1").trim().toLowerCase()
  .replace(/[^\p{L}\p{N}\s_-]/gu, "").replace(/\s/g, "-");
/** The name of a row, with no link and no mark of a footnote. */
const bare = (cell) => cell.replace(/\[([^\]]*)\]\([^)]*\)/g, "$1").replace(/[‡†§]/g, "").replace(/\s+/g, " ").trim();

/** Heads of columns that some tables word otherwise. */
const HEADS = { Mechanism: "Machinery", "Mechanism assumptions": "Machinery", "Largest factor on the mechanism, bits": "Largest factor on machinery, bits",
  "Corruption and premises": "Corrupt", "Signature assumption": "Core", "Terms of the bound": "What the bound pays" };

function rowsOf(file) {
  const rows = [];
  let anchor = "", head = null;
  for (const line of page(file).split("\n")) {
    const title = /^#{2,3} (.*)$/.exec(line);
    if (title) anchor = slug(title[1]);
    if (!line.startsWith("|")) { head = null; continue; }
    const cells = line.replace(/^\|\s?|\s?\|\s*$/g, "").split(/\s?(?<!\\)\|\s?/)
      .map((cell) => cell.trim().replaceAll("(in full below)", "([in full](" + file + (anchor && "#" + anchor) + "))"));
    if (!head) head = cells;
    else if (!/^[-:| ]+$/.test(line)) {
      if (cells.length !== head.length) faults.add(file + ": the cells do not fit the head in the row " + bare(cells[0]));
      rows.push({ name: bare(cells[0]), link: /\]\(([^)]*)\)/.exec(cells[0])?.[1], cells, at: file + (anchor && "#" + anchor), head: head.map(bare).map((name) => HEADS[name] ?? name) });
    }
  }
  return rows;
}

/** The rows of the tables whose heads begin with the first two names. Each row gains its cells under the given fields. */
function table(rows, columns) {
  const names = Object.values(columns), found = rows.filter((row) => row.head[0] === names[0] && row.head[1] === names[1]);
  if (!found.length) faults.add("no table begins with the columns " + names.slice(0, 2).join(", "));
  for (const row of found) {
    for (const name of names) if (!row.head.includes(name)) faults.add(row.at + ": the table has no column " + name);
    Object.assign(row, Object.fromEntries(Object.entries(columns).map(([field, name]) => [field, row.cells[row.head.indexOf(name)] ?? ""])));
  }
  return found;
}

/** A cell "the same" takes the words of the row above, and a cell "as X" gains the words of row X, here or in the first table. */
function resolve(rows, fields, first = []) {
  const find = (list, name) => list.find((row) => row.name.toLowerCase() === name.toLowerCase());
  rows.forEach((row, i) => fields.forEach((k) => {
    const cell = row[k], same = /^the same(?=$|[;,])/.exec(cell), as = /^as ([^;,]+?)(?=$|[;,])/.exec(cell);
    if (same && i) row[k] = rows[i - 1][k] + cell.slice(same[0].length);
    else if (as) {
      const words = find(rows.filter((other) => other !== row), as[1])?.[k] ?? (k !== "evidence" && find(first, as[1])?.[k]);
      if (words) row[k] = as[0] + " (" + words + ")" + cell.slice(as[0].length);
    }
  }));
  return rows;
}
const pick = (row, fields) => Object.fromEntries(fields.map((k) => [k, row?.[k]]));

const files = (stem) => fs.readdirSync(path.join(note, "security")).filter((name) => name.startsWith(stem) && name.endsWith(".md"))
  .sort((a, b) => a.length - b.length || a.localeCompare(b)).map((name) => "security/" + name);
const ladder = files("ladder").flatMap(rowsOf), margins = files("margins").flatMap(rowsOf), prose = files("margins").map(page).join("\n");
const SIZE = "$T$ of $N$, $f$", D40 = "Depth $2^{40}$", D64 = "Depth $2^{64}$", COUNTS = "A message counts once";
const RUNG = ["corrupt", "counts", "core", "machinery", "hash", "other", "evidence"], LOSS = ["count", "core", "machinery", "residual", "read", "work"];
const RUNGS = resolve(table(ladder, { title: "Design", corrupt: "Corrupt parties", counts: COUNTS, core: "Core", machinery: "Machinery", hash: "$H$",
  other: "Other hashes", evidence: "Evidence" }), RUNG);
const LOSSES = resolve(table(ladder, { title: "Design", count: "Count on the core", core: "Core loss, bits", machinery: "Largest factor on machinery, bits",
  residual: "Residual term", read: "Read at", work: "Reduction's own work" }), LOSS);
const FURTHER = resolve(table(ladder, { title: "Form", corrupt: "Corrupt", core: "Core", machinery: "Machinery", hash: "$H$", pays: "What the bound pays",
  evidence: "Evidence" }), ["corrupt", "core", "machinery", "hash", "pays", "evidence"], RUNGS);
const SUMMARY = table(rowsOf("security/README.md"), { title: "Design", corrupt: "Corrupt", margin: "Margin, bits", adaptive: "Adaptive corruption",
  copy: "One clone or repeat at the bound" });
const MODELS = table(margins, { title: "Model", problems: "Lattice problems", level: "ML-DSA-65" });
const SETTINGS = table(margins, { title: "Design", setting: SIZE, corruption: "Corruption", counts: COUNTS, core: "Core", machinery: "Machinery",
  signatures: "Signatures", evidence: "Evidence" });
const SIGNERS = table(margins, { title: "Design", core: "Core", gates: "Gates", binds: "Binds, loss", next: "Next term", online: "Online error" });
const FACTORS = table(margins, { title: "Design", above: "As above", fewer: "$2^{40}$ signatures", restarts: "$2^{10}$ key generations",
  stricter: "Stricter notion", adaptive: "Adaptive", root: "Root rule, bound at 1" });
const QUANTUM = table(margins, { title: "Design", d40: D40, d64: D64, evidence: "Evidence" });
const VARIANTS = table(margins, { title: "Variant", setting: SIZE, rungs: "Rungs", signatures: "Signatures", gates: "Gates", binds: "Binds, loss",
  next: "Next term", quantum: D40 + ", $2^{64}$", online: "Online error", evidence: "Evidence" });
const OTHERS = table(margins, { title: "Design", setting: "Size", gates: "Gates", binds: "Binds", d40: D40, d64: D64, online: "Online error", evidence: "Evidence" });
const PREMISES = table(margins, { title: "Design", premise: "Premise", gates: "Gates", d40: D40, d64: D64 });
const COUNTED = table(margins, { title: "Design", problem: "Problem", beyond: "Bits beyond the stock proof", plateau: "Plateau" });
const FIXED = table(margins, { title: "Design", gates: "Gates", d40: D40, d64: D64 });
const GAMES = table(margins, { title: "Row", corruption: "Corruption", counts: COUNTS });
const FORMS = table(margins, { title: "Form", rows: "Rows that hold", text: "Why, or why none", evidence: "Evidence" });
// A short cell of evidence among the variants takes its full text from the list under the table.
const FULL = /^### Evidence for Table \d+\n[^]*?\n(?=#)/m, full = new Map([...(FULL.exec(prose)?.[0] ?? "").matchAll(/^- \*([^*]+)\.\* (.*?)\.?$/gm)].map((m) => [bare(m[1]), m[2]]));
for (const row of VARIANTS) {
  if (!/\[in full\]\([^)]*#evidence-for-table/.test(row.evidence)) continue;
  if (full.has(row.name)) row.evidence = full.get(row.name).replace(/^Proof/, "proof");
  else faults.add("the list of evidence lacks " + row.name);
}
const notes = new Map([...prose.replace(FULL, "").matchAll(/^- \*([^*]+)\.\* (.*)$/gm)].map((m) => [bare(m[1]), m[2]]));

let card;  // the card in hand
/** Counts one use of a rule for the card in hand. A rule with no use at all is a fault. */
function use(list, rule = list) {
  applied.add(rule);
  const mine = (uses[card] ??= {});
  mine[list] = (mine[list] ?? 0) + 1;
  return true;
}
const fitting = (list, name) => rules[list].filter((rule) => rule[0].test(name) && use(list, rule));
const named = (list, name) => (name in rules[list] && use(list, list + " " + name) ? rules[list][name] : undefined);
/** The match of a pattern of rules.READS in a text. */
const reads = (name, text) => { const found = rules.READS[name].exec(text ?? ""); return found && use(name, rules.READS[name]) && found; };
const lost = (what, name) => void faults.add(what + " finds no sentence for " + name);
/** The note of the row if it holds the sentence, or else the one other note that does. */
function noted(sentence, name) {
  const found = sentence.test(notes.get(name) ?? "") ? [notes.get(name)] : [...notes.values()].filter((text) => sentence.test(text));
  if (found.length !== 1) faults.add(found.length + " notes hold " + sentence + " for " + name);
  return found[0];
}
const sentences = prose.split("\n").flatMap((line) => line.split(SENTENCE));
const said = (name) => { const found = sentences.find((x) => rules.READS[name].test(x)); return found && use(name, rules.READS[name]) ? found : lost("the text", name); };
const alone = (text) => text && rules.ALONE.reduce((s, rule) => (s.search(rule[0]) < 0 ? s : use("ALONE", rule) && s.replace(rule[0], rule[1])), text);
const take = (rows, name) => rows.find((row) => row.name === name) ?? void faults.add("no row '" + name + "' for " + card);
const bits = (cell) => parseFloat(cell.replace("−", "-").replace(/[^\d.+-]/g, ""));
const signed = (x) => (x > 0.04 ? "+" : x < -0.04 ? "−" : "") + Math.abs(x).toFixed(1);
const STOCK = { gates: bits(take(MODELS, "Gates")?.level ?? ""), d40: bits(take(MODELS, D40)?.level ?? ""), d64: bits(take(MODELS, D64)?.level ?? "") };
const level = (base, cell) => (STOCK[base] + bits(cell)).toFixed(1);
const neighbour = (row, step) => { const rows = [SETTINGS, VARIANTS, OTHERS].find((x) => x.includes(row)); return rows[rows.indexOf(row) + step]; };

/** Gives words of a card back, with a fault for each figure that neither the sources nor the sections that the words link print.
    A margin may stand as a level, and a whole number as the start of a decimal. The two depths are names of models. */
function held(words, ...sources) {
  const section = (link) => { const [file, anchor] = link.split("#"); return page(file).split(/^(?=#+ )/m).filter((x) => slug(/^#+ (.*)/.exec(x)?.[1] ?? "") === anchor); };
  const links = [...words.matchAll(/\]\(([^)]*)\)/g)].map((m) => m[1]).filter(there);
  const printed = [...sources, ...links.flatMap(section)].join(" "), bare = words.replace(/\]\([^)]*\)/g, "]").replace(/depths? \S+( and \$\S+)?/g, "");
  for (const figure of bare.match(/[−+]?\d+\.\d+|2\^\{-?[\d.]+\}|\d+(?=( (and|to) \d+)? (bits|kB|seeds)\b)/g) ?? []) {
    const forms = [figure, ...(/^[−+]/.test(figure) ? [level("gates", figure)] : [])].map((x) => x.replace(/[.^{}+]/g, "\\$&"));
    if (!new RegExp("(?<![\\d.])(" + forms.join("|") + ")(?!\\d)").test(printed)) faults.add("no page prints " + figure + " for the words '" + words.slice(0, 50) + "' of " + card);
  }
  return words;
}
/** What the pages on margins print of a row, or the words of a pair of a file and words if the file holds them. */
function source(from) {
  if (Array.isArray(from)) return there(from[0]) && page(from[0]).includes(from[1]) ? from[1] : lost(from[0], from[1]);
  const rows = margins.filter((row) => row.name === from || row.name.startsWith(from + ", "));
  if (!rows.length) faults.add("no row '" + from + "' for " + card);
  return [...rows.map((row) => row.cells.join(" | ")), notes.get(from)].join(" ");
}

/** Leaves out empty fields. A text with marks gains NAME_html, which tells the page to drop links (1) or to keep them (2). */
function put(fields) {
  const out = {};
  for (const [name, value] of Object.entries(fields)) {
    if (value == null || value === "") continue;
    out[name] = value;
    if (typeof value === "string" && name !== "link" && name !== "proof" && /[$*]|\]\(/.test(value)) out[name + "_html"] = linked(value) === unlinked(value) ? 1 : 2;
  }
  return out;
}
const unlinked = (s) => s.split(/(\$[^$]+\$)/).map((part, k) => (k % 2 ? "§" : part.replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>")
  .replace(/\*([^*]+)\*/g, "<i>$1</i>").replace(/\[([^\]]+)\]\([^)]*\)/g, "$1"))).join("");
const linked = (s) => s.replace(FORMULA, "§").replace(/\[([^\]]+)\]\(([^)]*)\)/g, "<a $2>$1</a>").replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>")
  .replace(/(?<![\w\\])\*([^*]+)\*/g, "<i>$1</i>").replace(/\\\*/g, "*");

function rungs(key) {
  if (key.ladder[0] === "section") {
    const [, name, link] = key.ladder, own = data.schemes.find((scheme) => scheme.id === card)?.security ?? {};
    if (!there(link)) faults.add("dead link " + link);
    const checked = (cells) => put(Object.fromEntries(Object.entries(cells ?? {}).filter(([k]) => !/^(row|link|proof)$|_html$/.test(k))
      .map(([k, words]) => [k, held(words + " [](" + link + ")") && words])));
    const head = { row: name, link, proof: own.ladder?.proof };
    return { ladder: { ...head, ...checked(own.ladder) }, loss: { ...head, ...checked(own.loss) } };
  }
  const [which, name] = key.ladder, row = take(which === "rungs" ? RUNGS : FURTHER, name);
  if (!row) return {};
  const head = { row: name, link: row.at };
  if (which !== "rungs") {
    return { ladder: put({ ...head, proof: row.link, ...pick(row, ["corrupt", "core", "machinery", "hash", "evidence"]) }),
      loss: put({ ...head, proof: row.link, pays: row.pays }) };
  }
  const loss = LOSSES.find((other) => other.name === name && use("losses"));
  return { ladder: put({ ...head, ...pick(row, RUNG) }), ...(loss && { loss: put({ row: loss.name, link: loss.at,
    ...pick(loss, ["count", "core", "machinery", "residual"]), at: loss.read, work: loss.work }) }) };
}

/** The cells of a row of margins, from the tables that hold it. */
function cellsOf(row) {
  if (OTHERS.includes(row)) {
    return { setting: row.setting, level: true, gates: row.gates, binds: row.binds,
      quantum: row.d40 === row.d64 && row.d40 === "no theorem" ? row.d40 : row.d40 + ", " + row.d64, online: row.online, evidence: row.evidence };
  }
  if (VARIANTS.includes(row)) {
    const game = take(GAMES, row.name);
    return { setting: row.setting, corruption: game?.corruption === "none" ? undefined : game?.corruption, counts: game?.counts,
      ...pick(row, ["rungs", "signatures", "gates", "binds", "next", "quantum", "online", "evidence"]) };
  }
  const g = take(SIGNERS, row.name), q = QUANTUM.find((other) => other.name === row.name && use("quantum"));
  return { ...pick(row, ["setting", "corruption", "counts"]), rungs: row.core + "; " + row.machinery, signatures: row.signatures,
    gates: g?.gates.replace(/^\*\*(.*)\*\*$/, "$1"), ...pick(g, ["binds", "next", "online"]), quantum: q ? q.d40 + ", " + q.d64 : "no theorem",
    evidence: row.evidence + (q ? "; quantum: " + (q.evidence === row.evidence ? "the same" : q.evidence) : "") };
}

function plateau(row) {
  const name = row.name, WITHOUT = ", without the honest parties' work", others = named("OWN_WORK", name) ?? [];
  const sized = (rows) => rows.filter((x) => [name, name + ", " + row.setting, name + WITHOUT, ...others].includes(x.name) && use("plateaus"));
  for (const other of others) take([...COUNTED, ...FIXED], other);
  const where = (x) => fitting("WHERE", x.name + " | " + name)[0]?.[1] ?? "";
  return [...sized(COUNTED).map((x) => x.plateau + " on " + x.problem + where(x) + (x.beyond === "none" ? "" : ", and " + x.beyond + " bits more")),
    ...sized(FIXED).map((x) => [x.gates, x.d40, x.d64].filter(Boolean).join(", ") + (x.d40 ? " (gates, depth $2^{40}$, depth $2^{64}$)" : "")
      + (x.name.includes(WITHOUT.slice(2)) ? WITHOUT : ", for the fixed work of the reduction"))].join("; ");
}

function premisesOf(row, m) {
  const name = row.name;
  const kind = (text) => {
    const rule = rules.KINDS.find((x) => x[1].test(text));
    if (rule) use("kind " + rule[0], rule); else faults.add("no rule of KINDS takes the premise '" + text.slice(0, 60) + "' of " + name);
    return rule?.[0] === "none" ? undefined : rule?.[0];
  };
  const own = (of) => PREMISES.filter((x) => x.name === of || x.name === of + ", " + row.setting);
  const open = (premise, gates) => ({ premise, gates, kind: "open", open: true });
  const list = [[name], ...fitting("TAKES", name).map((rule) => [rule[1], rule[1]])].flatMap(([at, of]) => {
    if (of && !own(at).length) faults.add("no premises of '" + at + "' for " + name);
    return own(at).map((x) => { const k = kind(x.premise);
      return { of, ...pick(x, ["premise", "gates", "d40", "d64"]), kind: k, open: k === "open" || undefined, online: reads("rises", x.premise)?.[1] }; });
  });
  // The level of the row, as its own premises print it or from its margin.
  const from = list.find((x) => !x.of && / to /.test(x.gates))?.gates.split(" ")[0] ?? level("gates", m.gates ?? "");
  const quantum = /^[−+]?\d/.test(m.quantum) && m.quantum.split(", ");
  // The levels under a cap on runs alone stand inside the premise on encapsulations.
  for (const x of [...list]) {
    const f = reads("runs", x.premise);
    if (f) list.push({ of: x.of, premise: held(rules.WORDS.cap, x.premise), gates: from + " to " + f[1],
      ...(quantum && f[2] && { d40: level("d40", quantum[0]) + " to " + f[2], d64: level("d64", quantum[1]) + " to " + f[3] }), kind: "open", open: true });
  }
  // A proof for 2^44 attempts that no party counts carries one such premise.
  if (/2\^\{44\}\$ attempts/.test(m.signatures ?? "") && reads("uncounted", m.evidence) && !list.some((x) => /at most \$2\^\{44\}\$ attempts/.test(x.premise))) {
    list.push(open("at most $2^{44}$ attempts of each party, which no party counts", "not priced"));
  }
  return list;
}

/** Sentences of other rows' notes that speak of this row too, unless the card shows them with their own row. */
function carried(row, shown) {
  const up = neighbour(row, -1), sentence = (from, start) => notes.get(from)?.split(SENTENCE).find((x) => start.test(x));
  const near = up && up.name !== row.name && !shown.includes(up.name) && sentence(up.name, rules.READS.next);
  const family = fitting("FAMILY", row.name).map(([, from, start, words, ...more]) => {
    const found = sentence(from, start) ?? lost("the rule " + start, from);
    if (!found || from === row.name || (shown.includes(from) && !words && !rules.AGAIN.test(found))) return null;
    return words ? held(words, notes.get(from), ...more.map(source)) : alone(found);
  });
  return [near && use("next", rules.READS.next) && alone(near), ...family];
}

function margin(row, key, form, shown) {
  const name = row.name, wanted = key.margins.map((x) => x[0]), m = cellsOf(row);
  const marks = [["binds", "The instance that binds"], ["next", "The instance of the next term"]].flatMap(([k, who]) =>
    [/§/.test(m[k] ?? "") && said("range") && who + rules.WORDS.range, /†/.test(m[k] ?? "") && said("error") && who + rules.WORDS.error]);
  for (const k of ["binds", "next"]) m[k] = m[k]?.replace(/[†§]/g, "");
  const factors = FACTORS.find((x) => x.name === name && use("factors"));
  for (const k of ["fewer", "restarts", "stricter", "adaptive", "root"]) if (factors?.[k] && factors[k] !== "as above") m[k] = factors[k].replace(/[†§‡]/g, "");
  m.plateau = plateau(row);
  for (const [, sentence, words] of fitting("SAID_ADAPTIVE", name)) {
    const text = noted(sentence, name), { to, less } = sentence.exec(text ?? "")?.groups ?? {};
    if (text) m.adaptive ??= (to ?? (less ? signed(bits(m.gates) - (less === "one" ? 1 : less)) : m.gates)) + (words ?? rules.WORDS.kmac);
  }
  let premises = premisesOf(row, m);
  const apart = rules.LAYERS.test(name) && rules.WORDS.calls + " " + said("apart");
  const late = reads("kemRows", name) && held(rules.WORDS.kem, said("kem"), said("kemBits"), said("resharings"))
    + (/^Gyre/.test(name) ? held(rules.WORDS.purpose, said("purpose")) : "");
  const also = named("ALSO", name);
  let text = [also && (notes.get(also) ?? lost("the rule ALSO", also)), ...carried(row, shown),
    wanted.includes(neighbour(row, 1)?.name) ? notes.get(name) : alone(notes.get(name)), notes.has(name) && use("notes") && "",
    apart, late, ...marks]
    .filter((x, i, all) => x && all.indexOf(x) === i).join(" ");
  // A row of another form gives its classical figure alone, with what lowers it. Its note stays where the theorem covers the form.
  if (form) {
    const firm = /^(proof|Lean)/.test(form.evidence ?? "");
    for (const k of ["binds", "next", "quantum", "online", "evidence", "rungs", "corruption", "counts", "fewer", "adaptive", "stricter", ...(firm ? [] : ["plateau", "restarts"])]) delete m[k];
    premises = premises.filter((x) => /\d/.test(x.gates)).map(({ d40, d64, ...x }) => x);
    text = firm ? text.split(SENTENCE).filter((x) => !/quantum|online error|Lean|next term/i.test(x)).join(" ") : "";
  }
  const remarks = [key.remarks?.[name], key.remarks?.all].filter(Boolean).map((x) => [x].flat()).map(([words, ...more]) => held(words, ...(more.length ? more : [name]).map(source)));
  text = [text, ...remarks].filter(Boolean).join(" ");
  if (reads("root", text)) text = text.replace(rules.READS.root, rules.WORDS.root);
  return { fields: { row: name, link: row.at, proof: row.link, ...m, lent: !!form || undefined }, text, premises: premises.map(put) };
}

function marginsOf(key, form) {
  const seen = new Set(), told = new Set(), out = [];
  let last = "";
  for (const name of Object.keys(key.remarks ?? {})) if (name !== "all" && !key.margins.some((x) => x[0] === name)) faults.add("the remark on '" + name + "' has no row in " + card);
  for (const [name, size] of key.margins) {
    const first = SETTINGS.find((row) => row.name === name);
    const row = first ?? [...VARIANTS, ...OTHERS].find((x) => x.name === name && !seen.has(x) && x.setting === size);
    if (!row) { faults.add("no row '" + name + "' at " + size + " for " + card); continue; }
    const { fields, text, premises } = margin(row, key, form, [...seen].map((x) => x.name));
    seen.add(row);
    // A sentence, a premise or a notion that the card has said is not said again, unless the sentence speaks of its own row.
    const fresh = text.split(SENTENCE).filter((x) => x && !(told.has(x) && !/^(The|This) row |instance|this row|this reading|online error|past the cap/.test(x)) && told.add(x));
    const kept = premises.filter((x) => !told.has(JSON.stringify(x)) && told.add(JSON.stringify(x)));
    for (const k of ["fewer", "root", "restarts"]) if (fields[k]?.split(/[,;]/)[0] === fields.gates) delete fields[k];
    if (fields.counts === last) delete fields.counts; else last = fields.counts || last;
    out.push({ ...put(fields), ...(kept.length && { premises: kept }), ...put({ note: fresh.join(" ") }) });
  }
  return out;
}

function block(key) {
  const out = key.ladder ? rungs(key) : {}, row = key.form && take(FORMS, key.form);
  const form = key.lent ?? (row && { text: row.text, evidence: row.evidence, none: row.rows === "none" });
  if (key.margins && !form?.none) out.margins = marginsOf(key, form);
  else if (key.remarks || key.margins) faults.add("the margins or remarks of " + card + " have no use");
  if (form) out.margins_note = put({ text: form.text, kind: form.none ? "none" : "same", mark: key.mark ?? form.evidence });
  const main = key.main && take(SUMMARY, key.main);
  if (main) {
    const adaptive = out.margins?.some((m) => m.adaptive || /^adaptive/.test(m.corruption ?? ""));
    out.main = put({ row: main.name, link: "security/README.md", margin: out.margins ? undefined : main.margin, adaptive: adaptive ? undefined : main.adaptive, copy: main.copy });
  }
  return out;
}

/** Calls f on each field that may hold the number of a text in data.shared. */
function eachShared(data, f) {
  const SAME = new Set(["note", "evidence", "pays", "corrupt", "machinery", "core", "premise", "adaptive", "counts", "proof"]);
  const go = (x) => { if (x && typeof x === "object") for (const k of Object.keys(x)) { if (SAME.has(k)) f(x, k); go(x[k]); } };
  for (const scheme of data.schemes) { go(scheme.security); go(scheme.credits); }
  for (const bound of data.bounds) go(bound.credits);
}
const texts = (x, at = "", out = new Map()) => {
  if (x && typeof x === "object") for (const [k, v] of Object.entries(x)) texts(v, at + "/" + k, out); else out.set(at, String(x));
  return out;
};
function there(link) {
  const [file, anchor] = link.split("#");
  if (/^https?:/.test(link)) return true;
  if (!fs.existsSync(path.join(note, file))) return false;
  if (!anchor || !file.endsWith(".md")) return true;
  return read(file).includes('id="' + anchor + '"') || [...read(file).matchAll(/^#+ (.*)$/gm)].some((m) => slug(m[1]) === anchor);
}
const typeset = (katex, formula) => katex.renderToString(formula, { output: "mathml", throwOnError: true, strict: "ignore" }).replace(/<span class="katex">|<\/span>$/g, "")
  .replace(/<semantics>|<\/semantics>|<annotation[\s\S]*?<\/annotation>| xmlns="[^"]*"|<mo>\u2061<\/mo>|\u2061/g, "");

const [check, accept] = ["--check", "--accept"].map((flag) => process.argv.includes(flag));
const data = JSON.parse(read("map/data.json")), keys = JSON.parse(read("map/cards/keys.json")), used = JSON.parse(read("map/cards/uses.json")), blocks = {};
eachShared(data, (x, k) => { if (typeof x[k] === "number") x[k] = data.shared[x[k]]; });
for (card of Object.keys(keys)) blocks[card] = block(keys[card]);
for (const [twin, of, rows, move] of rules.TWINS) {
  const margins = blocks[of]?.margins?.filter((m) => rows.test(m.row)) ?? [];
  if (!margins.length) { faults.add("the card " + of + " has no row " + rows + " for " + twin); continue; }
  blocks[twin] = { ...blocks[of], margins };
  if (move) blocks[of].margins = blocks[of].margins.filter((m) => !rows.test(m.row));
}
for (const id of Object.keys(blocks)) if (!data.schemes.some((scheme) => scheme.id === id)) faults.add("the map has no card " + id);
for (const [name, list] of Object.entries(rules)) {
  const all = name === "READS" ? Object.values(list).filter((x) => ![list.range, list.error].includes(x)) : /^(ALSO|OWN_WORK)$/.test(name) ? Object.keys(list).map((k) => name + " " + k) : Array.isArray(list) && name !== "TWINS" ? list : [];
  for (const rule of all) if (!applied.has(rule)) faults.add("nothing takes the rule " + (Array.isArray(rule) ? name + " " + rule[0] + " " + rule[1] : rule));
}
for (const [id, counts] of accept ? [] : Object.entries(used)) {
  for (const [rule, n] of Object.entries(counts)) if (id in keys && (uses[id]?.[rule] ?? 0) < n) faults.add(id + " takes " + rule + " " + (uses[id]?.[rule] ?? 0) + " times, and took it " + n);
}
let differ = 0;
for (const scheme of data.schemes) {
  const fresh = blocks[scheme.id] && structuredClone(blocks[scheme.id]), { ladder: a, loss: b } = fresh ?? {};
  if (!fresh && scheme.security && !accept) faults.add("keys.json has no key for the card " + scheme.id);
  // A row of losses that is the ladder's own row leaves its name and links to the page.
  if (a && b && !b.row_html && ["row", "link", "proof"].every((k) => a[k] === b[k])) for (const k of ["row", "link", "proof"]) delete b[k];
  const old = texts(scheme.security ?? {}), now = texts(fresh ?? {}), off = [...new Set([...old.keys(), ...now.keys()])].filter((k) => old.get(k) !== now.get(k));
  for (const k of off) {
    const [x, y] = [old.get(k) ?? "", now.get(k) ?? ""];
    let i = 0;
    while (i < x.length && x[i] === y[i]) i++;
    console.log(scheme.id + k, "| card:", x.slice(Math.max(0, i - 30), i + 70), "| page:", y.slice(Math.max(0, i - 30), i + 70));
  }
  differ += off.length > 0;
  if (fresh) scheme.security = fresh; else delete scheme.security;
}
// A credit takes its name and link from the table of works, which keeps the works that are credited.
const credited = new Set([...data.schemes, ...data.bounds].flatMap((x) => x.credits ?? []).filter((x) => !x.name).map((x) => x.id));
for (const id of credited) if (!data.works[id]) faults.add("the table of works lacks " + id);
data.works = Object.fromEntries(Object.entries(data.works).filter(([id]) => credited.has(id)));
// All texts of the map need live links and whole formulas.
const { math, shared, ...rest } = data, formulas = new Set(), tops = fs.readdirSync(note).join("|").replaceAll(".", "\\.");
for (const [at, text] of texts(rest)) {
  const links = new RegExp("^(" + tops + ")([/#]\\S*)?$").test(text) && /[./]/.test(text) ? [text] : [...text.matchAll(/\]\(([^)]*)\)/g)].map((m) => m[1]);
  for (const link of links) if (!there(link)) faults.add("dead link " + link);
  if (text.split("$").length % 2 === 0) faults.add("a lone dollar sign in " + at);
  for (const formula of text.match(FORMULA) ?? []) formulas.add(formula.slice(1, -1));
}
const wanted = [...formulas].filter((x) => !(x in math));
if (wanted.length && !check && !faults.size) {
  const katex = await import("katex").then((x) => x.default, () => void faults.add("new formulas need KaTeX: run npm install in map/"));
  for (const formula of katex ? wanted : []) {
    try { math[formula] = typeset(katex, formula); } catch (error) { faults.add(error.message); }
  }
}
data.math = Object.fromEntries([...formulas].filter((x) => x in math).sort().map((x) => [x, math[x]]));
// A long text that stands in several places is written once, in data.shared.
const times = new Map();
eachShared(data, (x, k) => { if (typeof x[k] === "string") times.set(x[k], (times.get(x[k]) ?? 0) + 1); });
data.shared = [...new Set([...shared, ...[...times.keys()].filter((text) => text.length > 24)])].filter((text) => times.get(text) > 1);
const place = new Map(data.shared.map((text, i) => [text, i]));
eachShared(data, (x, k) => { if (place.has(x[k])) x[k] = place.get(x[k]); });

const lines = Object.keys(keys).filter((id) => uses[id]).map((id) => JSON.stringify(id) + ": " + JSON.stringify(uses[id]));
const out = { "map/data.json": JSON.stringify(data) + "\n", "map/cards/uses.json": "{\n" + lines.join(",\n") + "\n}\n" };
const moved = Object.keys(out).filter((file) => out[file] !== read(file));
for (const fault of faults) console.log("fault:", fault);
console.log(differ + " cards differ, " + wanted.length + " new formulas, " + faults.size + " faults" + (moved.length ? "; to change: " + moved.join(", ") : ""));
if (!check && !faults.size) for (const file of moved) fs.writeFileSync(path.join(note, file), out[file]);
process.exit(faults.size || (check && (moved.length || wanted.length)) ? 1 : 0);
