// What the plates of the atlas share: the hue of each verb, the tag of a question, the badge of a rung, the mark of an entry and the look of a verdict.
export const VERB = { skip: "budget", split: "secret", hide: "shared", publish: "public" };
export const VERB_NAME = { skip: "skip", split: "split", hide: "hide", publish: "open" };
export const SEPARATE = "stock";
export const RUNGS = ["1", "2", "2*", "3", "4a", "4b"];
export const ice = (f) => (f.theme === "dark" ? f.c.obstacle.fill : f.c.bg);

// A question's tag, from its left edge x. It returns its box.
export function question(f, x, y, k, o = {}) {
  const size = o.size ?? 14, w = f.measure("Q8", { size, weight: 700 }).w + 9, b = f.rect(x, y - size * 0.72, w, size * 1.44, { fill: "ink", r: 3.5, layer: "top" });
  f.text(b.cx, y, "Q" + k, { size, weight: 700, anchor: "middle", color: "bg" });
  return b;
}
export const rungWidth = (f, r, size = 12.5) => Math.max(17, f.measure(r, { size, weight: 600 }).w + 9);
// A rung's badge, from its left edge x.
export function rung(f, x, y, r, o = {}) {
  const size = o.size ?? 12.5, c = o.color ?? "ink2", h = o.h ?? 17, b = f.rect(x, y - h / 2, rungWidth(f, r, size), h, { fill: o.under ?? ice(f), stroke: c, sw: 1, r: h / 2, layer: "top" });
  f.text(b.cx, y, r, { size, weight: 600, anchor: "middle", color: o.color ?? "ink" }); f.labels[f.labels.length - 1].free = true;
  return b;
}
// Ours is a filled dot in the hue of its ground, an idea a small pale dot, a design short of the goal a ringed dot, published work a hollow ring, and a classical scheme a cross.
export function mark(f, x, y, kind, tone, o = {}) {
  const r = o.r ?? 4.6;
  if (kind === "published") return f.circle(x, y, r - 0.4, { fill: o.under ?? ice(f), stroke: o.color ?? "ink", sw: 1.8, layer: "top" });
  if (kind === "short") { const c = o.color ?? f.tone(tone).line; f.circle(x, y, r + 0.6, { fill: o.under ?? ice(f), stroke: c, sw: 1.4, layer: "top" }); return f.circle(x, y, r - 2.1, { fill: c, layer: "top" }); }
  if (kind === "idea") return f.circle(x, y, r - 1.4, { fill: o.color ?? f.tone(tone).line, opacity: 0.45, layer: "top" });
  if (kind === "classical") return f.marker(x, y, "classical", { r: r + 1, color: f.col(o.color ?? "ink") });
  return f.circle(x, y, r, { fill: o.color ?? f.tone(tone).line, layer: "top" });
}
// A broken line under a name.
export const broken = (f, l, r, y, color = "ink2") => f.line([l, y], [r, y], { stroke: color, sw: 1.2, dash: "3.5 2.5", cap: "butt", layer: "top" });
// The fills of the verdicts. A figure calls this once; k scales them for a small sheet.
export function patterns(f, k = 1) {
  const c = f.c, p = (id, w, turn, body) => '<pattern id="' + id + '" width="' + w * k + '" height="' + w * k + '" patternUnits="userSpaceOnUse" patternTransform="rotate(' + turn + ')">' + body + "</pattern>";
  const bar = (col, sw, o) => '<path d="M' + 2.75 * k + " 0V" + 5.5 * k + '" stroke="' + col + '" stroke-width="' + sw * k + '" opacity="' + o + '"/>';
  f.put("<defs>" + p("attack", 5.5, 45, bar(c.ink, 2.6, f.theme === "dark" ? 0.42 : 0.62)) + p("proofs", 5.5, 45, bar(c.ink2, 1.3, 0.45)) +
    p("beaten", 6.5, 30, '<circle cx="' + 3 * k + '" cy="' + 3 * k + '" r="' + 1.2 * Math.sqrt(k) + '" fill="' + (f.theme === "dark" ? c.ink2 : c.ink3) + '" opacity="' + (f.theme === "dark" ? 0.7 : 1) + '"/>') + "</defs>", "back");
}
// Paints the closed path d as held, short, idea, published, carried, attack, proofs, dominated, open or void; bare leaves out the outline.
export function paint(f, d, look, tone, o = {}) {
  const k = o.k ?? 1, w = Math.sqrt(k), t = f.tone(tone ?? "stock"), L = { layer: o.layer ?? "back" }, fill = (c, opacity) => f.path(d, { fill: c, sw: 0, opacity, ...L }), line = (c, sw, x) => o.bare || f.path(d, { stroke: c, sw: sw * w, ...L, ...x });
  if (look === "void") { if (o.sea) fill(o.sea); return line("ink3", 0.9); }
  fill(ice(f));
  // Held slate is deepened, so that it parts from the pale grey of ground held only as published.
  if (look === "held") { fill(t.fill); if (t === f.c.stock) fill(t.line, f.theme === "dark" ? 0.24 : 0.13); line(t.line, t === f.c.stock ? 2 : 1.6); }
  if (look === "short") { fill(t.fill); line(t.line, 1.6, { dash: 9 * k + " " + 5 * k, cap: "butt" }); }
  if (look === "idea") { fill(t.fill, 0.55); line(t.line, 1.5, { dash: "0.1 " + 4 * k, opacity: 0.8 }); }
  if (look === "published") { fill(f.theme === "dark" ? f.c.rule : f.c.obstacle.fill); line("ink2", 1.1); }
  if (look === "carried") { fill(t.fill, 0.14); line(t.line, 0.9, { opacity: 0.6 }); }
  if (look === "attack") { fill("url(#attack)"); line("ink", 2); }
  if (look === "proofs") { fill("url(#proofs)"); line("ink2", 1.5); }
  if (look === "dominated") { fill("url(#beaten)"); line("ink3", 1); }
  if (look === "open") line("ink", 1.9, { dash: 7 * k + " " + 4.5 * k, cap: "butt" });
}
// The look of a cell of data/atlas.json.
const LOOK = { "held by an idea": "idea", "held short of the goal": "short" };
export const lookOf = (c) => (c.verdict === "barred" ? (/proof/.test(c.force ?? "") ? "proofs" : "attack") : c.verdict === "held" && c.as_published ? "published" : LOOK[c.verdict] ?? c.verdict);
// Ground on which designs stand, priced or not.
export const standing = (look) => /^(held|short|idea|published)$/.test(look);
