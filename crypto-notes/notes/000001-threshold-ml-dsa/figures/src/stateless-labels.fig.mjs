import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

// The product of the note's example, on the general form. Places on a bar are an example.
export default figure({ pad: 14, alt: "Top: stored seeds give the nonce and short masks from message, attempt and place, and a product's mask from place and view, a hash of message, attempt and returned values. Middle: a mask that ignores the view serves a true and a false value, and the gap between the answers shows a secret. Bottom: a mask that reads the view repeats its answer, or is fresh after a false value, whose check fails before any opening without a fresh mask." }, (f) => {
  const head = (y, s) => f.text(28, y, s, { weight: 600 }), small = (x, y, s, o) => f.text(x, y, s, { size: SIZE.small, ...o }), fill = (t) => f.tone(t).fill;
  const cell = (x, y, w, h, tone = "public") => f.rect(x, y - h / 2, w, h, { fill: tone === "ink" ? "ink" : fill(tone), stroke: tone, sw: 1.3, r: 4 });
  const cross = (x, y) => { f.circle(x, y, 8, { fill: "panel" }); for (const s of [1, -1]) f.line([x - 4.5, y - s * 4.5], [x + 4.5, y + s * 4.5], { stroke: "ink", sw: 2 }); };

  // Two kinds of label. Both name the place in the computation.
  const ty = 118, yu = 66, yl = 178, sx = 350;
  f.panel(12, 12, 616, 194); head(36, "Stored seeds turn a public label into a shared value");
  const mu = cell(28, ty, 104, 44); small(mu.cx, ty, T`message $\mu$,` + "\nattempt $a$", { anchor: "middle", leading: 1.15 });
  const back = [0, 1, 2].map((i) => { const b = cell(136 + i * 34, ty, 30, 44); f.sign(b.cx, ty, "public"); return b; }), end = back[2].r;
  f.note((136 + end) / 2, ty - 34, "returned values", { anchor: "middle" });
  const seeds = f.rect(sx, yu - 15, 60, yl - yu + 30, { fill: fill("seed"), stroke: "seed", sw: 1.4, r: 7 }); small(seeds.cx, seeds.cy, "secret\nseeds", { anchor: "middle", tone: "seed", weight: 600, leading: 1.15 });
  f.arrow(mu.top, [sx, yu], { via: [[mu.cx, yu]], tone: "public", sw: 2 });
  const place = cell(254, ty - 9, 80, 40); f.text(place.cx, place.cy, "place in\nthe circuit", { size: SIZE.min, anchor: "middle", leading: 1.1 }); f.arrow(place.right, [sx, place.cy], { tone: "public", sw: 2, gap: 1.5 });
  f.note(place.cx, place.b + 12, "in both labels", { anchor: "middle", size: SIZE.min });
  const bm = (28 + end) / 2, V = f.value(326, yl, "view $V$", "public", { anchor: "end", h: 30, size: SIZE.small });
  f.brace([28, ty + 26], [end, ty + 26], null, { tone: "public" }); f.arrow([bm, ty + 41], V.left, { via: [[bm, yl]], tone: "public", sw: 2, gap: 1 }); f.note(bm - 10, yl - 1, "each party\nhashes", { anchor: "end", size: SIZE.min, leading: 1.1 });
  f.arrow(V.right, [sx, yl], { tone: "public", sw: 2, gap: 1.5 });
  const out = (y, s, n, d) => { const b = f.value(432, y, s, "shared", { anchor: "start", w: 180, h: 30, size: SIZE.small, stack: false }); f.arrow([seeds.r, y], b.left, { tone: "shared", sw: 2, gap: 1.5 }); small(b.cx, y + d, n, { anchor: "middle", tone: "shared", weight: 600 }); };
  out(yu, "nonce, short masks", "the same in every run", 28); out(yl, "product mask $[l]$", "fresh if a value changes", -28);

  // One request: what the coordinator has returned, the mask, and the product moved by the mask to the opened value.
  const X0 = 286, X1 = 612, P1 = 508, P2 = 564, L = 156, o = { size: 16, h: 28, stack: false };
  const tape = (y, s, bad) => { f.note(28, y - 24, s); let b = cell(28, y, 28, 22);
    for (let i = 0; i < 3; i++) b = bad && i === 2 ? cell(59 + i * 19, y, 34, 22, "ink") : cell(59 + i * 19, y, 16, 22);
    if (bad) f.text(b.cx, y, T`$+\delta$`, { size: SIZE.small, anchor: "middle", color: "bg" }); return b; };
  const bar = (y, bad, m, mask, tint, dx = 0) => { const p = bad ? P2 : P1, t = (x, s, tone) => f.text(x, y - 20, s, { size: 16, tone, anchor: "middle" });
    f.rect(X0, y - 5, X1 - X0, 10, { fill: tint ? fill("public") : "rule", stroke: tint ? "public" : undefined, sw: 1, r: 0 });
    f.arrow([p, y], [m, y], { tone: "shared", sw: 2, gap: 10 });
    for (const [x, tone] of [[p, "shared"], [m, "public"]]) { f.circle(x, y, 9, { fill: "panel", layer: "top" }); f.sign(x, y, tone, 7); }
    t(p, bad ? T`$[u(v + \delta)]$` : "$[uv]$", "shared"); t(m, bad ? "$m_2$" : "$m_1$", "public"); t((p + m) / 2 + dx, mask, "shared"); };

  // The attack.
  const Y = 216, a1 = Y + 76, a2 = a1 + 56;
  f.panel(12, Y, 616, 196); head(Y + 24, "Attack: a mask that ignores the view serves twice");
  const one = f.value(238, (a1 + a2) / 2, "$[l]$", "shared", { ...o, w: 54, h: 84 });
  [[a1, "true values", false], [a2, "one false value", true]].forEach(([y, s, bad]) => { const t = tape(y, s, bad);
    f.arrow(t.right, [one.l, y], { color: "ink3", dash: "3 4", head: false, sw: 1.6 }); cross(168, y); bar(y, bad, (bad ? P2 : P1) - L, T`$-\,[l]$`, false, bad ? -22 : 0); });
  for (const [x, tone] of [[P1 - L, "public"], [P1, "shared"]]) { f.line([x, a1 + 9], [x, a2 + 11], { stroke: tone, sw: 1.2, dash: "3 3" }); f.brace([x, a2 + 12], [x + P2 - P1, a2 + 12], null, { tone }); }
  f.text((P1 + P2) / 2, a2 + 42, T`$[\delta u]$`, { size: 16, tone: "shared", anchor: "middle" });
  f.text((P1 + P2) / 2 - L, a2 + 42, T`$m_2 - m_1 = \delta u$`, { size: 16, tone: "public", anchor: "middle" });
  small(28, a2 + 42, "The gap shows the secret $u$.", { weight: 600 });

  // The rule.
  const Z = 422, b1 = Z + 76;
  f.panel(12, Z, 616, 295); head(Z + 24, "Rule: the mask reads the view");
  let last;
  [["true values", false], ["asked again", false], ["one false value", true]].forEach(([s, bad], i) => { const y = b1 + 56 * i, t = tape(y, s, bad);
    const v = f.value(168, y, bad ? "$V'$" : "$V$", "public", { ...o, w: 36, sign: false }), m = f.value(238, y, bad ? "$[l']$" : "$[l]$", "shared", { ...o, w: 54 });
    f.arrow(t.right, v.left, { tone: "public", gap: 1.5 }); f.arrow(v.right, m.left, { tone: "shared", gap: 1.5 });
    bar(y, bad, bad ? 306 : P1 - L, bad ? T`$-\,[l']$` : T`$-\,[l]$`, bad); last = v;
    if (i === 1) small(X1, y - 20, "a repeat", { anchor: "end", tone: "public", weight: 600 }); });
  const b3 = last.cy;
  f.brace([X0, b3 + 12], [X1, b3 + 12], null, { tone: "public" }); small((X0 + X1) / 2, b3 + 42, "a fresh mask, so $m_2$ is uniform", { anchor: "middle", tone: "public", weight: 600 });
  const g = f.gate(last.cx, b3 + 76, "check", { size: SIZE.small, h: 30, w: 92 }); f.arrow(last.bottom, g.top);
  small(g.r + 10, g.cy - 10, "fails, so nothing opens without a fresh mask", { weight: 600 });
  f.note(g.r + 10, g.cy + 10, "each view meets it, and only true values pass");

  const yk = 726; f.legend(28, yk, 330, [["shared", "shared, in brackets"], ["public", "open"]]);
  f.rect(280, yk + 4, 30, 10, { fill: "rule", r: 0 }); f.note(318, yk + 9, "numbers modulo $q$");
});
