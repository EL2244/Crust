import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

// Five parties with two corrupt, and six in the last panel. In all panels a column is a point, one for each party.
// The curves are drawn over the reals. The sum in the second panel is the sum of ten such curves, at a scale of its own.
const bad = [2, 4], sets = []; for (let a = 1; a <= 5; a++) for (let b = a + 1; b <= 5; b++) sets.push([a, b]);
const phi = ([a, b]) => (t) => (t - a) * (t - b) / (a * b);
const val = { 12: 0, 13: 0, 14: 1, 15: 1, 23: 1, 24: 1, 25: 1, 34: 0, 35: 1, 45: 1 };
// The polynomial through the given points.
const through = (pts) => (x) => pts.reduce((s, [a, v]) => s + v * pts.reduce((p, [b]) => (a === b ? p : p * (x - b) / (a - b)), 1), 0);
export default figure({ alt: "Four panels whose columns are parties. Each set of two among five parties has a seed that the other three hold, so corrupt parties 2 and 4 lack one. Each seed gives a curve, zero on its set, and the curves add up to a sharing of m. For a gate, five parties send one padded bit each, and xy minus m opens. Six parties send five masked bits each, and five masked values open at each of two points." }, (f) => {
  const head = (x, y, s) => f.text(x, y, s, { weight: 600 }), small = (x, y, s, o) => f.text(x, y, s, { size: SIZE.small, ...o }), fill = (t) => f.tone(t).fill;
  const who = (x, y, j) => f.party(x, y, String(j), { r: 12, size: SIZE.min, corrupt: bad.includes(j) });
  const L = 12, R = 326, W = 302, H1 = 364, Y = 12 + H1 + 12, H2 = 348;
  const dot = (x, y, tone, r = 5) => f.circle(x, y, r, { fill: tone, stroke: "panel", sw: 1.2, layer: "top" });
  const ring = (x, y) => f.circle(x, y, 5, { fill: "panel", stroke: "public", sw: 2.2, layer: "top" });
  const none = (x, y) => f.circle(x, y, 4.5, { fill: "panel", stroke: "ink2", sw: 1.2, dash: "2 2", layer: "top" });
  const trace = (g, t0, t1, px, py, o) => f.poly(Array.from({ length: 61 }, (_, i) => { const t = t0 + (t1 - t0) * i / 60; return [px(t), py(g(t))]; }), { open: true, ...o });

  // Who holds which seed.
  const y0 = 102, dy = 21, hy = y0 + 5 * dy;
  f.panel(L, 12, W, H1); head(L + 16, 36, "A seed for each set of two");
  { const cx = (j) => L + 72 + j * 40;
    for (let j = 1; j <= 5; j++) who(cx(j), 70, j);
    f.note(L + 16, 70, "set $U$");
    for (const j of bad) f.rect(cx(j) - 14, y0 - 13, 28, 9 * dy + 26, { fill: f.c.obstacle.fill, stroke: "ink3", sw: 1, r: 8 });
    sets.forEach((U, i) => { const y = y0 + i * dy, hit = U.join() === bad.join();
      if (hit) f.rect(L + 10, y - 11, W - 20, 22, { fill: fill("secret"), stroke: "secret", sw: 1.6, r: 6 });
      small(L + 20, y, U.join(", "), { color: hit ? "ink" : "ink2", weight: hit ? 600 : 400, size: SIZE.min });
      for (let j = 1; j <= 5; j++) U.includes(j) ? none(cx(j), y) : dot(cx(j), y, "secret"); });
    dot(L + 44, 326, "secret"); f.note(L + 56, 326, "holds"); none(L + 120, 326); f.note(L + 132, 326, "lacks"); f.party(L + 196, 326, "", { r: 7, corrupt: true }); f.note(L + 210, 326, "corrupt");
    small(L + W / 2, 352, "2 and 4 together lack one seed", { anchor: "middle", tone: "secret", weight: 600 }); }

  // From values to points.
  f.panel(R, 12, W, H1); head(R + 16, 36, "Shamir points with no message");
  { const cx = (t) => R + 72 + t * 40, A = 22;
    for (let j = 1; j <= 5; j++) who(cx(j), 70, j);
    small(cx(0), 70, "0", { anchor: "middle", color: "ink2" });
    f.rect(cx(3) - 14, 90, 28, 226, { stroke: "ink2", sw: 1.2, r: 8, dash: "4 3" });
    [[[1, 4], 122], [[2, 3], 178], [[2, 4], hy + A]].forEach(([U, y]) => { const v = val[U.join("")], g = (t) => v * phi(U)(t), py = (u) => y - u * A;
      f.line([cx(0) - 8, y], [cx(5) + 14, y], { stroke: "ink3", sw: 0.8 });
      trace(g, 0, 5, cx, py, { stroke: "secret", sw: 1.8 });
      f.text(cx(0) - 12, py(v), "$m_{" + U.join(",") + "}$", { anchor: "end", tone: "secret", size: 16 });
      f.rect(cx(0) - 4.5, py(v) - 4.5, 9, 9, { fill: "secret", r: 1.5, layer: "top" });
      for (let j = 1; j <= 5; j++) U.includes(j) ? none(cx(j), y) : dot(cx(j), py(g(j)), "secret", 4.5); });
    f.arrow([L + W - 10, hy], [R + 24, hy], { tone: "secret", gap: 1 });
    for (let t = 0; t <= 5; t++) for (const k of [0, 1, 2]) f.circle(cx(t), 243 + 5 * k, 1.1, { fill: "ink2" });
    f.line([R + 16, 262], [cx(5) + 16, 262], { stroke: "ink2" }); f.text(R + 22, 248, "$+$", { color: "ink2", anchor: "middle" });
    const S = (t) => sets.reduce((s, U) => s + val[U.join("")] * phi(U)(t), 0), ys = [0, 1, 2, 3, 4, 5].map(S), lo = Math.min(...ys), hi = Math.max(...ys), py = (u) => 306 - (u - lo) / (hi - lo) * 28;
    trace(S, 0, 5, cx, py, { stroke: "shared", sw: 2.2 });
    f.circle(cx(0), py(S(0)), 9, { fill: "panel", layer: "top" }); f.sign(cx(0), py(S(0)), "shared", 7); f.text(cx(0) - 14, py(S(0)), "$[m]$", { anchor: "end", tone: "shared" });
    for (let j = 1; j <= 5; j++) dot(cx(j), py(S(j)), "secret", 5.5);
    small(cx(5) + 16, 275, "degree $f$", { anchor: "end", tone: "shared" });
    small(R + W / 2, 342, "a curve is zero on its set, so\neach party can add its column", { anchor: "middle", tone: "secret", weight: 600 }); }

  // A point in five bits, the lowest at the bottom.
  const c = 19, top = Y + 166, end = top + 5 * c, col = (x, kind) => kind.forEach(([tone, s], i) => { const y = top + i * c;
    if (tone === "off") { f.rect(x - 11, y, 22, c - 2, { stroke: "ink3", sw: 1, r: 3, dash: "3 2" }); small(x, y + c / 2 - 1, s, { anchor: "middle", color: "ink2", size: SIZE.min }); return; }
    f.rect(x - 11, y, 22, c - 2, { fill: fill(tone), stroke: tone, sw: 1.2, r: 3 });
    if (s) small(x, y + c / 2 - 2, s, { anchor: "middle" }); else f.sign(x, y + c / 2 - (tone === "encrypted" ? 1.5 : 1), tone, tone === "secret" ? 3 : 4.2); });
  const rep = (n, k) => Array(n).fill(k), py = (u) => Y + 118 - u * 18, id = (x) => x;

  // One gate.
  f.panel(L, Y, W, H2); head(L + 16, Y + 24, "A gate: one bit from each");
  { const cx = (t) => L + 72 + t * 40 - (t ? 0 : 28);
    for (let j = 1; j <= 5; j++) { who(cx(j), Y + 56, j); col(cx(j), [...rep(4, ["secret"]), ["encrypted"]]); }
    small(cx(0), Y + 56, "0", { anchor: "middle", color: "ink2" });
    small(cx(3), Y + 86, "$xy - m$, degree $2f$", { anchor: "middle", tone: "shared" });
    const P = through([[cx(0), 0.5], [cx(1), -0.6], [cx(3), 0.6], [cx(4), -0.2], [cx(5), 0.1]]);
    trace(P, cx(0), cx(5), id, py, { stroke: "shared", sw: 2 });
    for (let j = 1; j <= 5; j++) dot(cx(j), py(P(cx(j))), "secret"); ring(cx(0), py(P(cx(0))));
    small(cx(3), top - 15, "times the Lagrange weight", { anchor: "middle", tone: "secret" }); f.note(cx(0), top - 15, "sum", { anchor: "middle" });
    col(cx(0), [...rep(4, ["off", "0"]), ["public", "$e$"]]);
    f.arrow([cx(1) - 12, end - c / 2 - 1], [cx(0) + 11, end - c / 2 - 1], { tone: "public" });
    f.brace([cx(1) - 11, end + 1], [cx(5) + 11, end + 1], "lowest bits go, under pads", { tone: "encrypted" });
    const e = f.value(L + 10, Y + H2 - 28, "$e = xy - m$", "public", { anchor: "start", size: SIZE.small, h: 28, w: 116 });
    const z = f.value(L + W - 10, Y + H2 - 28, "$[xy] = [m] + e$", "shared", { anchor: "end", size: SIZE.small, h: 28, stack: false });
    f.arrow([cx(0), end - 1], [cx(0), e.t], { tone: "public" }); f.arrow(e.right, z.left, { tone: "public", gap: 2 }); }

  // A spare party.
  f.panel(R, Y, W, H2); head(R + 16, Y + 24, "A spare party: half a bit per gate");
  { const cx = (t) => (t > 0 ? R + 84 : R + 64) + t * 32;
    for (let j = 1; j <= 6; j++) { who(cx(j), Y + 56, j); col(cx(j), rep(5, ["encrypted"])); }
    small(cx(0), Y + 56, "0", { anchor: "middle", color: "ink2" }); f.text(cx(-1), Y + 56, "$a$", { anchor: "middle", color: "ink2" });
    small(cx(6) + 12, Y + 86, "ten masked gates, degree $2f + 1$", { anchor: "end", tone: "encrypted" });
    for (const t of [-1, 0]) col(cx(t), rep(5, ["public"]));
    const P = through([[cx(-1), 0.8], [cx(0), -0.6], [cx(2), 0.5], [cx(3), -0.1], [cx(5), -0.3], [cx(6), 0.5]]);
    trace(P, cx(-1), cx(6), id, py, { stroke: "encrypted", sw: 2 });
    for (const t of [-1, 0, 1, 2, 3, 4, 5, 6]) { const x = cx(t), y = py(P(x)); if (t > 0) { f.line([x, y + 7], [x, top - 3], { stroke: "ink3", sw: 1, dash: "2 3" }); dot(x, y, "encrypted"); } else ring(x, y); }
    f.note(cx(-0.5), top - 15, "interpolate", { anchor: "middle", size: SIZE.min });
    f.arrow([cx(1) - 12, top + 2.5 * c - 1], [cx(0) + 11, top + 2.5 * c - 1], { tone: "public" });
    f.brace([cx(-1) - 11, end + 1], [cx(0) + 11, end + 1], null, { tone: "public" });
    f.brace([cx(1) - 11, end + 1], [cx(6) + 11, end + 1], "all five go, masked", { tone: "encrypted" });
    const e = f.value(R + 10, Y + H2 - 28, "five values $e$ at $a$, five at 0", "public", { anchor: "start", size: SIZE.small, h: 28 });
    f.arrow([cx(-0.5), end + 17], [cx(-0.5), e.t], { tone: "public", gap: 1 }); }
});
