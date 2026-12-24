import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

// Frazil in three rounds. Time runs down, and each lane follows one attempt. A ring shows one coefficient of w modulo q.
export default figure({ alt: "Time runs down, and three lanes follow three attempts. Ahead of the message each commitment w opens. In round 1 a coin shifts each w, so each challenge c is fresh. In round 2 a masked number v opens and fixes a hidden bit b. In round 3 the releases nest. Attempt 1 fails, and its reject seeds open attempt 2, whose accept seeds open the response z. Attempt 3 stays shut, and its nonce goes back once the signers are shown the accept seeds." }, (f) => {
  const X = [217, 373, 529], W = 150, top = 12, bot = 722, ax = 18, gx = 32, d = 34;
  const moves = [[0.09, 0.47], [0.62, 0.90], [0.36, 0.93]];
  const lock = (x, y, open) => { const r = 6.5, tone = "encrypted", o = { layer: "top" }, lift = open ? 4 : 0;
    f.circle(x, y, 15, { fill: "bg", stroke: tone, sw: open ? 1.3 : 2.2, ...o });
    f.path("M" + (x - 4) + " " + (y + (open ? -4.5 : 0)) + "V" + (y - 3 - lift) + "a4 4 0 0 1 8 0V" + y, { stroke: tone, sw: 1.8, ...o });
    f.rect(x - r, y - 1, 2 * r, 9.5, { fill: open ? "bg" : tone, stroke: tone, sw: 1.6, r: 1.8, ...o }); };
  const ring = (cx, cy, a, b) => { const m = 24, at = (t, r) => [cx + r * Math.sin(2 * Math.PI * t), cy - r * Math.cos(2 * Math.PI * t)];
    const dot = (t, o) => { const p = at(t, m); f.circle(p[0], p[1], o.r, { ...o, layer: "top" }); };
    f.circle(cx, cy, m, { fill: "bg", stroke: "rule", sw: 9 });
    dot(b ?? a, { r: 6.5, fill: "public", stroke: "bg", sw: 1.5 });
    if (b !== undefined) { dot(a, { r: 4.6, fill: "bg", stroke: "ink2", sw: 1.6 }); f.arrow(at(a, m), at(b, m), { tone: "public", sw: 1.8, gap: 7.5 }); } };
  // A signer's two seeds for one attempt: shown (public) or still in shares.
  const seeds = (cx, cy, s, shown) => { const role = shown ? "public" : "shared", t = f.tone(role), b = f.rect(cx - 31, cy - 30, 62, 60, { fill: t.fill, stroke: role, sw: shown ? 2.2 : 1.3, r: 7 });
    f.sign(cx, b.t + 13, role); f.text(cx, b.t + 23, s + "\nseeds", { size: SIZE.min, anchor: "middle", v: "top", leading: 1.1, weight: shown ? 600 : 400 }); return b; };
  const never = (a, via, b) => f.arrow(a, b, { via, color: "ink3", dash: "3 4", head: false, sw: 1.6 });
  const cross = (x, y) => { f.circle(x, y, 7, { fill: "bg" }); for (const s of [1, -1]) f.line([x - 4.5, y - s * 4.5], [x + 4.5, y + s * 4.5], { stroke: "ink", sw: 2 }); };

  X.forEach((x, i) => { f.panel(x - W / 2, top, W, bot - top); f.text(x, 33, "attempt " + (i + 1), { anchor: "middle", weight: 600 }); });
  // The time axis.
  const ym = 146, stop = (y, h, s, dot = true) => { if (dot) f.circle(ax, y, 5, { fill: "ink2", stroke: "bg", sw: 2, layer: "top" }); const t = f.text(gx, y, h, { weight: 600 }); f.note(gx, t.b + 4, s, { v: "top", width: 110 }); };
  f.line([ax, top + 4], [ax, ym], { stroke: "ink3", sw: 2, dash: "4 4" }); f.arrow([ax, ym], [ax, bot], { sw: 2, gap: 0 });

  // Ahead of the message.
  const y0 = 88; stop(66, "Ahead", "commitments\nopen", false);
  X.forEach((x, i) => { const y = f.value(x - d - 4, y0, T`$[\bar{\mathbf{y}}]$`, "shared", { size: 16, w: 58, stack: false }); f.arrow(y.right, [x + d + 2 - 29, y0], { gap: 1.5 });
    ring(x + d + 2, y0, moves[i][0]); f.text(x + d + 2, y0, T`$\mathbf{w}$`, { anchor: "middle", tone: "public" }); });
  f.line([ax, ym], [628, ym], { stroke: "ink", sw: 1.6, dash: "6 4" });
  f.value(6, ym, T`message $\mu$`, "public", { anchor: "start", size: 15 });

  // Round 1: the coin, the shift and the challenges.
  const y1 = 194, y2 = 266; stop(y1, "Round 1", "a late coin\nshifts them,\nso $c$ is fresh");
  const coin = f.value(X[1], y1, "coin", "public", { w: 2 * 156 + 130, h: 30, size: 16 });
  const C = X.map((x, i) => { f.arrow([x + d + 2, coin.b], [x + d + 2, y2 - 29], { tone: "public" }); ring(x + d + 2, y2, ...moves[i]);
    const c = f.value(x - d - 4, y2, "$c$", "public", { size: 16, w: 52 }); f.arrow([x + d + 2 - 29, y2], c.right, { gap: 1.5 }); return c; });

  // Round 2: one masked number for each attempt, and a bit that stays in shares.
  const y3 = 344; stop(y3, "Round 2", "one masked\nnumber each");
  const B = X.map((x, i) => { const v = f.value(x - d - 4, y3, "$v$", "public", { size: 16, w: 52 }), b = f.value(x + d + 2, y3, "$[b]$", "shared", { size: 16, w: 58, stack: false });
    f.arrow(C[i].bottom, v.top); f.arrow(v.right, b.left, { gap: 1.5 }); return b; });

  // Round 3: nested releases.
  const t = 400, u = 644, ys = 472, yl = 527, yz = 594, Lx = [142, 295, 451]; stop(430, "Round 3", "a failure\nopens the\nnext release");
  Lx.forEach((l, i) => f.rect(l, t + 12 * i, 604 - 13 * i - l, u - t - 25 * i, { fill: i === 2 ? f.tone("encrypted").fill : "bg", stroke: "encrypted", sw: i === 2 ? 2.4 : 1.4, r: 10, dash: i === 2 ? undefined : "5 3" }));
  const a1 = seeds(X[0] - d, ys, "accept", false), r1 = seeds(X[0] + d, ys, "reject", true), a2 = seeds(X[1] - d, ys, "accept", true), r2 = seeds(X[1] + d, ys, "reject", false);
  f.arrow([r1.cx, B[0].b], r1.top, { tone: "shared", sw: 2 }); f.text(r1.cx - 8, 424, "$b = 0$", { size: SIZE.small, anchor: "end" });
  f.arrow([r2.cx, B[1].b], a2.top, { via: [[r2.cx, 382], [a2.cx, 382]], tone: "shared", sw: 2 }); f.text(a2.cx + 9, 426, "$b = 1$", { size: SIZE.small });
  f.arrow([X[2] + d, B[2].b], [X[2] + d, t + 24], { tone: "shared", sw: 2 });
  const z1 = f.value(a1.cx, yz, T`$[\mathbf{z}]$`, "encrypted", { size: 16, w: 62 }), z2 = f.value(a2.cx, yz, T`$\mathbf{z}$`, "public", { size: 16, w: 50, sw: 2.2 });
  never(a1.bottom, [], z1.top); cross(a1.cx, 539);
  f.arrow(r1.bottom, [Lx[1] - 15, yl], { via: [[r1.cx, yl]], tone: "public", sw: 2.2, gap: 1.5 }); lock(Lx[1], yl, true);
  f.arrow(a2.bottom, z2.top, { tone: "public", sw: 2.2 });
  never(r2.bottom, [[r2.cx, yl]], [Lx[2] - 15, yl]); cross(r2.cx + 12, yl); lock(Lx[2], yl, false);
  f.text(523, 500, "stays shut", { anchor: "middle", tone: "encrypted", weight: 600 }); f.text(523, 518, T`$b$ and $\mathbf{z}$` + "\nnever show", { size: SIZE.small, anchor: "middle", v: "top", tone: "encrypted" });

  // The outcome.
  const yo = 676;
  f.text(X[0], yo, "spent", { anchor: "middle", color: "ink2", weight: 600, size: SIZE.small }); f.text(X[1], yo, "signature", { anchor: "middle", tone: "public", weight: 600, size: SIZE.small });
  const back = f.text(X[2] + 7, yo, "nonce goes back", { anchor: "middle", weight: 600, size: SIZE.small }); f.note(back.cx, yo + 23, "for a new coin", { anchor: "middle" });
  // A signer that is shown its accept seed frees the attempts behind the pass.
  f.arrow([a2.cx, 554], [back.l - 5, yo], { via: [[437, 554], [437, yo]], tone: "public", sw: 2.2, gap: 0 }); f.text(430, 561, "shown,\nthey free\nthe rest", { size: SIZE.min, anchor: "end", v: "top", leading: 1.15, tone: "public" });
  f.note(gx, bot - 12, "time");
  f.legend(gx, 580, 90, [["shared", "shared"], ["public", "open"], ["encrypted", "locked"]]);
  f.arrow([back.r + 3, yo], [X[2] + d + 2 + 29, y0], { via: [[620, yo], [620, y0]], color: "ink", sw: 2 });
});
