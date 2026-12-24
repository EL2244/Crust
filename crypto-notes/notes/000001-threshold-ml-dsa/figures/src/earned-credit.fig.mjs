import { figure, SIZE } from "./kit.mjs";

// One axis for all three panels: attempts opened, with processes laid end to end. K = 5 and D = 9 are row 10 of proofs/rime-earned.md.
// The costs are an example, and attempts above the threshold are drawn far more often than they occur.
const K = 5, D = 9, N = 55, X0 = 56, u = 10, px = (a) => X0 + u * a;
// Each process: the attempt at which it starts, its sessions, and the sessions after which it is asked (w: wait, r: response).
const P = [[0, 5, { 1: "w", 2: "r", 4: "r" }, "a process"], [25, 3, { 2: "r" }, "after a restart"], [40, 3, { 2: "r" }, "a second, side by side"]];
// The attempts that are answered. The first is asked for at the wait, and again after the next session opens.
const asked = [4, 19, 34, 49], over = { 13: 1.3, 19: 1.5, 27: 1.2, 38: 1.4 };
const noise = (k) => { const x = Math.sin(k * 127.1 + 311.7) * 43758.5453; return x - Math.floor(x); };
export default figure({ alt: "Three panels run along one party's opened attempts. Top: for responses, the proof pays each response at a threshold and each attempt only above it. Middle: a credit in memory starts at zero, rises by K when K attempts open, falls by D for each response, and answers wait if it would fall under zero. A restart or a second process starts at zero. Bottom: summed over all processes, responses never pass the line of attempts over D." }, (f) => {
  const head = (y, s) => f.text(28, y, s, { weight: 600 }), small = (x, y, s, o) => f.text(x, y, s, { size: SIZE.small, ...o }), fill = (t) => f.tone(t).fill;
  const L = X0 - 6, R = px(N) + 4;

  // The two payments.
  const B = 152, h = 50, th = B - h, paid = { fill: fill("budget"), stroke: "budget", sw: 1.6, r: 1 };
  f.panel(12, 12, 616, 224); head(36, "What the proof pays for responses"); f.note(612, 36, "accept bits are paid apart", { anchor: "end" });
  f.note(28, 59, "a bar is an attempt, as tall as its response would cost");
  for (let a = 0; a < N; a++) { const c = over[a] ?? 0.3 + 0.6 * noise(a + 3), x = px(a - a % K) + 4 + 9 * (a % K), on = asked.includes(a);
    if (on) f.rect(x - 1, th, 8, h, { fill: fill("budget"), r: 1 });
    f.rect(x, B - h * Math.min(c, 1), 6, h * Math.min(c, 1), { fill: on ? "budget" : "ink3", opacity: on ? 0.45 : 0.5, r: 1 }); if (on) f.rect(x - 1, th, 8, h, { ...paid, fill: "none" });
    if (c > 1) f.rect(x - 1.8, B - h * c, 9.6, h * (c - 1), { fill: "budget", r: 1 });
    if (on) f.sign(x + 3, B + 11, "public", 5.4); else f.circle(x + 3, B + 11, 2.3, { fill: "secret" }); }
  f.line([L, B], [R, B], { stroke: "ink3" });
  f.line([L, th], [R, th], { stroke: "ink", dash: "5 4", sw: 1.4, layer: "top" }); small(L, th - 12, "threshold on cost");
  f.brace([px(45) + 3, th - 5], [px(50) - 3, th - 5], "a session of $K$ attempts", { flip: true });
  f.rect(31, 186, 7, 16, paid); small(46, 194, "up to $Q$ responses, each at the threshold", { tone: "budget" });
  f.rect(30.5, 212, 8, 12, { fill: "budget", r: 1 }); small(46, 218, "up to $Q_a$ attempts, each only above it (rarer than drawn)", { tone: "budget" });
  for (const [y, role, s] of [[194, "public", "sent, masked if sets vary"], [218, "secret", "kept secret"]]) { f.sign(605, y, role); f.note(590, y, s, { anchor: "end" }); }

  // The credit.
  const Y = 248, H = 246, Z = Y + 190, v = 10, py = (c) => Z - v * c, ev = [];
  f.panel(12, Y, 616, H); head(Y + 24, "A process keeps a credit in memory");
  f.note(28, Y + 47, "one capped integer per key and coordinator, never stored, copied or refunded");
  f.line([L, py(D)], [R, py(D)], { stroke: "ink2", dash: "5 4", sw: 1.2 }); f.text(L - 6, py(D), "$D$", { anchor: "end" }); small(L - 6, Z, "0", { anchor: "end" });
  P.forEach(([s, n, q, name], i) => { let c = 0; const pts = [[px(s), Z]], moves = [];
    for (let k = 1; k <= n; k++) { const from = pts[pts.length - 1]; c += K; const x = px(s + k * K); pts.push([x, py(c)]); moves.push([from, [x, py(c)], "budget"]);
      if (q[k]) ev.push([q[k], x, c]); if (q[k] === "r") { moves.push([[x, py(c)], [x, py(c - D)], "public"]); c -= D; pts.push([x, py(c)]); } }
    const e = px(s + n * K); f.poly([...pts, [e, Z]], { fill: fill("budget"), sw: 0 }); moves.forEach(([a, b, tone]) => f.arrow(a, b, { tone, sw: 2, gap: q[1] === "w" && b[0] === px(K) ? 5 : 1.5 }));
    f.brace([px(s) + 2, Z + 6], [e - 2, Z + 6], name); f.circle(px(s), Z, 5, { fill: "ink", stroke: "panel", sw: 1.5, layer: "top" });
    if (i === 0) f.arrow([e, py(c)], [e, Z], { color: "ink", dash: "3 3", sw: 1.6, gap: 6 });
    if (i === 1) f.line([e + 3, py(c)], [e + 26, py(c)], { stroke: "budget", dash: "3 4", sw: 2 }); });
  f.line([L, Z], [R, Z], { stroke: "ink3" });
  ev.forEach(([t, x, c]) => { if (t === "r") return f.sign(x, py(c) - 9, "public", 6);
    f.line([x, py(c) - 5], [x, py(D)], { stroke: "secret", sw: 1.6, dash: "2 3" }); f.circle(x, py(c), 5.5, { fill: "secret", stroke: "panel", sw: 1.5, layer: "top" }); small(x - 8, py(c) - 17, "*wait*", { anchor: "end", weight: 600 }); });
  small(px(10) + 7, py(7.2), "$-D$", { size: 16, tone: "public" }); small(px(10) + 12, py(10) - 10, "response", { tone: "public" });
  f.arrow([px(K), py(D) - 2], [px(10) - 7, py(10) - 10], { bend: -0.22, sw: 1.4, gap: 1.5 }); f.note(28, py(11.2), "asked again");
  small(px(25) + 8, py(6.4), "lost"); small(px(41.2), py(7.6), "not shared", { anchor: "middle" });
  small(px(14.4) + 11, py(5.4) + 11, "$+K$ at Open", { tone: "budget", anchor: "middle", rotate: -45 });

  // The sum.
  const W = Y + H + 12, G = 230, O = W + 188, r = 22, qy = (n) => O - r * n, st = [[px(0), O]];
  f.panel(12, W, 616, G); head(W + 24, "Summed over all credits, the ratio holds");
  let n = 0; ev.filter((e) => e[0] === "r").forEach(([, x]) => { st.push([x, qy(n)]); n++; st.push([x, qy(n)]); }); st.push([px(N), qy(n)]);
  f.poly([[px(0), O], [px(N), qy(N / D)], ...st.slice().reverse()], { fill: fill("budget"), sw: 0 });
  f.arrow([L, O], [R + 6, O], { color: "ink3", gap: 0 }); f.line([px(N), O + 5], [px(N), qy(N / D)], { stroke: "ink3", dash: "3 3", sw: 1.2 });
  f.line([px(0), O], [px(N), qy(N / D)], { stroke: "ink", sw: 2 });
  let m = 0; P.forEach(([s, k, q], i) => { if (i) f.line([px(s), qy(m)], [px(s + k * K), qy(m + k * K / D)], { stroke: "ink", sw: 1.4, dash: "5 4" });
    f.circle(px(s), qy(m), 5, { fill: "ink", stroke: "panel", sw: 1.5, layer: "top" }); m += Object.values(q).filter((t) => t === "r").length; });
  f.poly(st, { open: true, stroke: "public", sw: 2.5 });
  f.note(28, W + 47, "one party, one key; nobody keeps $Q_a$ or $Q$");
  small(px(40), qy(40 / D) - 15, "all attempts over $D$", { anchor: "end", weight: 600 });
  small(px(11), qy(0.48), "responses", { tone: "public", weight: 600 });
  { const t = small(px(N) - 10, qy(0.9), "a process’s own attempts over $D$", { anchor: "end" }); f.line([t.l - 34, qy(0.9) + 3], [t.l - 8, qy(0.9) - 3], { stroke: "ink", sw: 1.4, dash: "5 4" }); }
  f.note(px(27), O + 22, "attempts opened, processes laid end to end", { anchor: "middle" });
  f.text(px(N), O + 22, "$Q_a$", { anchor: "middle" }); f.text(px(N) - 6, qy(N / D) - 17, "$Q = Q_a/D$", { anchor: "end" });
});
