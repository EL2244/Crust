import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

// Ogive among three parties, on the list of five places of the note. Party 3 cheats, so the pieces of pair 12 are drawn solid. All five places lie in one stage.
export default figure({ alt: "Three parties form three pairs, each with a piece of signing key, nonce, coin and verdict. Cheater 3 lacks pair 12's. Five commitments open ahead. A late coin gives fresh challenges. Hidden verdicts are fail, fail, pass, fail, pass. One sum opens, random behind the first pass. A true call opens the response, spends three attempts and frees two. Parties 1 and 2 compute missing pieces from the call, and their sealing key fits only if both agree." }, (f) => {
  const fill = (t) => f.tone(t).fill, small = (x, y, s, o) => f.text(x, y, s, { size: SIZE.small, ...o }), head = (y, s) => f.text(28, y, s, { weight: 600 });
  // The piece of pair number k, and a stack of all three.
  const piece = (cx, cy, w, h, k, s) => { const b = f.rect(cx - w / 2, cy - h / 2, w, h, { fill: k ? fill("secret") : "secret", stroke: "secret", sw: 1.2, r: h > 10 ? 4 : 2.5 });
    if (s) f.text(cx, cy, s, { size: SIZE.small, anchor: "middle", weight: 600, color: k ? "ink" : f.tone("secret").on }); return b; };
  const stack = (cx, cy) => { [0, 1, 2].forEach((k) => piece(cx, cy + (k - 1) * 10, 20, 8, k)); return { l: cx - 10, r: cx + 10, t: cy - 14, b: cy + 14 }; };
  const lock = (x, y) => { const r = 6.5, tone = "encrypted", o = { layer: "top" };
    f.circle(x, y, 14, { fill: "bg", stroke: tone, sw: 1.3, ...o });
    f.path("M" + (x - 4) + " " + (y - 4.5) + "V" + (y - 7) + "a4 4 0 0 1 8 0V" + y, { stroke: tone, sw: 1.8, ...o });
    f.rect(x - r, y - 1, 2 * r, 9.5, { fill: "bg", stroke: tone, sw: 1.6, r: 1.8, ...o }); };

  // The pairs.
  f.panel(12, 12, 616, 148); head(34, "Each piece belongs to a pair");
  const P = { 1: [46, 72], 2: [266, 72], 3: [156, 134] }, E = [[1, 2], [2, 3], [3, 1]];
  for (const [a, b] of E) f.line(P[a], P[b], { stroke: "ink3", sw: 3 });
  E.forEach(([a, b], k) => piece((P[a][0] + P[b][0]) / 2, (P[a][1] + P[b][1]) / 2 + (k ? 2 : 0), 42, 24, k, "" + a + b));
  for (const i of [1, 2, 3]) f.party(...P[i], String(i), { r: 16, corrupt: i === 3 });
  f.note(P[3][0] + 26, P[3][1] + 8, "cheater");
  stack(330, 66); small(352, 66, "signing key, nonce, coin, verdict:\nthree pieces each");
  piece(330, 108, 20, 14, 0); small(352, 108, "the cheater lacks it");
  piece(330, 136, 20, 14, 1); small(352, 136, "an honest party holds it too");

  // The list.
  const Y = 170, H = 414, X = [200, 288, 376, 464, 552], W = 82, gx = 28, dl = -24, dr = 15;
  f.panel(12, Y, 616, H);
  X.forEach((x, i) => { f.rect(x - W / 2, Y + 10, W, H - 20, { fill: "bg", r: 8, layer: "back" }); f.text(x, Y + 25, "attempt " + (i + 1), { anchor: "middle", weight: 600, size: SIZE.min }); });
  const stop = (y, h, s) => { const t = f.text(gx, y, h, { weight: 600 }); f.note(gx, t.b + 3, s, { v: "top" }); };
  const y0 = Y + 58, ym = Y + 97, y1 = Y + 135, y2 = Y + 179, y3 = y2 + 46, y4 = y3 + 34, y5 = y4 + 34, y6 = y5 + 52, y7 = y6 + 40;
  stop(Y + 26, "Ahead", T`each $\mathbf{w}$ opens,` + "\nnonces stay shut");
  const w = X.map((x) => { const s = stack(x + dl, y0), v = f.value(x + dr + 3, y0, T`$\mathbf{w}$`, "public", { size: 16, w: 34, h: 28, sign: false }); f.arrow([s.r, y0], v.left, { gap: 1 }); return v; });
  f.line([20, ym], [596, ym], { stroke: "ink", sw: 1.6, dash: "6 4" }); const msg = f.value(gx - 4, ym, "approved message", "public", { anchor: "start", size: SIZE.min, h: 24, w: 168 });

  f.text(gx, y1, "1  List", { weight: 600 });
  const c = X.map((x, i) => { const v = f.value(w[i].cx, y2, "$c$", "public", { size: 16, w: 34, h: 28, sign: false }); f.arrow(w[i].bottom, v.top, { tone: "public", gap: 1.5 }); return v; });
  const parts = stack(X[0] + dl, y1), coin = f.value(w[0].l, y1, T`a late coin shifts each $\mathbf{w}$, so challenge $c$ is fresh`, "public", { size: SIZE.min, w: X[4] + 37 - w[0].l, h: 28, anchor: "start" });
  f.arrow([parts.r, y1], coin.left, { gap: 1 }); f.arrow([X[0] + dl, msg.b], [X[0] + dl, parts.t], { tone: "public", gap: 1 });

  stop(y2 - 14, "2  Test", "pairs test jointly,\nunder masks");
  const word = (x, y, s, role, o) => f.value(x, y, s, role, { size: SIZE.min, w: 74, h: 28, stack: false, ...o });
  const b = X.map((x, i) => { const s = stack(x + dl, y2), v = word(x, y3, ["fail", "fail", "pass", "fail", "pass"][i], "shared");
    f.arrow(c[i].left, [s.r, y2], { gap: 1 }); f.arrow([x + dl, s.b], [x + dl, v.t], { tone: "secret", gap: 1.5 }); return v; });
  small(X[0] - W / 2 - 8, y3 + 5, "hidden verdicts", { anchor: "end", tone: "shared" });
  const cov = f.rect(X[3] - 37, y4 - 11, X[4] - X[3] + 74, 22, { fill: fill("shared"), stroke: "shared", sw: 1.3, r: 5 }); f.text(cov.cx, cov.cy, T`$+$ pass $\times$ random bits`, { anchor: "middle", size: SIZE.min, tone: "shared" });
  f.arrow([X[2] + 22, b[2].b], cov.left, { via: [[X[2] + 22, y4]], tone: "shared", gap: 1.5, r: 6, sw: 2 });
  // What opens is one sum over all places, so it is drawn as one bar.
  const sum = f.rect(X[0] - 37, y5 - 14, X[4] - X[0] + 74, 28, { fill: fill("public"), stroke: "public", sw: 1.3, r: 7 }); f.sign(sum.l + 13, y5, "public");
  const o = X.map((x, i) => { if (i) f.line([x - 44, sum.t], [x - 44, sum.b], { stroke: "public", sw: 1, cap: "butt" });
    f.text(x + (i ? 0 : 6), y5, ["fail", "fail", "pass", "random", "random"][i], { size: SIZE.min, anchor: "middle", weight: i === 2 ? 600 : 400 }); return { t: sum.t, b: sum.b, top: [x, sum.t] }; });
  f.rect(X[2] - 44, sum.t, 88, 28, { stroke: "public", sw: 2.4, r: 2 });
  X.forEach((x, i) => { if (i < 3) f.arrow([x, b[i].b], o[i].top, { tone: "public", gap: 1.5 });
    else { f.line([x, b[i].b + 1.5], [x, cov.t - 1.5], { stroke: "shared" }); f.line([x, cov.b + 1.5], [x, o[i].t - 1.5], { stroke: "public" }); } });
  small(X[0] - W / 2 - 8, y5 - 2, "one sum opens,\nand only the\nfirst pass shows", { anchor: "end", tone: "public" });

  stop(y6 + 2, "3  Release", "the coordinator\ncalls");
  const call = f.value(X[0] - 37, y6, "call: pass at 3", "public", { size: SIZE.min, h: 28, sign: false, anchor: "start" });
  { const y = o[0].b + 3, m = call.cx; f.path("M" + [X[0] - 37, y] + "q0 8 8 8H" + (m - 8) + "q8 0 8 8q0 -8 8 -8H" + (X[2] + 36) + "q8 0 8 -8", { stroke: "public" }); }
  const z = f.rect(X[2] - 41, y6 - 14, 80, 28, { fill: fill("public"), stroke: "public", sw: 2.2, r: 7 }); f.text(z.cx + 3, z.cy, "response", { size: SIZE.min, anchor: "middle" });
  lock(z.l - 11, y6); f.arrow(call.right, [z.l - 25, y6], { tone: "public", gap: 1.5 });
  const sp = f.rect(call.l, y7 - 14, z.r - call.l, 28, { fill: fill("stock"), stroke: "ink3", sw: 1.3, r: 7 }); small(sp.cx, sp.cy, "spent", { anchor: "middle", color: "ink2", weight: 600 });
  const fr = f.rect(cov.l, y7 - 14, cov.w, 28, { fill: "bg", stroke: "ink", sw: 2, r: 7 }); small(fr.cx, fr.cy, "free again", { anchor: "middle", weight: 600 });
  f.arrow(z.right, [X[3] - 16, fr.t], { via: [[X[3] - 16, y6]], tone: "public", sw: 2, gap: 1.5 }); f.text(X[3] - 6, y6 + 6, "sealing keys checked", { size: SIZE.min, tone: "public" });
  const back = f.rect(X[3] - 39, y0 - 19, X[4] - X[3] + 78, 38, { stroke: "ink", sw: 2, r: 8 });
  f.arrow(fr.right, back.right, { via: [[612, y7], [612, y0]], color: "ink", sw: 2, gap: 1.5 });

  // The call.
  const U = Y + H + 10, r1 = U + 55, r2 = U + 98, G = [94, 144, 194]; f.panel(12, U, 616, 146); head(U + 22, "A false call opens nothing");
  const from = (x, y, s) => { f.rect(x - 22, y - 13, 44, 26, { stroke: "secret", fill: "bg", sw: 1.5, r: 4, dash: "4 3" }); small(x, y, s, { anchor: "middle", weight: 600, tone: "secret" }); };
  f.note(612, U + 23, "rows: pieces of all called verdicts, never sent", { anchor: "end", size: SIZE.min });
  for (const k of [1, 2]) for (const d of [-2.5, 2.5]) f.line([G[k] + d, r1 + 17], [G[k] + d, r2 - 17], { stroke: "ink", sw: 1.8 });
  const hash = [r1, r2].map((y, i) => { f.party(46, y, String(i + 1), { r: 15 }); ["12", "23", "31"].forEach((s, k) => (k === i + 1 ? from(G[k], y, s) : piece(G[k], y, 44, 26, k, s)));
    const h = f.value(275, y, "hash", "secret", { size: SIZE.small, w: 72, h: 28 }); f.arrow([G[2] + 22, y], h.left); return h; });
  f.rect(32, U + 122, 20, 14, { stroke: "secret", fill: "bg", sw: 1.5, r: 4, dash: "4 3" }); small(58, U + 129, "computed from the call", { tone: "secret", size: SIZE.min });
  small(hash[1].cx, U + 129, "never sent", { anchor: "middle", tone: "secret", size: SIZE.min });
  const resp = f.value(334, r1, "response of 1", "encrypted", { size: SIZE.small, h: 28, w: 150, anchor: "start" }), key = f.value(334, r2, "sealing key from 2", "encrypted", { size: SIZE.min, h: 28, w: 150, anchor: "start", sign: false });
  f.arrow(hash[0].right, resp.left); f.arrow(hash[1].right, key.left);
  f.arrow(key.top, resp.bottom, { tone: "encrypted", gap: 1, sw: 2 });
  small(resp.r + 12, (r1 + r2) / 2, "rows agree and\nthe key fits only\non a true call", { weight: 600, size: SIZE.min });
  f.text(334, U + 129, "the seal also needs the key from 3", { size: SIZE.min, tone: "encrypted" });
});
