import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

// Three signers, two of them corrupt. The five attempts are an example. A bar is one polynomial of the key:
// its width, (7.2, 1.475) on 65 and (1.0, 0.663) on 87, over the width of its part of the nonce, both at the row for 7 of 10 (120,000 and 21,250).
// The dots are every fourth coefficient of the row in glaze-centred-row, in hundredths of half a cell, as opened and after the offset.
const BEFORE = [-43,87,-30,-98,-76,85,96,13,-57,-55,88,95,-16,-99,-51,-41,-57,51,20,87,-35,24,73,-1,-91,-74,-87,2,96,80,15,-62,10,-16,-84,-12,-95,73,18,-91,15,-48,-5,-37,-70,4,4,76,-77,-62,-48,-2,-2,-15,43,-76,-74,-45,76,-10,43,-95,70,73];
const AFTER = [46,-44,-86,3,38,-8,14,1,5,-14,10,-9,3,11,26,0,-2,-34,4,25,-20,-8,-13,22,3,0,17,-8,-18,12,-15,28,-5,0,-18,5,4,-20,-21,-6,18,18,6,21,36,-7,-37,11,-19,-7,20,-24,-20,-12,28,-32,-12,2,2,-23,-17,-7,-14,-26];
export default figure({ alt: "Three lanes follow three signers. Ahead, each commits to its draw, key bound and share of a hidden number E, and one joint toss forces each draw. After approval each sends its score plus its share, and the sum v opens. Only an attempt with v in the window gets proofs, checks and masked responses. Three steps cut the attempts: one test on proved scores, a narrower key in ML-DSA-87's format and a centred row." }, (f) => {
  const fill = (t) => f.tone(t).fill, head = (y, s) => f.text(28, y, s, { weight: 600 }), small = (x, y, s, o) => f.text(x, y, s, { size: SIZE.small, ...o });
  const top = { layer: "top" }, mask = { stroke: "ink3", sw: 3 }, bound = { fill: "panel", stroke: "ink2", sw: 1.3, dash: "4 3" };
  const X = (j) => 170 + 92 * j, J = [1, 2, 3], own = (j) => X(j) - 16, part = (j) => X(j) + 20, G = X(1) - 52, R = 560, x0 = X(1) - 44, bw = X(3) - X(1) + 88;
  const lanes = (a, b) => J.forEach((j) => f.rect(X(j) - 41, a, 82, b - a, { fill: "bg", r: 6, layer: "back" }));
  const band = (y, h) => f.rect(x0, y - h / 2, bw, h, { fill: fill("public"), stroke: "public", sw: 1.3, r: 6 });
  const bar = (y, s) => { band(y, 24); const t = small(X(2) + 9, y, s, { anchor: "middle" }); f.sign(t.l - 12, y, "public"); };
  // One third of the cut disc is one signer's share.
  const share = (x, y, j, r = 10) => { f.circle(x, y, r, { fill: "bg", ...top }); J.forEach((k) => { const a = -Math.PI / 2 + (k - 1) * 2 * Math.PI / 3, b = a + 2 * Math.PI / 3;
    f.path("M" + [x, y] + "L" + [x + r * Math.cos(a), y + r * Math.sin(a)] + "A" + r + " " + r + " 0 0 1 " + [x + r * Math.cos(b), y + r * Math.sin(b)] + "Z", k === j ? { fill: "shared", sw: 0, ...top } : { stroke: "shared", sw: 0.9, opacity: 0.6, ...top }); }); };
  const ring = (x, y, sw = 2.2) => f.circle(x, y, 5, { fill: "bg", stroke: "public", sw, ...top });

  // Ahead. The orange thread of a lane is the signer's own, and the blue thread is its share.
  const bus = 53, a1 = 79, a2 = 112, a3 = 158, Y = 174, b1 = Y + 21, b2 = b1 + 37, b3 = b2 + 32;
  f.panel(12, 12, 616, 154); f.panel(12, Y, 616, 216); lanes(18, 162); lanes(Y + 4, b3 + 12); head(33, "Ahead");
  const eng = f.value(R, 38, "the signers'\nengine", "shared", { size: SIZE.min, h: 40, stack: false, sign: false, w: 104 }), E = f.value(R, a1 + 6, "$[E]$", "shared", { size: 16, h: 26, stack: false, w: 62 });
  f.arrow(eng.bottom, E.top, { tone: "shared", gap: 1 }); small(R, a2 + 19, "one hidden\nnumber\nper attempt", { anchor: "middle", tone: "shared" });
  J.forEach((j) => { f.party(own(j), 33, String(j), { r: 11, corrupt: j > 1, size: SIZE.min });
    f.rect(X(j) - 34, a1 - 15, 70, 30, { ...bound, r: 6 });
    f.line([part(j), a1], [part(j), b2], { stroke: "shared", sw: 1.3 }); f.line([own(j), a1], [own(j), a2], { stroke: "secret" });
    f.arrow([own(j), a2], [own(j), a3 - 22], { tone: "secret", gap: 0 }); f.line([own(j), a3], [own(j), b2], { stroke: "secret" });
    const p = Array.from({ length: 31 }, (_, k) => [own(j) + 7.6 * (k / 5 - 3), a3 - 21 * Math.exp(-((k / 5 - 3) ** 2) / 2)]);
    f.poly(p, { fill: fill("secret"), sw: 0 }); f.poly(p, { open: true, stroke: "secret", sw: 1.7 });
    f.sign(own(j), a1, "secret", 6.5); share(part(j), a1, j);
    if (j > 1) f.arrow([part(j), bus], [part(j), a1 - 10], { tone: "shared", gap: 0 }); });
  f.arrow(E.left, [part(1), a1 - 10], { via: [[497, E.cy], [497, bus], [part(1), bus]], tone: "shared", gap: 0, r: 6 });
  small(G, a1, "each commits to its draw,\nkey bound and share of $E$", { anchor: "end" }); bar(a2, "one joint toss forces each draw");
  small(G, a3 - 17, "own nonce pieces,\nwith fresh noise", { anchor: "end", tone: "secret" });

  // The test. A row is one attempt: three scores, then E, and the ring is v.
  head(b1, "After approval"); bar(b1, T`$\mathbf{w}$ opens and gives $c$`);
  const v = f.value(R, b3, T`$v = \theta + E$`, "public", { size: 16, h: 28 });
  J.forEach((j) => { const m = (own(j) + 12 + part(j) - 10) / 2;
    f.rect(own(j) - 12, b2 - 12, 24, 24, { fill: fill("secret"), stroke: "secret", sw: 1.3, r: 6 }); f.sign(own(j), b2, "secret"); share(part(j), b2, j);
    f.line([m - 3.5, b2], [m + 3.5, b2], { stroke: "ink" }); f.line([m, b2 - 3.5], [m, b2 + 3.5], { stroke: "ink" }); f.arrow([m, b2 + 9], [m, b3 - 6], { gap: 0 }); ring(m, b3);
    if (j === 1) f.arrow([m, b3], v.left, { tone: "public", gap: 0, sw: 1.8 }); });
  small(G, b2, "own score plus\nshare of $E$", { anchor: "end" }); small(G, b3 + 3, "sent and added", { anchor: "end", tone: "public" });
  const px = (t) => 276 + 94 * t, lo = 2.4, hi = 3.55, z0 = b3 + 42, dz = 17, ze = z0 + 4 * dz + 10, rows = [[-0.2, 0.95], [0.18, 1.45], [-0.32, 0.3], [0.12, 2.58], [0.02, 0.55]];
  f.rect(px(lo), z0 - 14, px(hi) - px(lo), ze - z0 + 14, { fill: fill("public"), r: 0 }); for (const t of [lo, hi]) f.line([px(t), z0 - 14], [px(t), ze], { stroke: "public" });
  f.arrow(v.bottom, [R, z0 - 8], { tone: "public", gap: 1 }); small(px((lo + hi) / 2), z0 + 10, "window", { tone: "public", weight: 600, anchor: "middle" });
  rows.forEach(([t, e], k) => { const y = z0 + dz * k, x = px(t + e), ok = t + e > lo;
    f.line([px(t), y], [x, y], { stroke: "shared", sw: ok ? 2.6 : 1.8 }); for (const d of [-14, -7, 0]) f.circle(px(t) + d, y, 3.7, { fill: "secret", stroke: "panel", sw: 1, ...top });
    ring(x, y, 2.4); if (!ok) for (const s of [1, -1]) f.line([x + 12, y - 3.5 * s], [x + 19, y + 3.5 * s], { stroke: "ink2", sw: 1.8 }); });
  small(px(-0.2) - 18, z0 - 16, T`scores sum to $\theta$`, { tone: "secret" }); f.text(px(1.3), z0 + 3 * dz - 11, "$E$", { size: 16, tone: "shared", anchor: "middle" });
  f.note(px(0.57) + 30, z0 + 4 * dz, "never answered");
  small(G, z0 + 2 * dz, T`a block of attempts,` + "\none test for each:\n" + T`draws, $\theta$ and $E$ stay shut`, { anchor: "end" });

  // The release.
  const Z = 398, c1 = Z + 23, c2 = c1 + 35, c3 = c2 + 34;
  f.panel(12, Z, 616, 114); lanes(Z + 4, Z + 110); head(c1, "Only after a pass"); band(c1, 30);
  f.arrow([px(2.7), z0 + 3 * dz + 6], [x0 + bw, c1], { via: [[px(2.7), c1]], tone: "public", sw: 2, gap: 1 });
  J.forEach((j) => { f.line([X(j), c1 + 15], [X(j), c3 - 13], { stroke: "ink2" }); f.rect(X(j) - 38, c1 - 11, 76, 22, { fill: fill("stock"), stroke: "stock", sw: 1.3, r: 6 }); small(X(j), c1, "ZK proof", { anchor: "middle" }); });
  f.gate(X(2), c2, "", { h: 24, w: bw }); small(X(2), c2, "checks all proofs and links to $E$", { anchor: "middle" });
  f.rect(X(1) - 30, c3 - 13, X(3) - X(1) + 60, 26, { ...mask, r: 13 }); J.forEach((j) => f.sign(X(j), c3, "secret", 6));
  const z = f.value(R + 24, c3, T`$\mathbf{z}$`, "public", { size: 16, h: 28, w: 52 }); f.arrow([X(3) + 32, c3], z.left, { tone: "public", sw: 2, label: "sum" });
  small(px(2.7) + 11, Z + 8, "each adds\nand tests\n$v$ itself", { tone: "public", v: "top" });
  small(G, c2, "before it answers, each", { anchor: "end" }); small(G, c3, "masked responses", { anchor: "end", tone: "secret" });

  // Three steps, each as before and after.
  const L = 520, C = [114, 320, 526], yf = L + 50, p0 = L + 74, p1 = L + 132, pm = (p0 + p1) / 2;
  const hex = (x, y, w, h, tone) => f.poly([[x - w / 2, y], [x - w / 2 + h / 2.4, y - h / 2], [x + w / 2 - h / 2.4, y - h / 2], [x + w / 2, y], [x + w / 2 - h / 2.4, y + h / 2], [x - w / 2 + h / 2.4, y + h / 2]], { fill: fill(tone), stroke: "ink", sw: 1.6 });
  f.panel(12, L, 616, 186); head(L + 21, "Three steps: attempts grow exponentially in");
  ["$T$", "key width", "nonce width"].forEach((s, i) => { f.rect(C[i] - 90, yf - 13, 180, 26, { fill: "bg", stroke: "ink3", sw: 1.2, r: 13 }); small(C[i], yf, s, { anchor: "middle", weight: 600 }); });
  f.text(217, yf, T`$\times$`, { anchor: "middle" }); f.text(423, yf, T`$\div$`, { anchor: "middle" });
  C.forEach((x) => f.arrow([x - 11, pm], [x + 11, pm], { color: "ink", gap: 0, sw: 1.8 }));
  [0, 1, 2].forEach((k) => { const y = p0 + 8 + 21 * k;
    f.sign(C[0] - 80, y, "secret", 5); f.line([C[0] - 74, y], [C[0] - 56, y], { stroke: "secret" }); hex(C[0] - 42, y, 30, 15, "secret");
    f.sign(C[0] + 26, y, "secret", 5); f.line([C[0] + 26, y], [C[0] + 56, pm + (k - 1) * 4], { stroke: "secret" }); });
  hex(C[0] + 70, pm, 36, 24, "public");
  const bars = (x, ws) => ws.forEach((w, k) => f.rect(x + 5 * k, p1 - 5.4 * w, 3.5, 5.4 * w, { fill: "secret", r: 1 }));
  bars(C[1] - 80, [...Array(5).fill(7.2 / 1.2), ...Array(6).fill(1.475 / 0.2125)]); bars(C[1] + 18, [...Array(7).fill(1 / 1.2), ...Array(8).fill(0.663 / 0.2125)]);
  f.note(C[1] - 53, p0 + 7, "Glaze on 65", { anchor: "middle", size: SIZE.min }); f.note(C[1] + 55, p0 + 7, "on 87", { anchor: "middle", size: SIZE.min });
  const reachBand = { fill: "budget", opacity: 0.35, r: 0 };
  [[C[2] - 90, BEFORE, 23], [C[2] + 18, AFTER, 37]].forEach(([x, d, reach]) => { const w = 72, H = (p1 - p0) / 2, e = H * reach / 100;
    f.rect(x, p0, w, 2 * H, { fill: "bg", r: 0 }); for (const y of [p0, p1 - e]) f.rect(x, y, w, e, reachBand);
    for (const y of [p0, p1]) f.line([x, y], [x + w, y], { stroke: "ink2", sw: 1.3 });
    d.forEach((u, i) => { const near = Math.abs(u) > 100 - reach; f.circle(x + 3 + i * (w - 6) / (d.length - 1), pm - (H - 1) * u / 100, near ? 2.3 : 1.6, { fill: near ? "ink" : "public", ...top }); }); });
  ["one test on proved scores:\n$T^{3/2}$ falls to $T$", "ML-DSA-87's format: more\ncoordinates, each narrower", "a centred row frees hints,\nso the nonce widens"].forEach((s, i) => small(C[i], p1 + 9, s, { anchor: "middle", v: "top" }));

  const lg = f.legend(28, 716, 600, [["secret", "secret"], ["shared", "shared"], ["public", "open"]], { gap: 22 });
  f.rect(298, lg.cy - 6.5, 20, 13, { ...mask, r: 6.5 }); f.note(326, lg.cy, "pairwise masks");
  f.rect(462, lg.cy - 6.5, 20, 13, { ...reachBand, opacity: 0.5 }); f.note(490, lg.cy, "reach of noise");
});
