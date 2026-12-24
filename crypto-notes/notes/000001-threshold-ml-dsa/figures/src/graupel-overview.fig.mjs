import { figure, OBSTACLE as O } from "./kit.mjs";
const T = String.raw;
// Bytes that one party sends for one attempt at 17 of 25; the coin is paid once for a batch.
const BYTES = { coin: 112, commit: 2752, open: 48 + 32 * 16, scalar: 6, response: 4960, lock: 2011 };
const B = (n) => n.toLocaleString("en-US") + " B";

export default figure({ alt: "The life of one Graupel signature. Each party evaluates the same circuit on a public table and a joint coin, alone, and gets the same ciphertexts, which it turns into its share of the nonce. After the message, three short rounds open w, one masked scalar v, and the response under a lock that opens only if the attempt passed." }, (f) => {
  const X = [180, 320, 460], G = 20, R = 568;
  f.note(G, 46, "once", { weight: 600 });
  const tab = f.value(320, 46, "**public table**: seed, signing key and lock secrets, encrypted; key-switching keys", "encrypted", { w: 420, h: 54, size: 15 });
  f.note(R + 6, 46, "269 MB", { anchor: "middle" });

  f.panel(104, 92, 516, 316);
  f.note(G, 112, "before\nthe\nmessage", { weight: 600, v: "top" });
  const coin = f.value(R, 126, "coin", "public");
  f.note(R, coin.b + 5, B(BYTES.coin), { anchor: "middle", v: "top" });
  f.line([coin.l - 2, 126], [X[0] + 26, 126], { stroke: "public" });
  const who = ["1", "2", "T"];
  const outs = X.map((x, i) => {
    const ev = f.step(x, 190, "evaluate", { hard: true, w: 112, h: 44 });
    f.arrow([x - 26, tab.b], [x - 26, ev.t], { tone: "encrypted", sw: 1.8 });
    f.arrow([x + 26, 126], [x + 26, ev.t], { tone: "public", gap: 0 });
    f.party(ev.l, ev.t + 2, "$" + who[i] + "$", { r: 13, size: 14 });
    const o = f.value(x, 254, T`$\mathsf{Enc}(\mathbf{x}), \dots$`, "encrypted", { w: 116 });
    f.arrow(ev.bottom, o.top, { tone: "encrypted" });
    const s = f.value(x, 318, T`$\bar{\mathbf{y}}^{(${who[i]})}$`, "secret", { w: 84 });
    f.arrow(o.bottom, s.top, { tone: "secret" });
    return o;
  });
  for (const i of [0, 1]) f.text((outs[i].r + outs[i + 1].l) / 2, 254, "$=$", { anchor: "middle" });
  f.note(R, 200, "alone,\nseconds", { anchor: "middle" });
  f.note(R, 254, "7 nonces", { anchor: "middle" });
  f.note(R, 318, "shares,\nno round", { anchor: "middle" });

  const x0 = 226, k = 240 / (BYTES.response + BYTES.lock), V = 536;
  const bar = (y, from, n, tone) => f.rect(x0 + from * k, y - 12, Math.max(n * k, 1.4), 24, { fill: f.tone(tone).fill, stroke: tone, sw: 1.3, r: 2 });
  const row = (y, name, what) => { if (name) f.note(G, y, name, { weight: 600 }); f.text(x0 - 12, y, what, { anchor: "end", size: 15 }); };
  row(378, "", T`commit to
masked $\mathbf{w}$`); f.note(bar(378, 0, BYTES.commit, "secret").r + 8, 378, B(BYTES.commit));
  f.line([G, 434], [620, 434], { stroke: "ink", sw: 2, dash: "1 6" }); f.text(320, 434, "message arrives", { weight: 600, size: 15, anchor: "middle", halo: true });
  const Y = [478, 532, 594];
  row(Y[0], "round 1", T`unmask $\mathbf{w}$`); const n1 = f.note(bar(Y[0], 0, BYTES.open, "public").r + 8, Y[0], B(BYTES.open));
  row(Y[1], "round 2", T`open $v$`); const n2 = f.note(bar(Y[1], 0, BYTES.scalar, "public").r + 8, Y[1], B(BYTES.scalar));
  row(Y[2], "round 3", T`locked $\mathbf{z}$`);
  const z = bar(Y[2], 0, BYTES.response, "secret"), l = bar(Y[2], BYTES.response, BYTES.lock, "encrypted");
  f.text(z.cx, z.cy, B(BYTES.response), { anchor: "middle", size: 14 }); f.text(l.cx, l.cy, B(BYTES.lock), { anchor: "middle", size: 14 });
  f.note(z.cx, z.b + 5, "masked share", { anchor: "middle", v: "top" }); f.note(l.cx, l.b + 5, "lock", { anchor: "middle", v: "top" });
  const c = f.value(V, Y[0], T`$\mathbf{w}, c$`, "public", { w: 92 }), v = f.value(V, Y[1], T`$v'$`, "public", { w: 92 }), g = f.gate(V, Y[2], "opens?", { w: 100, size: 15, hard: true });
  f.arrow([n1.r + 6, Y[0]], c.left, { tone: "public" }); f.arrow([n2.r + 6, Y[1]], v.left, { tone: "public" }); f.arrow(l.right, g.left);
  f.arrow(g.right, c.right, { via: [[612, g.cy], [612, c.cy]], dash: true });
  f.note(606, Y[1] + 30, "no", { anchor: "end" });
  const out = f.value(V, 668, T`$(\tilde{c}, \mathbf{z}, \mathbf{h})$`, "public");
  f.arrow(g.bottom, out.top, { label: "yes", side: "right" });
  f.note(out.l - 12, 668, "a standard ML-DSA-65 signature", { anchor: "end" });
});
