import { figure } from "./kit.mjs";
const T = String.raw;
export default figure({ alt: "One view of Simplex in three columns. Ahead, the high bits of the commitment are public, and the validators hold shares of nonce and key. A quorum of notarize votes opens a salt, which gives the challenge. Each finalize vote holds an encrypted share of the response, and a quorum of them opens the keys, so the shares give one signature." }, (f) => {
  const head = [[92, "ahead"], [290, "notarize votes"], [515, "finalize votes"]];
  for (const [x, s] of head) f.text(x, 22, s, { weight: 600, anchor: "middle" });
  for (const x of [184, 396]) f.line([x, 10], [x, 392], { stroke: "rule", sw: 1.5, dash: "2 5" });
  const rows = (x, y) => { for (let i = 0; i < 5; i++) for (let j = 0; j < 3; j++) f.rect(x - 42 + j * 29, y + i * 15, 25, 11, { fill: "shared", r: 3, opacity: 0.85 }); return y + 71; };
  f.note(92, 84, "two locks are dealt for each view", { anchor: "middle", width: 140 });
  const a = rows(320, 48), b = rows(570, 48);
  f.note(268, 84, T`$T$ rows, bound to the block`, { anchor: "end", width: 72 }); f.note(518, 84, T`$T$ rows`, { anchor: "end" });
  const salt = f.value(320, 160, "salt", "public"), keys = f.value(570, 160, "keys", "public");
  f.arrow([320, a + 4], salt.top, { tone: "public" }); f.arrow([570, b + 4], keys.top, { tone: "public" });
  const w1 = f.value(92, 232, T`$\mathbf{w}_1$`, "public"), h = f.step(300, 232, T`$c$ from $H$`, { hard: true });
  f.arrow(salt.bottom, [320, h.t]); f.arrow(w1.right, h.left);
  const y = f.value(92, 300, T`$[\mathbf{y}],\ [\mathbf{s}_1]$`, "shared"), ct = f.value(474, 300, T`$[\mathbf{y}] + c[\mathbf{s}_1]$`, "encrypted");
  f.arrow(y.right, ct.left); f.arrow(h.right, ct.top, { via: [[474, 232]] });
  const sig = f.value(546, 372, "signature", "public");
  f.arrow(keys.bottom, [570, sig.t], { label: "open" }); f.arrow(ct.bottom, sig.left, { via: [[474, 372]] });
});
