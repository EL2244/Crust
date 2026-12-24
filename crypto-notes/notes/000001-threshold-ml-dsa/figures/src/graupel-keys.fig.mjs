import { figure } from "./kit.mjs";
const T = String.raw;

// Megabytes of the table by what its rows encrypt.
const MB = { seed: 18.2, key: 9.9, cycle: 220.0, sk: 10.5, s1: 0.3, lock: 8.8, zero: 1.0, share: 0.32 };
const mb = (v) => (v >= 5 ? Math.round(v) : v) + " MB";

export default figure({ alt: "The public table of Graupel holds ciphertexts under two keys. Any T shares give the opening key, which opens an encryption of the FHE secret key sk, which opens the seed and the key-dependent values. The key-switching keys encrypt functions of sk under sk, which is the one key cycle." }, (f) => {
  const keyTab = (x, y, s, role) => f.value(x, y, s, role, { weight: 600, sw: 2, sign: role !== "plain", stack: false });
  const cell = (x, y, w, s, size) => { const b = f.value(x, y, s, "encrypted", { w, h: 44 }); f.note(x, b.b + 14, mb(size), { anchor: "middle" }); return b; };

  // Rows under the evaluation key.
  const A = f.panel(20, 20, 600, 136);
  f.text(36, 42, T`under $\mathsf{sk}$`, { weight: 600 }); f.note(604, 42, "degree 61,440", { anchor: "end" });
  cell(122, 90, 172, "seed", MB.seed);
  cell(290, 90, 124, T`$\mathbf{s}^\ast,\ \Gamma$`, MB.key);
  const cyc = cell(486, 90, 228, T`$\mathsf{sk}^2$, six images of $\mathsf{sk}$`, MB.cycle);

  const sk = keyTab(122, 214, T`$\mathsf{sk}$, held by nobody`, "plain");
  f.arrow(sk.top, [sk.cx, A.b], { sw: 2, label: "decrypts", side: "right" });
  f.arrow([560, cyc.b], sk.right, { via: [[560, sk.cy]], sw: 2.6, color: "ink" });
  f.text(390, sk.cy - 13, T`the one cycle: functions of $\mathsf{sk}$ under $\mathsf{sk}$`, { size: 15, weight: 600, anchor: "middle" });

  // Rows under the opening key.
  const B = f.panel(20, 266, 600, 136);
  f.text(36, 288, T`under $\mathsf{ok}$`, { weight: 600 }); f.note(604, 288, "degree 15,360", { anchor: "end" });
  const sk2 = cell(122, 336, 172, T`$\mathsf{sk}$`, MB.sk);
  cell(270, 336, 84, T`$\mathbf{s}_1$`, MB.s1);
  cell(416, 336, 168, T`$\mathbf{g}_0, \dots, \mathbf{g}_4$`, MB.lock);
  cell(560, 336, 80, T`$0$`, MB.zero);
  f.arrow([166, sk2.t], [166, sk.b], { sw: 2, tone: "encrypted" });

  const ok = keyTab(122, 460, T`$\mathsf{ok}$`, "shared");
  f.arrow(ok.top, [ok.cx, B.b], { sw: 2, label: "decrypts", side: "right" });
  const xs = [300, 372, 444, 516, 588];
  xs.forEach((x, i) => f.party(x, 460, String(i + 1), { tone: "shared", idle: i > 2 }));
  f.arrow([xs[0] - 22, 460], ok.right, { tone: "shared", sw: 2, label: T`any $T$`, side: "above" });
  f.note(444, 498, T`Shamir shares, ${MB.share} MB each`, { anchor: "middle" });

  // The same rows to scale.
  const parts = [[MB.seed, 1], [MB.key, 0.55], [MB.cycle, 1], [MB.sk + MB.s1 + MB.lock + MB.zero, 0.55]], all = parts.reduce((a, p) => a + p[0], 0);
  let x = 20; const y = 556, seg = [];
  for (const [v, o] of parts) { const w = 600 * v / all; seg.push(f.rect(x + 0.75, y, w - 1.5, 18, { fill: "encrypted", r: 2, opacity: o })); x += w; }
  f.text(20, y - 14, "the table to scale, " + Math.round(all) + " MB", { size: 15, weight: 600 });
  f.note(seg[0].cx, y + 34, "seed", { anchor: "middle" }); f.note(seg[2].cx, y + 34, "key switching", { anchor: "middle" });
  f.note(620, y + 34, T`under $\mathsf{ok}$`, { anchor: "end" });
});
