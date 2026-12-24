import { figure } from "./kit.mjs";
import { plot } from "./charts.mjs";
const T = String.raw;

// Bytes that one party sends for one attempt (the coin is shared by seven), and attempts for one signature at 17 of 25.
const AHEAD = (112 + 64) / 7 + 2752, OPEN = 48 + 6, RESPONSE = 4960, ATTEMPTS = 1.987, MOULIN = 3440000;
const coords = (t) => (t <= 8 ? 64 : t <= 32 ? 86 : 128), lock = (t) => Math.ceil(t * coords(t) * 11 / 8), check = (t) => 32 * (t - 1);
const attempt = (t) => AHEAD + OPEN + RESPONSE + check(t) + lock(t), CELLS = [3, 17, 67, 128];
const kB = (v) => v / 1000, signature = ATTEMPTS * attempt(17);

export default figure({ alt: "At 17 of 25 a party of Graupel sends about " + kB(signature).toFixed(0) + " kB for a signature and a party of unaided Moulin " + (MOULIN / 1e6).toFixed(1) + " MB, drawn to scale. One attempt of Graupel sends 2.8 kB for w and the test, 5.0 kB for the response, 32 bytes of approval-check values for each other signer, and a lock share that grows with the number of signers, from 0.2 kB at 2 signers to 22.5 kB at 128." }, (f) => {
  f.text(20, 28, "one signature at 17 of 25, to scale", { size: 15, weight: 500 });
  const w = 600, g = Math.max(w * signature / MOULIN, 3);
  f.rect(20, 46, w, 26, { fill: "moulin", r: 3 });
  f.text(32, 59, "Unaided Moulin, " + (MOULIN / 1e6).toFixed(1) + " MB", { size: 15, weight: 600, color: f.tone("moulin").on });
  f.rect(20, 80, g, 26, { fill: "graupel", r: 1 });
  f.text(32, 93, "Graupel, " + kB(signature).toFixed(1) + " kB", { size: 15, weight: 600, tone: "graupel" });

  const p = plot(f, { x: 20, y: 136, w: 600, h: 400, left: 40,
    X: { min: 2, max: 128, ticks: [2, 17, 32, 67, 100, 128], label: T`signers $T$` },
    Y: { min: 0, max: 36, ticks: [0, 6, 12, 18, 24, 30, 36], label: "one attempt, kB" } });
  const a = AHEAD + OPEN, b = a + RESPONSE, ts = [];
  for (let t = 2; t <= 128; t++) { ts.push([t, lock(t)]); if (coords(t + 1) !== coords(t) && t < 128) ts.push([t + 1, (t + 1) * coords(t) * 11 / 8]); }
  const band = (lo, hi, role) => { const up = hi.map(([t, v]) => [p.px(t), p.py(kB(v))]), down = lo.map(([t, v]) => [p.px(t), p.py(kB(v))]).reverse();
    f.poly([...up, ...down], { fill: f.tone(role).fill, sw: 0 }); f.poly(up, { open: true, stroke: role, sw: 2 }); };
  const flat = (v) => [[2, v], [128, v]], checked = [[2, b + check(2)], [128, b + check(128)]];
  band(checked, ts.map(([t, v]) => [t, b + check(t) + v]), "encrypted");
  band(flat(b), checked, "stock");
  band(flat(a), flat(b), "secret");
  band(flat(0), flat(a), "public");
  const mid = p.px(88);
  f.text(mid, p.py(kB(a / 2)), T`coin, masked $\mathbf{w}$ and its opening, $v$`, { size: 15, tone: "public", anchor: "middle" });
  f.text(mid, p.py(kB((a + b) / 2)), T`masked share of $\mathbf{z}$`, { size: 15, tone: "secret", anchor: "middle" });
  f.text(p.px(126), p.py(kB(b + check(128) / 2) - 0.45), "approval check", { size: 14, tone: "stock", anchor: "end" });
  f.text(p.px(98), p.py(17), "share of the lock", { size: 15, weight: 600, tone: "encrypted", anchor: "middle" });
  for (const t of CELLS) { const v = kB(attempt(t)), x = p.px(t), y = p.py(v);
    f.marker(x, y, "graupel", { r: 6, hollow: true });
    f.text(t === 128 ? x - 22 : x + (t === 3 ? 10 : -4), y - (t === 128 ? 6 : 22), v.toFixed(1), { size: 15, weight: 600, tone: "graupel", halo: true, anchor: t === 128 ? "end" : "middle" }); }
});
