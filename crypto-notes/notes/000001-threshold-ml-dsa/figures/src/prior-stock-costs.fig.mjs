import { figure } from "./kit.mjs";
import { plot, bytes } from "./charts.mjs";

// All values are rows of benchmarks/published.md. A line has the hue of the place where the test runs.
// Solid lines count all signing traffic, except TALUS's (its response alone), Beskar's (its offline part, under 0.2% short of the whole) and Triptych's (without the shared bits that a dealer supplies). The stems of Quorus and Triptych drop to the part that follows the message, and those of Mithril rise from T of T to T of N.
const M = 1e6;
export default figure({ alt: "Bytes that one party sends for one signature, against the number of signers. Mithril, with all parties signing, climbs from 46 kB at 2 of 2 to megabytes at 6 of 6. Quorus and Beskar send 0.2 to 1 GB at 15 to 31 signers and Triptych at 16 to 64, of which a few megabytes follow the message, or 57 in SHIELD. THED stays near 27 kB." }, (f) => {
  const ring = (x, y, label, o = {}) => ({ x, y, family: "published", label, ...o });
  const flat = (y, label, dy) => ({ points: [[2, y], [140, y]], color: "ink3", dash: "2 4", sw: 1.6, label, dy });
  const stem = (x, a, b) => ({ points: [[x, a], [x, b]], family: "shared", dash: "4 4", sw: 1.4 });
  const p = plot(f, { x: 20, y: 18, w: 600, h: 500,
    X: { min: 1.6, max: 150, log: true, ticks: [2, 4, 8, 16, 32, 64, 128], label: "signers $T$" },
    Y: { min: 40, max: 4e9, log: true, format: bytes, label: "bytes sent by a party for one signature" },
    lines: [
      { points: [[2, 3680], [128, 3680]], family: "budget", label: "TALUS, the response alone", at: 0, anchor: "start", dx: 4, dy: -13 },
      flat(96, "FROST", -12), flat(3309, "one plain signature", 15),
      { points: [[2, 27126], [128, 27126]], family: "encrypted", label: "THED (passive, ML-DSA-44)", dy: -12 },
      { points: [[2, 45800], [3, 137000], [4, 396000], [5, 1188200], [6, 3808000]], family: "secret", label: "Mithril, $T$ of $T$", at: 2, anchor: "start", dx: 14, dy: 12 },
      { points: [[3, 55 * M], [15, 352 * M], [31, 1087 * M]], family: "shared", label: "Beskar", at: 1, anchor: "end", dx: -30, dy: -8 },
      { points: [[15, 177.3 * M], [31, 553.9 * M]], family: "shared", label: "Quorus", at: 0, anchor: "start", dx: 12, dy: 20 },
      { points: [[16, 248.6 * M], [32, 502 * M], [64, 1008 * M]], family: "shared", label: "Triptych", anchor: "start", dx: 12, dy: 0 },
      stem(15, 177.3 * M, 2.2 * M), stem(64, 1008 * M, 3.68 * M),
      { points: [[3, 137000], [3, 944400]], family: "secret", dash: "2 3", sw: 1.2 }, { points: [[5, 1188200], [5, 18278400]], family: "secret", dash: "2 3", sw: 1.2 },
    ],
    points: [ring(2, 45800), ring(3, 137000), ring(4, 396000), ring(6, 3808000), ring(5, 18278400, "5 of 6"), ring(3, 944400, "3 of 5", { side: "above", dx: 14, dy: -2 }),
      ring(15, 2.2 * M, "online", { side: "below" }), ring(64, 3.68 * M, "online", { side: "below" }), ring(5, 57.2 * M, "SHIELD, online"), ring(2, 379.6 * M, "Trilithium, helper", { side: "above", dx: 44 }), ring(2, 0.653 * M, "Trilithium", { side: "below", dx: 6, dy: -2 }),
      ring(3, 55 * M),  ring(31, 1087 * M), ring(64, 1008 * M), ring(15, 177.3 * M), ring(15, 352 * M), ring(16, 248.6 * M), ring(5, 1188200), ring(31, 553.9 * M)] });
  f.legend(20, p.b + 12, 600, [["secret", "split"], ["shared", "hide, in MPC"], ["encrypted", "hide, encrypted"], ["budget", "skip"]]);
});
