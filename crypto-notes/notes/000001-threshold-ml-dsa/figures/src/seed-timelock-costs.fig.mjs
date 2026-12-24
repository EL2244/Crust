import { figure } from "./kit.mjs";
import { plot, bytes } from "./charts.mjs";

// Sizes: benchmarks/designs/lock-own-keys.md and lock-late-release.md for the filled points, code/calc/seeds/numbers.py for the others.
const PREPARE = ["nothing", "one key,\n1.7 kB", "a dealing\nor a proof", "its part\nof an MPC", "its part of\nan extraction"];

export default figure({ alt: "Timelocks by ciphertext size and by what a party sends to prepare one view." }, (f) => {
  const p = plot(f, { x: 20, y: 18, w: 600, h: 396, bottom: 68, X: { min: 0.55, max: 5.55, ticks: [1, 2, 3, 4, 5], format: (i) => PREPARE[i - 1], label: "what a party sends to prepare one view" }, Y: { min: 80, max: 1e5, log: true, format: bytes, ticks: [1e2, 1e3, 1e4, 1e5], label: "ciphertext for 32 bytes" },
    points: [{ x: 1, y: 160, family: "classical", label: "BLS" },
      { x: 2, y: 40896, family: "seed", label: "own keys", side: "above" }, { x: 2, y: 27840, family: "seed", label: "late release", side: "below" },
      { x: 3, y: 27540, family: "seed", label: "point keys", hollow: true, side: "above" }, { x: 3, y: 3048, family: "seed", label: "summed key", hollow: true, side: "above" },
      { x: 4, y: 1632, family: "seed", label: "Varve keys", hollow: true, side: "above" }, { x: 4, y: 1152, family: "seed", label: "Keccak in MPC", hollow: true, side: "below" },
      { x: 4.9, y: 16576, family: "seed", label: "IBE at degree $f$", hollow: true, side: "below" }, { x: 5.1, y: 18912, family: "seed", label: "IBE under FHE", hollow: true, side: "above", dx: -12 }] });
  f.legend(20, p.b + 12, 600, [["filled", "measured"], ["hollow", "computed"]]);
});
