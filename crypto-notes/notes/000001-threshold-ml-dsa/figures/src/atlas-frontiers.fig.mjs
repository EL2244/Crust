import { figure } from "./kit.mjs";
import { row, heading, key, columns, sheet, print } from "./atlas-planes.mjs";
import { RELY } from "./atlas-planes-data.mjs";

const W = 960, L = sheet(W, 3), three = (life, n) => ["majority", "helped", "unaided"].map((r) => life + "." + r + "." + n), less = ["*unaided*", "*unaided*"], o = { lines: 2, bare: 25, short: 30, arrows: { less: "←", lasts: "↓" } };
export default figure({ w: W, pad: 18, alt: "Fourteen small plots of bytes against assumptions for threshold ML-DSA. In each, left is fewer bytes, up is nearer to ML-DSA, and a staircase joins the best designs. Rows are a long-term key and a short-lived key for a committee of 25, a long-term key for five and for three holders, and then an honest outsider, separate keys and a verifier of its own. Columns rely on a majority of the signers, on other key holders or on neither. A lower bound of one to three kilobytes, divided among the honest parties, is drawn at the left edge. For 25 holders in the unaided column, the known kinds of design on rung 1 are barred for key-free proofs unless a setup is dealt, which failed checks can use up, and the region of kilobytes and milliseconds is blank." }, (f) => {
  f.text(L.l, 34, "Threshold ML-DSA: the frontiers of bytes and assumptions", { size: 25, weight: 700 });
  let y = columns(f, key(f, 74, L, { ...o, attack: true }), L, RELY);
  y = row(f, heading(f, y, L, [2, 4], "A key that lasts, and a committee of 25"), L, three("lasts", 25), { ...o, dash: less });
  y = row(f, heading(f, y + 8, L, [], "A key that ends, and a committee of 25", "smaller groups send about as much"), L, three("ends", 25), { ...o, name: 0, dash: [, , "*key lasts*"] });
  y = row(f, heading(f, y + 8, L, [], "A key that lasts, and five holders"), L, three("lasts", 5), { ...o, dash: less });
  y = row(f, heading(f, y + 8, L, [], "A key that lasts, and three holders"), L, three("lasts", 3), { ...o, dash: less });
  y = row(f, heading(f, y + 8, L, [1, 3], "Other trust, and other verifiers", "the columns above end here"), L, ["outsider", "separate", "own"], { ...o, two: true });
  print(f, y + 8, L);
});
