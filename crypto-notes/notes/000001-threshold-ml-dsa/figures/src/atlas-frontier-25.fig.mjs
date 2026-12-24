// The first row of atlas-frontiers alone: one lasting key and a committee of 25.
import { figure } from "./kit.mjs";
import { row, key, columns, sheet, print } from "./atlas-planes.mjs";
import { RELY } from "./atlas-planes-data.mjs";

const W = 960, L = sheet(W, 3), o = { lines: 3, cross: 900, plain: true, bare: 25, short: 30, arrows: { less: "←", lasts: "" } };
export default figure({ w: W, pad: 18, alt: "Three plots of bytes against assumptions for one long-term key and a committee of 25. Left is fewer bytes, up is nearer to ML-DSA, and a staircase joins the best designs. With a majority the staircase has Frazil at 22 kilobytes on rung 1 and Yedoma at 46 kilobytes by count, whose proof does not program the hash; they take 22 and 88 seconds of computation. With other key holders it runs from Graupel, 20.5 kilobytes on rung 4b, through Pingo, 57 kilobytes on rung 3, to Moulin, 1.4 megabytes on rung 1. Unaided, it has Graupel and Moulin in blocks, 1.9 megabytes on rung 4a. In that plot the known kinds of design on rung 1 are barred for key-free proofs unless a setup is dealt, which failed checks can use up, and the region of kilobytes and milliseconds is blank." }, (f) => {
  f.text(L.l, 30, "One lasting key and a committee of 25: bytes against assumptions", { size: 22, weight: 700 });
  let y = columns(f, 54, L, RELY);
  y = row(f, y - 6, L, ["majority", "helped", "unaided"].map((r) => "lasts." + r + ".25"), { ...o, dash: ["*unaided*", "*unaided*"] });
  f.line([L.l, y + 6], [L.r, y + 6], { stroke: "ink", sw: 1.4 });
  print(f, key(f, y + 28, L, o), L, "short");
});
