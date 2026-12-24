import { figure } from "./kit.mjs";
import { question } from "./atlas-marks.mjs";
import { row, key, sheet, print } from "./atlas-planes.mjs";
import { RELY, panel } from "./atlas-planes-data.mjs";

const W = 900, L = sheet(W, 2, 14), o = { lines: 2, bare: 90, short: 100, bald: true, arrows: { less: "↑", lasts: "→" } };
export default figure({ w: W, pad: 18, alt: "Six panels of bytes against assumptions for a committee of 25. Rows rely on a majority of the signers, on other key holders or on nobody, and columns hold a long-term or a short-lived key. Under a long-term key and a majority, Frazil and Yedoma reach rung 1 in tens of kilobytes, if all 25 preprocess and for 20 seconds of computation or more on AES streams (about ten times that on KMAC). With other key holders helped Moulin reaches rung 1 at 1.4 megabytes, and Pingo rung 3 at 57 kilobytes. With no helpers, Graupel sends 20 kilobytes on rung 4b and Moulin in blocks 1.9 megabytes on rung 4a, the known kinds of design on rung 1 are excluded for key-independent simulation unless a setup is dealt, and FROST's corner is empty. Under a short-lived key, Nilas reaches rung 2 in kilobytes in every row." }, (f) => {
  f.text(L.l, 32, "A committee of 25", { size: 25, weight: 700 });
  f.text(L.l, 62, "Under a long-term key, assuming less takes more bytes or more trust. A key that ends takes kilobytes.", { size: 16, color: "ink2" });
  let y = key(f, 98, L, o);
  f.line([L.l, y], [L.r, y], { stroke: "ink", sw: 1.4 }); y += 24;
  [["A long-term key", "one standard key, with no count of its signatures"], ["A key that ends", "capped, or renewed by members or under a root key"]].forEach(([s, g], j) => {
    f.text(question(f, L.X[j], y, 2).r + 8, y, s, { size: 19, weight: 700 }); f.text(L.X[j], y + 24, g, { size: 15, color: "ink2" }); });
  y += 40;
  RELY.options.forEach(([r, gloss], i) => {
    const h = f.text(question(f, L.l, y + 16, 3).r + 8, y + 16, r, { size: 18, weight: 700 }), s = f.text(h.r + 10, y + 16.5, panel("lasts." + r + ".25").count, { size: 16 });
    f.text(L.r, y + 16.5, "besides one honest signer, relies on " + gloss, { size: 15, color: "ink2", anchor: "end" });
    y = row(f, y + 34, L, ["lasts." + r + ".25", "ends." + r + ".25"], { ...o, name: i ? -1 : 1, dash: [[, "*unaided*"][+(i < 2)], [, "*long-term key*"][+(i === 2)]] }) + 6; });
  print(f, y + 2, L, false);
});
