import fs from "node:fs";
import { figure } from "./kit.mjs";
const { rows: D } = JSON.parse(fs.readFileSync(new URL("./data/front.json", import.meta.url)));
const kB = (v) => (v < 1e6 ? +(v / 1e3).toPrecision(3) + " kB" : +(v / 1e6).toPrecision(2) + " MB");
// Engine, design, row of the data, and the number of key holders who get the key by pooling what they hold.
const ROWS = [["Shamir products", "Moulin", "moulin-majority", 9], ["shared seeds", "Frazil", "frazil", 9], ["helpers, 13 sign", "helped Moulin", "moulin-helped", 13], ["ring-LWE products", "unaided Moulin", "moulin-unaided", 17], ["an encrypted seed", "Graupel", "graupel", 17]];

export default figure({ w: 700, alt: "The single-scalar test on five preprocessing mechanisms among 25 key holders, with the coalition size that breaks each and the bytes and time for one signature." }, (f) => {
  const x1 = 24, x2 = 196, x3 = 372, W = 232, h = 62, top = 50, max = D["moulin-unaided"].bytes;
  f.text(x1, 26, "engine", { size: 15, weight: 600 }); f.text(x2, 26, "who must not pool", { size: 15, weight: 600 }); f.text(x3, 26, "bytes sent, to scale", { size: 15, weight: 600 }); f.text(680, 26, "work", { size: 15, weight: 600, anchor: "end" });
  ROWS.forEach(([engine, name, id, k], i) => { const y = top + i * (h + 8), d = D[id], cy = y + h / 2; f.panel(12, y, 676, h);
    f.text(x1, cy - 11, engine, { size: 15, weight: 600 }); f.text(x1, cy + 11, name, { size: 14, tone: "shared" });
    for (let n = 0; n < 25; n++) f.circle(x2 + 3 + n * 6.3, cy - 11, 2.5, n < k ? { fill: "secret" } : { stroke: "ink3", sw: 0.9 });
    f.text(x2, cy + 11, "any " + k + " of 25", { size: 14, color: "ink2" });
    const w = Math.max(2.5, W * d.bytes / max), on = d.online ? Math.max(2.5, W * d.online / max) : w;
    if (d.online) f.rect(x3, cy - 20, w, 18, { fill: f.tone("shared").fill, stroke: "shared", sw: 1, r: 1 }); f.rect(x3 + w - on, cy - 20, on, 18, { fill: "shared", r: 0 });
    f.text(x3, cy + 13, kB(d.bytes), { size: 15, weight: 600 });
    f.text(680, cy, d.work + " s", { size: 15, weight: d.work > 5 ? 700 : 400, anchor: "end" });
    if (d.aes) f.text(680, cy + 19, "on AES", { size: 14, color: "ink2", anchor: "end" }); });
  const y = top + 5 * (h + 8) + 12; f.rect(x1, y - 7, 22, 14, { fill: f.tone("shared").fill, stroke: "shared", sw: 1, r: 1 }); const t = f.note(x1 + 30, y, "products sent ahead of the message");
  f.rect(t.r + 24, y - 7, 4, 14, { fill: "shared", r: 0 }); f.note(t.r + 36, y, "about 20 kB");
});
