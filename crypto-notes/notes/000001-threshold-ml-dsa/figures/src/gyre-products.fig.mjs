import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "The 137,077 products of one attempt by purpose. Bits of the nonce take 29,440, bits of the comparison mask 35,328, range tests 8,490, the two short masks 20,480, the digits u 6,144, the carry 36,864 and spares 331. All but the carry only make randomness." }, (f) => {
  const parts = [[T`bits of $\xi$`, 29440], [T`bits of $\mathbf{R}$`, 35328], ["range tests", 8490], [T`masks $\mathbf{m}, \mathbf{m}'$`, 20480], [T`digits $\mathbf{u}$`, 6144], ["spares", 331], ["the carry", 36864]];
  const x0 = 150, w = 380, max = 36864;
  parts.forEach(([s, v], i) => { const y = 30 + i * 34 + (i === 6 ? 14 : 0), tone = i === 6 ? "stock" : "shared";
    f.text(x0 - 12, y, s, { anchor: "end", size: 15 });
    const b = f.rect(x0, y - 11, Math.max(2, w * v / max * 0.86), 22, { fill: f.tone(tone).fill, stroke: tone, sw: 1.3, r: 2 });
    f.text(b.r + 8, y, v.toLocaleString("en-US"), { size: 15, color: "ink2" }); });
  f.brace([540, 18], [540, 212], "73%\nrandom\nvalues", { tone: "shared" });
  f.note(564, 248, "27%", { weight: 600 });
});
