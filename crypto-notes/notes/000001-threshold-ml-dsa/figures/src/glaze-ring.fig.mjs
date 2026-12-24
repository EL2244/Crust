import { figure } from "./kit.mjs";
export default figure({ alt: "Seven signers on a ring, three of them corrupt and in a row. With three verifiers the proof of the first cheater reaches an honest party, and with two it does not." }, (f) => {
  const panel = (cx, head, d, foot) => {
    const cy = 178, r = 104, at = (i) => { const a = -Math.PI / 2 + (i - 2) * 2 * Math.PI / 7; return [cx + r * Math.cos(a), cy + r * Math.sin(a)]; };
    f.head(cx, 22, head, { anchor: "middle" });
    f.circle(cx, cy, r, { stroke: "ink3", sw: 1.2, dash: "4 4" });
    const toward = (p, q, k) => { const L = Math.hypot(q[0] - p[0], q[1] - p[1]); return [p[0] + (q[0] - p[0]) * k / L, p[1] + (q[1] - p[1]) * k / L]; };
    for (let j = 2; j <= 1 + d; j++) { const a = at(j), b = at(1), good = j > 3, bend = j === 2 ? -0.28 : j === 3 ? -0.12 : -0.2;
      f.arrow(toward(a, [cx, cy], 20), toward(b, [cx, cy + (j - 3) * 60], 21), { color: good ? "ink" : "ink3", sw: good ? 3 : 1.6, bend, dash: good ? undefined : true }); }
    for (let i = 1; i <= 7; i++) { const p = at(i); f.party(p[0], p[1], String(i), { corrupt: i <= 3, r: 18, size: 15 }); }
    f.note(cx, 322, foot, { anchor: "middle", width: 280 });
  };
  panel(160, "three verifiers", 3, "party 4 is honest, and its refusal stops the release");
  panel(480, "two verifiers", 2, "no honest party checks party 1, which claims any score");
});
