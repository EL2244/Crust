import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Two orders of delivery for two signers when the coordinator runs on the first signer's machine. In the usual order the remote signer is asked twice. If the local signer opens first, its opening rides on the request, and the remote signer opens and responds in one reply." }, (f) => {
  const lane = (x0, title, rows, foot) => {
    const L = x0 + 62, R = x0 + 236, top = 96;
    f.panel(x0, 14, 292, 372); f.text(x0 + 146, 38, title, { weight: 600, anchor: "middle" });
    f.rect(L - 50, 58, 132, 36, { stroke: "ink2", dash: "4 3", r: 6, fill: "bg" }); f.party(L - 30, 76, "1", { r: 12 }); f.note(L - 12, 76, "coordinator", { size: 14 }); f.party(R, 76, "2", { r: 14 });
    for (const x of [L, R]) f.line([x, top], [x, 336], { stroke: "ink3", sw: 1.5, layer: "back" });
    for (const r of rows) {
      if (r.local) f.step(L, r.y, r.local, { size: 14, tone: r.role, h: 28 });
      else { const [a, b] = r.out ? [L, R] : [R, L]; f.arrow([a, r.y], [b, r.y + 22], { tone: r.role, sw: 1.9 }); f.text((L + R) / 2 + (r.dx ?? 0), r.y + (r.dy ?? -6), r.s, { size: 14, anchor: "middle", v: "bottom", halo: "panel" }); } }
    f.text(x0 + 146, 362, foot, { size: 15, weight: 600, anchor: "middle" });
  };
  lane(20, "Usual order", [
    { out: 1, y: 128, s: "message, sum", role: "public", dx: 16, dy: 2 }, { y: 180, s: "opening 2", role: "public", dx: -14, dy: 2 },
    { out: 1, y: 236, s: "both openings", role: "public", dx: 16, dy: 2 }, { y: 288, s: "response 2", role: "encrypted", dx: -14, dy: 2 }], "two round trips");
  lane(328, "The local signer opens first", [
    { local: "open", y: 122, role: "public" },
    { out: 1, y: 186, s: "message, sum,\n**opening 1**", role: "public", dx: 22, dy: 4 }, { y: 262, s: "opening 2,\n**response 2**", role: "encrypted", dx: -18, dy: 2 },
    { local: "respond", y: 312, role: "secret" }], "one round trip");
});
