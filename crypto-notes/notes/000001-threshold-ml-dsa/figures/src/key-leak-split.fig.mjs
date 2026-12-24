import { figure } from "./kit.mjs";

export default figure({ alt: "One run of a resharing is opened toward some receivers and left waiting at the dealers. An identity key that is stolen later signs the missing consent, and the two halves give the key." }, (f) => {
  const L = 130, C = 320, R = 510, top = 62, S = { size: 15 };
  f.party(L, 34, "D", { r: 15 }); f.text(L - 22, 34, "dealer", { ...S, anchor: "end", weight: 500 });
  f.party(C, 34, "", { r: 15, corrupt: true }); f.text(C + 24, 34, "coordinator", { ...S, weight: 500 });
  f.party(R, 34, "R", { r: 15 }); f.text(R + 22, 34, "receiver", { ...S, weight: 500 });

  f.arrow([C, 92], [L, 92], { label: "*commit*", sw: 1.8, tone: "ink" }); f.arrow([C, 92], [R, 92], { label: "*open*", sw: 1.8, tone: "ink" });
  const kept = f.value(L, 136, "offset, stored", "secret", S);
  f.step(R, 136, "reveals its seed", S);
  f.arrow([R, 186], [C, 186], { label: "its point", sw: 1.8, tone: "public" });

  f.line([30, 232], [610, 232], { stroke: "ink", sw: 2, dash: "1 6" }); f.text(C, 232, "any time later", { ...S, weight: 600, anchor: "middle", halo: true });

  f.arrow([R, 286], [C, 286], { label: "identity key leaks", sw: 1.8, tone: "secret", dash: true });
  f.arrow([C, 336], [L, 336], { label: "forged consent", sw: 1.8, tone: "ink" });
  f.arrow([L, 386], [C, 386], { label: "offset", sw: 1.8, tone: "public" });
  const key = f.value(C, 434, "with the corrupt parties' points: the key", "public", { ...S, weight: 600 });
  for (const [x, end] of [[L, 140], [C, key.t], [R, 300]]) f.line([x, top - 8], [x, end], { stroke: "rule", sw: 2, layer: "back" });
  f.line([L, kept.b], [L, 386], { stroke: "secret", sw: 3, layer: "back" });
  f.text(L + 12, 186, "waits for all signatures", { ...S, tone: "secret" });
});
