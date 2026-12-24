import { figure } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Three signers send shares up to a coordinator, which tests each under its own key and returns sums that each signer tests under its own key. A failed test opens the tester's seed to a judge." }, (f) => {
  const c = f.coordinator(230, 50, "coordinator");
  const k0 = f.value(410, 50, T`key $K_0$`, "secret");
  f.line(c.right, k0.left, { dash: "3 4" });
  const xs = [80, 230, 380], ps = xs.map((x, i) => f.party(x, 235, String(i + 1), i === 2 ? { corrupt: true } : {}));
  xs.forEach((x, i) => f.value(x, 296, "key $K_" + (i + 1) + "$", "secret"));
  f.arrow([70, 205], [185, 78], { tone: "shared" });
  f.arrow([220, 205], [220, 78], { tone: "shared" });
  f.arrow([370, 205], [262, 78], { tone: "shared" });
  f.arrow([200, 82], [95, 205], { tone: "public" });
  f.arrow([240, 78], [240, 205], { tone: "public" });
  f.arrow([280, 74], [395, 205], { tone: "public" });
  f.text(20, 104, T`up: a share, tested under $K_0$`, { tone: "shared", width: 105, size: 14, v: "top" });
  f.text(372, 112, T`down: two sums, tested under $K_i$`, { tone: "public", width: 110, size: 14, v: "top" });
  f.panel(490, 96, 135, 226);
  f.head(557, 118, "judge", { anchor: "middle" });
  f.text(557, 140, "signed message, correction, seed of the key, hash that the sender signed", { anchor: "middle", align: "middle", width: 118, size: 14, v: "top" });
  const g = f.gate(557, 284, "same test", { size: 15 });
  f.arrow(k0.right, [557, 96], { via: [[557, 50]], label: "opens", side: "above" });
});
