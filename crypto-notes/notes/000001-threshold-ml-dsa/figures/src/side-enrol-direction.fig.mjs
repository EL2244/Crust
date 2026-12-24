import { figure, SIZE } from "./kit.mjs";
const T = String.raw;

export default figure({ alt: "Above, the old party encrypts to the newcomer and leaves, so a false ciphertext harms the newcomer. Below, the newcomer encrypts a pad to the old party ahead of time, so a false ciphertext harms only its sender." }, (f) => {
  const row = (y0, title, up) => {
    f.panel(10, y0, 620, up ? 196 : 150);
    f.head(24, y0 + 22, title);
    const y = y0 + 76, o = f.party(84, y, T`old $j$`, { r: 26 }), k = f.party(556, y, T`new $k$`, { r: 26, idle: true });
    if (!up) {
      const c = f.value(320, y, T`$\mathsf{Enc}_k(h_j(k))$`, "encrypted");
      f.arrow(o.right, c.left); f.arrow(c.right, k.left, { dash: true, label: "read later" });
      f.note(320, y + 46, T`false ciphertext: $k$ loses, and $j$ has left`, { anchor: "middle" });
    } else {
      const c = f.value(320, y - 8, T`$\mathsf{Enc}_j(p)$, commitment to $p$`, "encrypted");
      f.arrow([k.l, y - 8], c.right, { label: "ahead" }); f.arrow(c.left, [o.r, y - 8]);
      const d = f.value(320, y + 46, T`$h_j(k) - p$, proof`, "public");
      f.arrow(o.bottom, d.left, { via: [[84, y + 46]] }); f.arrow(d.right, k.bottom, { via: [[556, y + 46]], dash: true });
      f.note(480, y + 60, "read later", { anchor: "middle" });
      f.note(320, y + 94, T`false ciphertext: $j$ sets $p = 0$, and only $k$ loses`, { anchor: "middle" });
    }
  };
  row(8, "The dealer encrypts", false);
  row(170, "The newcomer encrypts", true);
});
