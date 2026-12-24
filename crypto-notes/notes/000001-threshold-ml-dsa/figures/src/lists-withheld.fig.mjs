import { figure, SIZE } from "./kit.mjs";
// One voting phase at N = 10, f = 3. The corrupt votes reach one honest holder, who must pass them on.
export default figure({ alt: "Three corrupt validators vote to one honest holder. With BLS the holder sends one short certificate to each starved peer, and with lists it sends three whole signatures to each." }, (f) => {
  const panel = (x0, title, lists) => {
    const w = 296, cx = x0 + w / 2, top = 16;
    f.panel(x0, top, w, 372);
    f.head(cx, top + 22, title, { anchor: "middle" });
    const cs = [-50, 0, 50].map((d) => f.party(cx + d, top + 74, "", { corrupt: true, r: 15 }));
    const h = f.party(cx, top + 156, "", { r: 19 });
    f.text(cx + 28, top + 156, "holder", { size: SIZE.small, weight: 600 });
    cs.forEach((c) => f.arrow(c.bottom, [cx + (c.cx - cx) * 0.2, h.t + (c.cx === cx ? 0 : 4)], { color: "ink2", gap: 4 }));
    const py = top + 326, ps = [-92, 0, 92].map((d) => f.party(cx + d, py, "", { r: 15 }));
    ps.forEach((p) => {
      const a = [cx + (p.cx - cx) * 0.12, h.b], b = [p.cx, p.t];
      f.arrow(a, [p.cx, p.t], { via: [[a[0], h.b + 14], [p.cx, h.b + 14]], color: "ink2", gap: 3, r: 8, layer: "back" });
      const t = f.tone("stock");
      if (lists) for (let k = 0; k < 3; k++) f.rect(p.cx - 26, h.b + 30 + k * 31, 52, 26, { fill: t.line, stroke: "bg", sw: 1.5, r: 3, layer: "top" });
      else f.rect(p.cx - 4, h.b + 70, 8, 8, { fill: t.line, r: 1.5, layer: "top" });
      if (lists) for (let k = 0; k < 3; k++) f.text(p.cx, h.b + 43 + k * 31, "3.3 kB", { size: SIZE.min, anchor: "middle", color: t.on, weight: 500 });
    });
    if (!lists) f.text(cx + 12, h.b + 74, "48 B", { size: SIZE.small, color: "ink2" });
    f.note(cx, py + 30, "starved", { anchor: "middle" });
    f.note(x0 + 18, top + 74, "corrupt", {});
    return cx;
  };
  panel(16, "BLS: $f$ certificates", false);
  panel(328, "lists: $f^2$ signatures", true);
  const y = 424;
  [-34, 0, 34].forEach((d) => f.party(216 + d, y, "", { r: 12, idle: true }));
  f.note(274, y, "$f$ honest validators are far away");
});
