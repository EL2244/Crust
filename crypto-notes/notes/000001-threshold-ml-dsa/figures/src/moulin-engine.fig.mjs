import { figure, SIZE } from "./kit.mjs";

export default figure({ alt: "One batch of preprocessing. Upload, products and openings run on fresh random values and may leak entirely. One final check closes this part. A session that fails it is thrown away. Only after a pass is the stored key loaded, under masks." }, (f) => {
  const cx = 212, w = 344, o = { w, size: SIZE.small };
  f.panel(20, 20, 600, 262, { tone: "budget" });
  f.text(502, 146, "All of this may leak. It holds no key and no message.", { tone: "budget", weight: 600, size: SIZE.small, anchor: "middle", width: 170 });
  const a = f.step(cx, 62, "**upload** ring-LWE samples; the noise modulo $P$ is the share", { ...o, tone: "encrypted" });
  const b = f.step(cx, 146, "**products** by one masked decryption; squares open and give signs", { ...o, tone: "encrypted", hard: true });
  const c = f.step(cx, 230, "**openings** build $[\\mathbf{x}]$, $[E + r]$, cells and MACs, on random masks in place of the key", { ...o, tone: "shared" });
  const g = f.gate(cx, 326, "**final check**: one proof on sums", { size: SIZE.small, hard: true, w });
  const d = f.step(cx, 420, "**load**: open the key less the masks, test its MAC", { ...o, tone: "shared" });
  const e = f.value(cx, 496, "attempts ready, in memory", "shared", { size: SIZE.small });
  f.arrow(a.bottom, b.top); f.arrow(b.bottom, c.top); f.arrow(c.bottom, g.top); f.arrow(g.bottom, d.top, { label: "pass" }); f.arrow(d.bottom, [e.cx, e.t - 6]);
  const bin = f.step(530, 326, "throw all away", { size: SIZE.small, dash: "4 3" });
  f.arrow(g.right, bin.left, { label: "fail" });
  const key = f.value(527, 420, "stored key", "shared", { size: SIZE.small });
  f.arrow(key.left, d.right, { tone: "shared", sw: 2 });
});
