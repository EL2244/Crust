import fs from "node:fs";
import { figure, OBSTACLE as O } from "./kit.mjs";
import { flow } from "./charts.mjs";
const T = String.raw, B = JSON.parse(fs.readFileSync(new URL("./data/rime-frontier.json", import.meta.url))).session;

export default figure({ alt: "A session of Rime. Before the message each signer sends its rounded commitments under a pad. After it the coordinator sends one padded sum, signers open their pads, derive the challenges, test each attempt on their own share and send masked responses." }, (f) => {
  const d = flow(f, { x: 20, y: 14, w: 600, right: "each signer $i$", rows: [
    { party: T`$K$ nonces $\bar{\mathbf{y}}^{(i)}$,
kept in memory`, role: "secret", hard: O.short },
    { send: T`top bits of each $\mathbf{w}^{(i)}$ under a pad: **` + B.commit + "**", dir: "up", role: "encrypted", round: "ahead" },
    { coord: "add the padded vectors", role: "encrypted", w: 250 },
    { message: "the message arrives" },
    { send: "message, signers, one padded sum: " + B.sum, dir: "down", role: "encrypted" },
    { send: "the pad's seed: **48 B**", dir: "up", role: "public", round: "round 1" },
    { send: "all seeds", dir: "down", role: "public" },
    { party: T`unpad $\mathbf{w}$, steer, hash to $c$`, role: "public", hard: O.rounding },
    { party: T`test $\bar{\mathbf{y}}^{(i)} + c\mathbf{s}^{(i)}$`, role: "secret", gate: true, hard: O.reject },
    { send: T`accept bits, masked $\mathbf{z}^{(i)}$: **` + B.respond + "**", dir: "up", role: "encrypted", round: "round 2" },
    { coord: T`masks cancel: $(\tilde{c}, \mathbf{z}, \mathbf{h})$`, role: "public", w: 250 },
  ] });
  f.legend(20, d.b + 8, 600, [["secret", "a signer's secret"], ["encrypted", "padded or masked"], ["public", "public"], [O.short, "short values"], [O.reject, "rejection"], [O.rounding, "rounding"]], { gap: 16 });
});
