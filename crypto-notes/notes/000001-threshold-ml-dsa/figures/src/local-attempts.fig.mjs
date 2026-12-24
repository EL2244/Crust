// The lines come from code/calc/rime/stretching.py and the points from code/calc/all-live/sessions.py.
import fs from "node:fs";
import { figure } from "./kit.mjs";
import { plot } from "./charts.mjs";
const printed = (name) => fs.readFileSync(new URL("../../code/calc/" + name, import.meta.url), "utf8");
const table = (head) => printed("rime/stretching.out").split("\n  " + head + ": T |")[1].split(/\n(?!  \d+ \|)/)[0].split("\n").slice(1).map((row) => row.split(" | ").slice(0, 2).map((x) => Number(x.replace(",", ""))));
const local = table("local tests"), coin = table("one joint coin, all");
const all = [...new Map([...printed("all-live/sessions.out").matchAll(/^narrow (\d+) of (\d+), K \d+: ([\d.]+) attempts/gm)].map(([, t, n, a]) => [n, [Number(n), Number(a), t + " of " + n]])).values()];

export default figure({ alt: "Attempts for one signature against the number of signers, on a log scale. Local tests rise fastest. One joint test, or matched tests with spare honest signers, rise more slowly. Only a jointly secret nonce stays flat." }, (f) => {
  const p = plot(f, { x: 20, y: 16, w: 600, h: 420,
    X: { min: 2, max: 34, ticks: [4, 8, 12, 16, 20, 24, 28, 32], label: "signers in a session" },
    Y: { min: 1, max: 40000, log: true, label: "attempts for one signature", format: (t) => t.toLocaleString("en-US") },
    lines: [
      { points: local, family: "rime", sw: 2.5, label: "local tests, exactly $T$ sign", at: 4, dx: 12, dy: 2, anchor: "start" },
      { points: coin, color: "ink2", sw: 2.5, label: "one joint test", at: 4, dx: -8, dy: -14 },
    ],
    points: all.map(([x, y, label]) => ({ x, y, family: "rime", hollow: true, label, side: "right", dy: 7 })) });
  f.rect(p.px(4), p.py(2.0), p.px(32) - p.px(4), p.py(1.7) - p.py(2.0), { fill: "shared", r: 2 });
  f.text(p.px(32), p.py(2.0) - 13, "jointly secret nonce", { size: 15, weight: 600, tone: "shared", anchor: "end", halo: true });
  f.text(p.px(32), p.py(30), "matched local tests, all $N$ sign", { size: 15, weight: 600, tone: "rime", anchor: "end", halo: true });
});
