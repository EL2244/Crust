import { figure } from "./kit.mjs";
import { flow } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "Nilas's messages. Signers commit to key shares ahead of time, open them against one list, and certify the summed key. For each message they open a committed nonce, compute the challenge themselves, charge it to the leakage counter and respond in the clear, with the next commitment attached." }, (f) => {
  const d = flow(f, { x: 20, y: 14, w: 600, right: T`each signer $i$`, rows: [
    { phase: "a new key" },
    { party: T`draw $\mathbf{s}^{(i)}$`, role: "secret" },
    { send: T`commitment to $\mathbf{t}^{(i)} = \bar{\mathbf{A}}\mathbf{s}^{(i)}$`, dir: "up", role: "public", round: "ahead", dash: true },
    { send: T`signer set, dates, $T$ digests, one sum`, dir: "down", role: "public" },
    { send: T`opening; commitment to $\mathbf{w}^{(i)}$`, dir: "up", role: "public", round: "open" },
    { send: T`$T$ openings`, dir: "down", role: "public" },
    { party: T`$\mathbf{t} = \sum_j \mathbf{t}^{(j)}$`, role: "public" },
    { send: T`certify: a signature on list, set, $\mathsf{pk}$, dates`, dir: "up", role: "stock", round: "certify" },
    { message: "each message" },
    { send: T`message, $T$ digests, one sum`, dir: "down", role: "public" },
    { send: "opening", dir: "up", role: "public", round: "reveal" },
    { send: T`$T$ openings`, dir: "down", role: "public" },
    { party: T`$c = H(\mu, \mathbf{w}_1)$ fits the counter?`, role: "budget", gate: true },
    { send: T`$\mathbf{z}^{(i)} = \mathbf{y}^{(i)} + c\,\mathbf{s}_1^{(i)}$; next commitment`, dir: "up", role: "public", round: "respond" },
    { coord: T`$\mathbf{z} = \sum_i \mathbf{z}^{(i)}$, hint`, role: "public" },
  ] });
});
