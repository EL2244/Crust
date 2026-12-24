import { figure } from "./kit.mjs";
import { flow } from "./charts.mjs";
const T = String.raw;

export default figure({ alt: "Key generation in four rounds and a certification. Parties commit to coins and piece seeds, open the coins under a signature, deal seeds under ML-KEM while the images travel under a pad, open the images last, check their shares and sign the recovery data." }, (f) => {
  const d = flow(f, { x: 20, y: 14, w: 600, rows: [
    { send: "digests of a coin and of piece seeds", dir: "up", role: "public" },
    { send: "all digests", dir: "down", role: "public" },
    { send: "coin and ML-KEM key,\nsigned with the transcript hash", dir: "up", role: "public" },
    { send: "all coins and keys", dir: "down", role: "public" },
    { party: T`coins give $\mathbf{A}$,
seeds give pieces $\mathbf{s}_U$`, role: "secret" },
    { send: T`seeds under ML-KEM; images $\mathbf{t}_U$ under a pad`, dir: "up", role: "encrypted" },
    { send: "own ciphertexts, all padded images", dir: "down", role: "encrypted" },
    { message: "every image is now fixed" },
    { send: "the pad's seed", dir: "up", role: "public" },
    { send: "all pad seeds", dir: "down", role: "public" },
    { party: T`pieces match $\mathbf{t}_U$?
shares pass the key check?`, role: "secret", gate: true, w: 240 },
    { send: "own secrets under the long-term seed, signed", dir: "up", role: "encrypted", round: "certify" },
    { coord: T`$\mathbf{t} = \sum_U \mathbf{t}_U$, recovery data`, role: "public", w: 250 },
  ] });
  f.rect(18, d.marks.message - 4, 56, 8, { fill: "bg", r: 0 });
  f.legend(20, d.b + 8, 600, [["secret", "a party's secret"], ["encrypted", "encrypted or padded"], ["public", "public"]]);
});
