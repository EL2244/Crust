import { figure } from "./kit.mjs";
import { region } from "./atlas-regions.mjs";
export default figure({ w: 940, pad: 14, alt: "Standard signatures under separate keys, plotted at the bytes that the verifier reads. Rows are ordered by what is sent to the verifier and how often proofs are merged. A sum is barred, a lower bound per signer holds while the verifier hashes, and proofs that include the hash fall below it." }, (f) => region(f, "separate"));
