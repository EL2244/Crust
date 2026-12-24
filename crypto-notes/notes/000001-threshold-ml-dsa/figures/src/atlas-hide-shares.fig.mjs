import { figure } from "./kit.mjs";
import { region } from "./atlas-regions.mjs";
export default figure({ w: 940, pad: 14, alt: "Designs with a hidden single-scalar test on nonces in shares or in ciphertexts, plotted at the bytes that a signer sends. Rows are ordered by how the nonce is held and the trust assumption. Frazil, Moulin and Graupel are the cheapest. The last rows show hidden tests under short-lived keys." }, (f) => region(f, "hide", "shares"));
