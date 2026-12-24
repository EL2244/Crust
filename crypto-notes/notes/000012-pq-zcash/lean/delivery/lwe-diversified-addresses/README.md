# The Reed–Muller decoder

[The diversified KEM with shorter ciphertexts](../../../notes/delivery/lwe-diversified-addresses.md) protects its 247-bit seed with a Reed–Muller code of length 256. `DiversifiedAddresses/PlotkinDecoder.lean` proves Lemma 1 of that page, in the namespace `PlotkinDecoder`: decoding succeeds whenever every four errors sum, in absolute value, to less than the modulus.

- **Definitions.** `encode` is the encoder $\mathcal{C}$, and `decode` is the decoder, on real inputs and with the page's rules for zeros and ties. Both recur on the level, from length 4 to length 256. `phi` is the page's $\phi$.
- **The lemma** is `decoder_correct`. It follows from `input_lower`, the bound on the signed inputs, and from `decode_right`, the induction over the levels.
- **Evidence that the statement has content.** `hypotheses_hold` meets the hypotheses with one error of $0.4q$ and all the others at $0.19q$. `threshold_tight` shows a wrong bit at length 4 for the zero message when all four errors equal $q/4+e$ with $e>0$, so their sum just exceeds $q$ and at that length the bound cannot be relaxed. `encode_vector` checks the encoder on a seed from the test vectors.

The page itself proves the noise bounds that determine how often the hypothesis holds.
