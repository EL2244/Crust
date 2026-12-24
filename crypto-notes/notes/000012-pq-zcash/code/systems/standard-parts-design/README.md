# Code for the standard-parts design

Five folders hold the runs of [the prototype](../../shared/sealed-cells/) for [the standard-parts design](../../../notes/systems/standard-parts-design.md): [`authority`](authority/) for the proof A (Appendix E), [`one-layer-seal`](one-layer-seal/) and [`tower`](tower/) for the two seals (Appendix F), [`ledger`](ledger/) for the consensus rules, the wallet and the device model, and [`circuit-checks`](circuit-checks/) for the Lean checkers of B.7.

The scripts below reproduce the page's computed figures, and need Python 3. Run each with `python3 NAME.py`; its output is in `NAME.out`.

- `capacity.py` computes the capacity and storage figures of the main text and Appendix A, and runs the padding code of A.6 on 200 ciphertexts.
- `costs.py` computes the figures of Appendices I and K that follow from sizes and times.
- `device_cycles.py` computes, from [the signer's runs](../../shared/mldsa-signer/), the device's cycles at the 99th percentile and its work after approval (main text, Appendix I).
- `integrity_bits.py` evaluates the bounds on supply integrity and spend authority in B.3, and the terms of Theorem Z of C.2.
- `privacy_bits.py` evaluates the bound of Theorem P at the counts of C.7, and the masses in part (d) of Lemma X of Appendix D.
- `privacy_terms.py` bounds the terms $\mathrm{ab}$, $`P_{\mathrm{sig}}`$ and $`P_{\mathrm{obj}}`$ of Theorem P for ideal hashes. Its comments give the arguments.
- `delivery_terms.py` evaluates the main terms of Theorems A, A′ and F′ of Appendix D, and how often addresses link.
- `signature_check.py` recomputes the hash calls of Appendix E and the probability of the set Out, compares the integer $v$ of E.2 with FIPS 204's `UseHint`, and runs the arithmetic of the adder ring of E.4 on integers, with its bounds and offsets. It builds no constraints.
- `alternatives.py` prices the other ways to bind the key (E.9), removing the uncommitted layer (E.10) and SLH-DSA (E.11), with an estimate for SHA2-256s. The region's size and the product lane's time are inputs.
- `seal.py` computes the extraction bound and the round errors of the one-layer seal's sumchecks in Appendix F, an estimate of the time that four more bits of margin take, and a few smaller figures there.
- `shapes.py` takes the 17 shapes of Appendix G, tests the conditions of G.1 that a shape string and the lane's size determine, and computes each proof's length, every round error of Theorem I and the positions of the pads.
- `lane_errors.py` computes the largest round error that the lanes add to A (E.5), at two values of the list parameter.
- `prover_shapes.sh`, run with `sh`, takes the thirteen shapes without a region through the verifier in [`shared/cell-prototype`](../../shared/cell-prototype/), whose README says what it needs, and prints the lengths that it reads.
- `compilation.py` evaluates the bounds of Theorem C in Appendix H, the extractor's work in G.4, and the cost of recording queries through several layers (H.9).

The scan times of KS are in [`../sealed-cell-design/scan_tables.out`](../sealed-cell-design/scan_tables.out), and the times of the prover's randomness in [`../sealed-cell-design/proof-system/times.out`](../sealed-cell-design/proof-system/times.out).
