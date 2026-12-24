# Parameters of the product lane and the stand-alone proof

These programs compute the figures of [the page on the product lane](../../../notes/signing/product-lane-signature-proof.md), for ML-DSA's modulus $q=8380417$.

    python3 parameters.py
    python3 privacy.py
    sh ring.sh

`parameters.py` needs only the standard library. In order, it prints:

- checks of the constants: the prime factors of the three group orders, a primitive root modulo $q$, the root of unity 1753 and the polynomial that defines $\mathrm{GF}(2^{128})$;
- the ring check's constraints, duplicate key encodings, calls to hash the key and bound on the exponent (Section D of the page);
- the lane's hash calls, bytes and pads at each shape (Sections B and H);
- the stand-alone proof's pads, messages, shapes, round errors and bytes, with the digest $\mu$ and the mean length of the nonces (Sections E and H);
- the numbers of queries at which the classical and quantum bounds of Lemma 7 reach 1;
- a test of the hint lemma, Lemma 11, on every pair of a residue and a hint bit, with the lemma's three exceptions.

`privacy.py` prints the two figures that follow Corollary 3 (`privacy.out`).

`ring.sh` builds [signature-rows](../../shared/signature-rows), which has the ML-DSA circuits, and needs what that folder needs. It prints the blocks that the ring check takes in each circuit, and the times that the lane's deferred claim adds to merging (Section H). The saved times are from one core of a Xeon 8488C. [`standalone`](standalone) is the prover and verifier of the stand-alone proof, with its own README. The lane itself is in the modules `product` and `product_rows` of [the shared prover](../../shared/blake3-proof/prover).
