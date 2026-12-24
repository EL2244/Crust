# Kernels for binary tower fields

These headers do the arithmetic for our hash-based provers in C++. They serve the prototype of [the flat design](../../systems/flat-ledger-theorems), with its variants for [set W](../../quantum-proofs/quantum-ledger-reductions-set) and for [sets A, U and C](../../short-proofs/shorter-proofs-priced), and the prototype of [the logged design](../../systems/logged-design), with [its wallet prover](../group-proof) and [the blind log](../../recursion/blind-log-rewinding). Their build scripts add the include paths. Outside `portable/` the headers need AVX-512 with GFNI and VBMI. They are not constant-time.

- `field.h`, `products.h` and `transforms.h` have extensions of $\mathrm{GF}(256)$ as byte-sliced vectors, their products and additive transforms, and Keccak-p. By default that has 12 rounds, which makes it TurboSHAKE's permutation ([Bertoni et al.](https://eprint.iacr.org/2023/342)).
- `kernels.h` adds the kernels for wallet proofs.
- `blake3.h` has BLAKE3's compression, scalar and 16 at once. Include it after a `field.h`.
- `node/` has the field, products and transforms that merge proofs use.

## Processors without GFNI

`portable/port.py` rewrites a wallet prover for AVX-512BW or AVX2. It covers the circuit that checks SLH-DSA-SHAKE-128f signatures, and not the one for SHA-2. Each prover supplies `clmul_words.h` and `edits.py`, as [the flat design's](../../systems/flat-ledger-theorems/payment-proof/portable) and [set W's](../../quantum-proofs/quantum-ledger-reductions-set/toy-build/portable) do.

From the same randomness, the three forms of a prover write the same bytes. `python3 same_bytes.py`, in `portable/`, builds the flat design's prover in all three forms and compares 18 triples of whole proofs, for several numbers of epochs and inputs (`same_bytes.out`). Each form also checks the proofs of the others. The test builds with `-DTEST`, because other builds hash a digest of their sources and flags into the prover's random tape, so that two builds never share masks. It needs what that prover needs, and takes a few minutes.
