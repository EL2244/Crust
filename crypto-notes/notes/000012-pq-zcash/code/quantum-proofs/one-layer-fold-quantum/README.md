# Quantum bounds for one hash-based proof and its fold

These scripts compute the bounds, sizes and attack costs of [the page](../../../notes/quantum-proofs/one-layer-fold-quantum.md). Run each Python script with `python3 NAME.py`; `NAME.out` is its output.

- `shapes.py` lists the proof shapes of Section 8, and counts for each the verifier's hash calls, the mean bytes, the positions and classes, and the prover's calls. It reads the shapes at [profile P1](../../../conventions.md#profiles-p1-and-p2) from [the source of the registry design's prototype](../../shared/blake3-proof/stamp/src/lib.rs). It compares its counts with [runs of that prototype](../../systems/registry-specification/leaf_bench.out), of [the BLAKE3 prover](../../short-proofs/blake3-leaf-proof/counts.out) and of the BLAKE2b-384 prover.
- `wide_runs.sh` makes the runs of [the BLAKE2b-384 prover](../../short-proofs/blake3-leaf-proof/hashes) for that comparison. It needs Rust and AVX-512.
- `rounds.py` evaluates the round errors of Theorem 4 for each shape, with and without slack. It derives the shapes of wide PD and of the variants in Sections 6 and 9 from those of PD, prints the sizes, and estimates which children each merge circuit has room for.
- `bits.py` finds the number of queries at which the bounds of Theorems 1, 3, 5 and 6 reach 1 or 1/2, also with the terms that the ideal-cipher conjecture adds, and evaluates Theorems 1 to 3 on honest queries alone. It also works out the costs of the attacks sketched in Section 7. Round errors and numbers of positions are its inputs.
