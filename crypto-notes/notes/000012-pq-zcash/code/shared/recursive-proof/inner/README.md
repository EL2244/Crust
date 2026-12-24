# The history proof and the service proof

This crate implements H and Sv of [the page on inner proofs](../../../../notes/short-proofs/recursive-inner-proofs.md), at the sizes of every variant of the recursive design, and the list proof that replaces Sv in [the service that merges](../../../../notes/sets/absence-proof-merging.md).

- `tree.rs` builds epoch trees and records, and reads the gap around a value. `table.rs` turns runs of reads into lines.
- `format.rs` lists the constraints of Appendix A and computes the start string. `relation.rs` evaluates them directly.
- `prove.rs` calls [the C++ prover](../../../sets/pruned-epoch-nonspend/), which `build.rs` compiles with g++ for AVX-512 with GFNI, for AVX2 or [for NEON](../../neon/), following the Rust target's features. Proofs are made one at a time. `prove_salted` fills the statement's free words from fresh randomness and makes three tries.
- `toy.rs` makes test chains from fixed seeds, and one forged proof against each check of the verifier. The tests put these to `verify.rs` and, in `circuits/tests/inner.rs`, to the text that the circuits are compiled from.
- `verify.rs` is the verifier. It makes its calls in the order of Lean's text, and `columns` returns the words from which the circuits `pay`, `hs` and `hv` are filled.

[`prover.sh`](../../../short-proofs/recursive-inner-proofs/prover.sh) runs the three programs in `src/bin`.
