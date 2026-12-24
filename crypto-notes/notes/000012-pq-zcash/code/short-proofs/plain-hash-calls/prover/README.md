# The prover on plain calls

This crate runs [the recursive prover](../../../shared/recursive-proof) in both of its modes, keyed and plain, on the frames of the recursive design's circuits around a relation of 64 hash calls. `sh run.sh times` writes both files; it needs Rust and a processor with AVX2 or AVX-512.

| File | What it holds |
|-|-|
| `sizes.out` | Bytes of each proof, and the hash calls of each verifier and frame, in both modes |
| `times.out` | Medians of the time to prove a step and to check its output, and of the ratio between the modes, run in turn on one core of a Xeon 8375C |

The tests in `tests/format.rs` read the hash calls off the tables of six circuits, rebuild each whole input, and compare it with standard BLAKE3, the table of classes and rules F1 to F3 of [the page](../../../../notes/short-proofs/plain-hash-calls.md). They cannot see which bits of a digest a round uses. They also try altered proofs, false accumulators, false selectors and a false preimage, on the verifier and on the matrices. The statement and each header end in one zero word. The provers' secret strings are fixed test values.
