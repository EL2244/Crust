# The skew system and its control

This crate implements the proof system of [Skew rounds: from bits to packed words in six field elements](../../../notes/short-proofs/packed-bit-rounds.md), and the control with which Section G compares it. It takes the field, the BLAKE3 block, the circuit builder and the commitment from [the base system's crate](../../shared/blake3-proof), and runs that crate for the base system's figures.

| File | What it holds |
|-|-|
| [`twist.rs`](src/twist.rs) | Powers of the Frobenius map, twisted sums and their folds (Section A) |
| [`conj.rs`](src/conj.rs) | The conjugate transform of Lemma 4, and the tables of the block matrix |
| [`zerocheck.rs`](src/zerocheck.rs) | The prover's side of step 1 |
| [`prove.rs`](src/prove.rs), [`verify.rs`](src/verify.rs) | Steps 0 to 7 of Section C, with a branch for the control. The verifier runs directly or as a circuit |
| [`accumulate.rs`](src/accumulate.rs), [`merge.rs`](src/merge.rs) | The accumulation of Section E, and merge circuits |
| [`demo.rs`](src/demo.rs) | The wallet circuit, the shapes and the formula for a proof's size |

The prover expands its randomness from a seed, into which a hiding proof mixes 32 bytes from the operating system. The programs and tests pass fixed seeds. The prover's table lookups depend on witness bits, so it is not constant-time.

## Programs

`bash run.sh NAME` builds the crate and runs one program, which prints its output; the saved output of each is in `NAME.out`. The Rust programs need AVX-512 and carry-less multiplication, and the Python scripts only the standard library.

| Name | What it does |
|-|-|
| [`fit`](fit.out) | Finds the number of rows and the length of the last row for each merge circuit. The results are the constant `FIT` in `demo.rs` |
| [`counts`](counts.out) | Makes and verifies each proof, compares its length with the formula, and prints mean sizes and the sizes of circuits |
| [`times`](times.out) | Times the three systems in turn on one core, with an allocator that keeps freed memory, and prints the fastest run and the median of each phase through [`times.py`](times.py) |
| [`shapes`](shapes.out) | Evaluates the round errors of Theorem 2 in exact rationals, and sums them over the largest tree. For each level of the commitment, [`shapes.py`](shapes.py) searches for an agreement threshold and a certificate, as [the base system's script](../blake3-leaf-proof/shapes.py) does |
| `test` | Runs the tests |

The tests in [`algebra.rs`](tests/algebra.rs) compare Sections A to C with their definitions and check the first two misuses of Section F. Those in [`wallet.rs`](tests/wallet.rs) change proofs and statements, leave out each proof of work, and plant a fault in a bit constraint, a product, a dot product, a linear constraint and a public word. Those in [`merge.rs`](tests/merge.rs) build trees, grow the registry as in Lemma 5, break the checks of a merge circuit one at a time, try unknown circuits and accumulators of a different length, and carry a false hint through two merges until the accumulator is decided.
