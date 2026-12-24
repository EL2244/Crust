# The pinned last level and the layered block

This folder goes with [Shortening a hash-based proof by pinning its last level](../../../notes/recursion/pinned-folding-level.md).

| Path | What it does |
|-|-|
| [`counts.py`](counts.py) | Evaluates the errors of Theorem A, with exact binomials, at that page's example, and compares a pinned query with one at the Johnson bound. It also follows the AND depth of every bit through a BLAKE3 compression, for periods 4 and 8, checking the grading and counting the advice bits and wires of Section 2. |
| [`prover/`](prover) | A prover and verifier for variants F and L, in Rust, on the libraries of [the baseline](../../shared/blake3-proof). Each of D1 to D5 is an option, and with none set the baseline's verifier accepts the proofs. The verifier also runs as a circuit, for the merge and the two final proofs. |
| [`shapes.txt`](shapes.txt) | The shapes that the page measures. Those of the baseline come from [its crate `stamp`](../../shared/blake3-proof/stamp/src/lib.rs), some with 49 rows in place of 50. We found the others with the program `search`. |
| [`certify.py`](certify.py) | Computes the round errors of those shapes, and checks that each is at most $2^{-132}$. It also finds the number of oracle queries at which the bounds of the baseline's Theorem 2 then reach 1. |
| [`run.sh`](run.sh) | Runs the tests, and measures the wallet proofs (`wallet.out`) and the recursive steps (`steps.out`) on one core. It takes about ten minutes. |

The Rust code needs AVX-512, BMI2 and VPCLMULQDQ. With the compiler flags in `run.sh`, only the faster transform uses vector carry-less multiplication, and nothing uses GFNI.

## Reading the outputs

A proof's length depends on its challenges, because a three-child node on a path sometimes has an unused slot. So `wallet.out` gives both the mean over the runs and the expected length. The lengths in `steps.out` include the accumulator. *Verifier's words* are the words that a circuit commits to in order to verify the proof: a block for each call, and the other words that do not fit in unused parts of those blocks. In `steps.out`, the calls of the fast final step are those of a circuit that verifies one merge proof. Proving times include making the witness, grinding and, for wallet proofs, the check before release.

## The tests

`tests/block.rs` compares the full block with the baseline's matrices, and D1 with BLAKE3's extended output. For the layered block it checks the depths and counts of the lemma on the matrices themselves, computes every wire from them, and flips every advice bit and output bit. `tests/proofs.rs` runs 19 small shapes. It flips a bit in every word of a proof, plants false bits in the witness, and sends polynomials $g$ and $g_2$ that are right on as many points as their degrees allow. It sends a false $h$ that meets the claim, and a nonce one grinding bit short. It also merges proofs under each variant, with altered children and accumulators, and with a child proved for another circuit. `tests/circuit.rs` checks that the circuit of a recursive step determines every word from the prover's messages. `tests/hiding.rs` checks Theorem C, and the baseline's Theorem 3 for variant F, constructively. Given a proof and a second witness, it solves for the randomness with which that witness gives the same messages, $f_1$ and opened columns.

## Where it stops

The prover expands a seed and has no mode for true randomness. It indexes tables by bits of the witness, so it is not constant-time. The recursive steps only merge and shrink proofs. They leave out the other steps of the baseline's crate `stamp`, which [drop payments from a merge, charge a fee for it](../../../notes/recursion/subset-closed-stamps.md), or cover several blocks with one proof.
