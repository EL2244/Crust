# The signer and its circuits

This Rust crate goes with Sections 2 and 7 of [the page on the signer](../../../../notes/signing/stateless-hash-signer.md). It proves the statement $\mathsf S$ with the crate `prover` of [the BLAKE3 proof system](../../../shared/blake3-proof/), so it needs AVX-512 and carry-less multiplication. `sh run.sh` writes the outputs in about six minutes, from fixed test seeds.

| File | What it holds |
|-|-|
| `src/signer.rs` | Keys, signing and verifying, with counts of calls. It is for test keys and is not constant-time. |
| `src/gadget.rs` | The verifier as a circuit, *routed* (71 rows a layer, constraints 1 to 4) or *plain* (192 calls a layer). |
| `src/statement.rs` | Clauses S1 to S3 of [the tower's statement](../../../../notes/systems/proof-tower-machine-checks.md), with two slots. |
| `check.out` | A test vector, counts, flipped bits, and false signatures, routings, chains and quorums, with the constraint that refuses them on and deleted. Constraint 1 has no such case: under 3 and 4 the 71 rows need 71 distinct pairs of tag and position, which leaves no room for a longer run. |
| `search.out` | Size, time and cost of checking for the shapes that reach $2^{-132}$ per round. A shape is written as `prover` reads it. |
| `prove.out` | Medians of 21 proofs for the four shapes that the page quotes, on one core of a Xeon 8375C. |

On top of its calls, each circuit has products (`mul`), sums of eight products (`dot`), linear constraints and adders, and the outputs list them. One call in $\mathsf S$ is the simulation branch of the proof system itself. Lean's signer reproduces the test vector when [`VectorRun.lean`](../../../../lean/signing/stateless-hash-signer/VectorRun.lean) runs it on the seed, message and ledger identifier from `check.out`. `python3 lean_vector.py` reads [that run's output](../../../../lean/runs/StatelessVector.out), and prints the key, the BLAKE3 hash of the signature and the verdict, as in `lean_vector.out`.
