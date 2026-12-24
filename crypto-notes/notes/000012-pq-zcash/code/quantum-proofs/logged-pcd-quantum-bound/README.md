# Code for the quantum bound for logged proof-carrying data

These programs evaluate the bounds of [the main page](../../../notes/quantum-proofs/logged-pcd-quantum-bound.md), and test its inequalities on small random provers. They need Python with numpy and scipy. Run each from this folder. The `.out` files hold their outputs.

| Program | What it does |
|-|-|
| `bound_digits.py` | Computes the errors, times and digest lengths of Section 10, for the Ligero instance and for a short proof with illustrative parameters: by Theorem 1, with the clock, for a whole chain, and for the instance resized to more queries or a smaller slack. It also gives those of the short proof with classical queries only (Section 3 of the supplement) |
| `ligero_sizes.py` | Counts the wires of Check for the Ligero instance (Lemma 8), and finds the shortest body for which a node can check its own size |
| `ligero_check.py` | Runs that instance at toy dimensions over GF(2^16), with the real sponge: prover, native values, Check, and Check written as constraints. It compares the counts with `ligero_sizes.py`, and tries altered bodies, altered records, a prover with a false wire, and two colliding columns in both orders. It takes about a minute |
| `operator_checks.py read [SEED]` | Tests the read and the bound on bad challenges (Lemmas 7 and 4) in 108 cases. A control runs one search for each multiplier γ, in place of one search over all of them in superposition |
| `operator_checks.py forks [SEED]` | Tests the fork bound, with and without classical queries (Lemmas 3 and 9), in 72 cases, and compares it with Grover search |
| `classical_queries.py` | Tests Lemma 9 in 60 cases where the order of classical and quantum queries is adaptive. A control leaves out the rewinding to the first classical query |
| `fill_channel.py [SEED]` | Simulates Fill (Lemma 6) as an exact channel, in 126 cases |
| `end_to_end.py K` | Runs the argument of Theorem 1 at depth 1 over GF(4), on prover K = 0 to 5 of `toy_prover.py`. The output file has all six in order |

The dimensions are small. The end-to-end test is a weak one, and idealizes the step in which Fill returns from phase estimation.
