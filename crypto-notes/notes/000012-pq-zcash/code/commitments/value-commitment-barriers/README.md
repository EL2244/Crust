# Three barriers for value commitments

The programs here compute the figures of [the page of this name](../../../notes/commitments/value-commitment-barriers.md). Each has its output in the `.out` file of the same name.

[`group_size.py`](group_size.py) computes the two tables of Section C: the lower bound of Theorem 2a on the size of the group, and estimates of the group sizes that [Wagner](https://doi.org/10.1007/3-540-45708-9_19)'s algorithm, quantum list search and lattice reduction reach. It also gives the other forms of the bound in that section, and the bits of security in the example after Theorem 1. It takes the root Hermite factor and the core-SVP cost from [lattice_size.py](../../shared/lattice_size.py).

[`closing_size.py`](closing_size.py) computes the figures of Section D: the table of lower bounds on closing data, with the best parameters for each entry, the room that the proofs' constants leave, the example after Theorem 3a, the sizes of the scheme in Proposition 2 at 128 and 256 bits, and the bounds at the number of calls that the BLAKE3 wallet proof makes. It reads that number from `prover_calls.out`.

[`chosen_randomness.py`](chosen_randomness.py) evaluates the cost of the attack on salted shares by a committer that chooses its randomness. It also implements the scheme over lazily sampled oracles, and runs the attack on small instances until the verifier accepts a bundle that does not balance. It takes about a minute and a half.

[`prover_calls.sh`](prover_calls.sh) counts the distinct hash calls in 100 wallet proofs of the main shape. It copies the crate `prover` of [the shared workspace](../../shared/blake3-proof) to a temporary folder, wraps its two compression functions in a log ([`log.rs`](prover-calls/log.rs)), and adds the program [`count.rs`](prover-calls/count.rs). It needs Rust, AVX-512 and carry-less multiplication, and takes about four minutes. The calls spent on grinding are random, so that row of the output differs between runs (the page uses their expected number), and the row for salts sometimes by a few calls.

Run the Python scripts with `python3 NAME.py`. They need only the standard library.
