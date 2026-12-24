# Toy models for proof-carrying data from LWE

These scripts accompany [Proof-carrying data of any depth from LWE, without circular security](../../../notes/recursion/lwe-proof-carrying-data.md). They check its algebra and combinatorics at small sizes, and compute its size bounds. Where a model needs a batch argument, a lookup table takes its place, so the models test the logic of the constructions and not their security. A *control* is a run with one rule dropped or altered, to show that the test can fail.

Each script runs under `python3` with no arguments, as in `python3 sizes.py`, and its output is stored in the `.out` file of the same name. The exception is `compiler.py`, which takes the arguments described in its header and whose totals are in `compiler_table.out`.

| Script | Section | What it does |
|-|-|-|
| `cell.py` | 3, 7 | Runs Pack and Copy at toy dimensions, with extreme and random noise. |
| `cell_bounds.py` | 3, 7 | Checks the parameter inequalities behind the cells, in integer arithmetic. |
| `compiler.py` | 4, 5 | Models the compiler with ideal cells, hash and batch argument. |
| `compiler_table.py` | 4, 5 | Runs `compiler.py` over many settings and controls. This is a long run. |
| `compiler_macro.py` | 4, 5 | Tests Lemma A4 and the extractor in a coarser model with eight wires. Its output holds three runs: with no argument, and with the controls `noG` and `noll`. |
| `equal_data.py` | 4 | Runs a cheater with and without the test that equal positions carry equal data, and makes steps at height 0. |
| `lifts_clock.py` | 3, 5, 6 | Checks the raising of heights ("lifts"), the Nest case, the clock and block rounding, exhaustively at small sizes. |
| `counter.py` | 7 | Tests the hidden counter: Lemma A6, and the descent condition in both systems. |
| `counter_order.py` | 7 | Runs two controls for the check that the counter's circuits read only earlier keys. |
| `sizes.py` | 8 | Computes lower bounds on the proof length and the reduction's loss in Theorem A1, and the block size of base LWE, with [the shared lattice estimate](../../shared/lattice_size.py). |
| `further_sizes.py` | 8 | Adds two larger groups of wires, the other numbers of ranks, the dimension at which the bound starts to say something, and the block sizes for the generator and the wheel keys. |
| `barrier_constants.py` | 9 | Checks that the faulty position stays hidden under leakage (Lemma B1), and the counting step of Theorem B2. |
| `potential.py` | 9 | Checks the potential of the soundness sketch on random trees. |
| `records.py` | 10 | Tests record lists in plaintext: the invariant, the counts, digests and memoized recursion. |
| `hostile_states.py` | 10 | Tests the invariant and the counts on lists that pass the invariant's test but were not made honestly. |
