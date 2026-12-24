# Code for the quantum bounds from one proof layer to the ledger

These programs go with [the quantum bounds for the registry design](../../../notes/quantum-proofs/quantum-layer-ledger-bounds.md). Run a script with `python3 NAME.py`; its output is in `NAME.out`. The checks of the lemmas need numpy, and the tile checker needs Rust.

## The bounds

These scripts evaluate the bounds for ideal oracles. Round errors and honest loads are inputs. Figures that run through the levels of recursion assume (S1)–(S4) with no loss.

- `bits.py` has the bounds as functions. It finds the number of quantum queries at which a bound reaches 1 or 1/2, as a base-2 logarithm, and prints the figures that Sections F and G quote outside the two tables of bits.
- `table.py` prints those two tables. Both scripts round down to a tenth, except that a value within 0.005 below a tenth prints as that tenth.
- `bits_decimal.py` evaluates the same formulas, written separately in 150-digit arithmetic, and prints three decimals.

## Checks of the lemmas

Both scripts work on small cases. Neither tests Lemma 4 or the theorems.

- `cell_norms.py` checks the norms of Lemmas 1 and 6, and an inequality for one sequential query, of the kind behind Lemma 3.
- `recorded_calls.py` checks Lemma 5's inequalities for a recorded query, and the algebra of its closed form. For [the quantum tower theorem](../../../notes/quantum-proofs/tower-quantum-theorem.md) it also checks a second closed form, the measurement of one cell, and a reversible circuit that keeps the oracle's database as a sorted list.

## The listing rule

The folder `tiles` tests the listing rule, the specification's C6, about which Section E states the four facts (T1) to (T4). In the code, the list of tiles is the *lane*, and a tile that validators build themselves is *native*.

- `listing.rs` holds the rule, a simulator, an exhaustive checker and a set of mutants, which are deliberate changes to the rules and are listed at the top of the file. `sh run.sh` builds and runs it in a few minutes, and `run.out` is the output.
- `listing_trace.py SEED` is the rule in Python, and `run.sh` compares the two programs' traces.
- `summary.py` totals the lines of an exhaustive run, read from standard input.
- `slots.py` goes through every allowed shape of era. It checks that label slots are distinct, which is the slot clause of (T1), and that nodes are nested or disjoint, and it counts the nodes.

The checker uses small timings and shapes, and accepts an outside builder's proof for a tile once its last epoch closes. After each block it tests invariants that include the four facts, with (T4) only where all tiles are native, and it searches for a double spend. Its exhaustive runs find no violation, and spending pauses only where the bridge between eras is shorter than an anchor's life plus the lag.

Every mutant but one leads, in some configuration, to a double spend or a broken invariant. The exception is `nocanon`, which drops the test that the list is canonical before a single epoch extends it. That test saves lookups and has no part in safety. In the simulation at the top of `run.out`, with outside builders who never deliver, a wallet that returns after 103 epochs needs 47 lookups with the test and 91 without it.

Validators must keep or restore pruned entries across a reorganization. The rows `r2/0`, `r3/0` and `r3/1` show our design accepting a double spend when they do not. In a row `rN/K`, the reorganization is N blocks deep, and only the entries pruned in the last K blocks return.
