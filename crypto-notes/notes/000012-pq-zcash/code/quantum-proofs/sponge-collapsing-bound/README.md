# Code for the collapsing bound for sponges

These scripts go with [the collapsing bound for sponges](../../../notes/quantum-proofs/sponge-collapsing-bound.md). One computes its figures, and the others test steps of its proofs on small cases. Each script's output is stored beside it, as `NAME.out`.

## The figures

`readings/sponge_readings.py` produces the page's figures, including the tables of Section 5 and of the appendix. Its last lines extend the first table of Section 5 to pins, the clock and the flat energy. In the quantum bounds of [the flat design](../../../notes/systems/flat-design.md), our non-recursive ledger, it substitutes Theorems M and K for the hash terms, using the estimated loads from [`shared/ledger-readings`](../../shared/ledger-readings/), which it imports. A run finishes in under half a minute.

    cd readings && python3 sponge_readings.py

Triples in the output are for a random function (Y), an ideal sponge (M), and the sponge with its query count doubled (Mx2). Rows are labeled as follows.

| Label | Meaning |
| --- | --- |
| `base`, `middle`, `strict` | The parameter set |
| `K`, `N` | The variant with a searched key, or with pins |
| `n`, `f`, `nc` | The basic reduction, the flat energy, or the clock |
| `0`, `1` | Without or with the option *hits* |
| `floor` | $\log_2$ of the least value of the bound |

A row such as `middle K n 0`, which is the first table of Section 5, gives the $\log_2q$ at which the bound reaches $1/2$, $2^{-10}$ and $2^{-20}$. A dash means that it is never that small. The searched key, pins and the basic reduction are in [the quantum reductions](../../../notes/quantum-proofs/quantum-ledger-reductions.md). The clock, which rewinds one segment of the run at a time, is in Section S1 of [their supplement](../../../notes/quantum-proofs/quantum-ledger-reductions-segments.md), and the parameter sets are in its Section S3. The flat energy, which merges two nested steps of the rewinding into one, and hits are in Section S4 of [their options](../../../notes/quantum-proofs/quantum-ledger-reductions-options.md).

## Small cases

The scripts in `toys/` need NumPy and SciPy. This rewrites all their outputs, in about a quarter of an hour:

    cd toys && bash run.sh

| Script | What it tests |
| --- | --- |
| `records.py` | Lemma 1 and the steps of Lemma 3, as exact norms on permutations of 5 to 8 points |
| `cells.py` | The norms of Lemma 4 and the densities of Lemma 5 |
| `gap_chain.py` | The steps of Theorem M(b), on all permutations of 8 points |
| `wide_gap.py` | The bound of Theorem M(b) against random second stages, in a simplified model of a very wide permutation |
| `paths.py`, `layer_counts.py`, `layer_blocks.py` | Lemma 5 again, and the counts and norms in the proof of Theorem M(d) |
| `wide_layers.py` | The bounds for one layer in Theorem M(d), in the same simplified model |
| `key_patch.py` | The patch, and the distribution of values in Theorem K(b), at $n=8$ |
| `key_records.py` | The map $\iota$ of Theorem K(c), one cell at a time |

On so few points the recording errors are large and the theorem's own bounds are vacuous, so most of these scripts test identities, counts and intermediate inequalities. A printed ratio is the largest value seen, divided by its bound. A *control* repeats a test with one clause of the argument removed, and is meant to fail.

`layer_counts.py` and `layer_blocks.py` sort the lines of a layer into classes.

| Label | Lines in the class |
| --- | --- |
| `R1`, `R2` | Those without which the record would not be Bad: `R1` where $N_j$ fails, `R2` where it holds |
| `C1`, `C2` | Those on a path of the type: `C1` for rows that occur only as last edges, `C2` for the others |
| `IC1`, `IC2` | `C1` and `C2`, on records in $I$ |
| `RC1`, `RC2` | `C1` and `C2`, where deleting the line's edge would bring the record into $I$ |

`sum` counts the lines of a class on one record, and `dens` counts the values of a cell that put its line in the class. `shape` counts the values of one cell that change the class of another line.
