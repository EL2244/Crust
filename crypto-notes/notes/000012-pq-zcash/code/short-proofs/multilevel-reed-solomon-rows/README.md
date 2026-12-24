# One small-field row per level in multi-level Reed–Solomon proofs

These programs compute the sizes and error bounds on [the page](../../../notes/short-proofs/multilevel-reed-solomon-rows.md) and in [its supplement](../../../notes/short-proofs/multilevel-reed-solomon-johnson.md), run the commitment with seeds at full size, and test some of the arguments over tiny fields. They need Python 3 with numpy and scipy, and g++ with OpenMP. `NAME.out` is the stored output of `NAME`.

## The cost model: `prices/`

`bash run.sh` recounts everything from the stored towers in `towers.txt`, in a few minutes. `bash run.sh all` first searches for those towers again, which takes much longer.

| File | What it does |
| --- | --- |
| `optimiser.cpp` | Searches for the smallest opening proof within a modeled prover time, for each line of `jobs.txt`. Its header explains the options and the letter for each kind of level |
| `tower_count.py` | Counts each tower's bytes, modeled time, verifier work and round errors. `parameter_towers.txt` selects seven towers, which are counted level by level |
| `sizes.py`, `savings.py` | Print the tables of sizes, and the savings in the page's nine cases |
| `ranges.py`, `level_counts.py` | Give the ranges of parameters and counts of levels, over all towers in `tower_count.out`. `ranges.py` also prints the supplement's tables, its verifier costs and its lower bound on a name |
| `seed_bound.py`, `seeded_levels.py` | Evaluate Theorem 3 with the exact interpolation count, for the page's example and the prototype's levels |
| `outside_values.py` | Computes the round errors of Theorem 4 in exact fractions |
| `sampled_folds.py` | Gives the parameters of Lemma 4 |
| `folded_radius.py` | Computes the bits per query of folded codes, a table that the optimizer uses |
| `other_fit.sh` | Repeats the search for seven cases under a second pair of time constants |

Times are modeled, for one core. The search is heuristic, and its results vary by about 1.5%. `tower_count.py` counts the errors of the points, the folds, the multipliers, the point $\zeta$, the lists and the names. It leaves out the other sumcheck and merging rounds, the towers tuned for circuits, and those that use published radii.

## The prototype: `prototype/`

This is the commitment with seeds of Section 8, as a replacement for the commitment of [the history proof](../../sets/pruned-epoch-nonspend). `build.sh` compiles that proof twice, as it is and with the files below, using its reference prover. It needs AVX-512 with GFNI and VPCLMULQDQ. `bash run.sh` writes `calls.out` in roughly fifteen minutes. `bash run.sh times` writes `times.out` and `bash run.sh search` writes `shapes.out`, each in a few minutes.

| File | What it does |
| --- | --- |
| `commit.h`, `ring_switch.h` | The prover: two one-row levels and a row in the clear |
| `commit_verifier.h` | The verifier, which also records itself as a circuit |
| `shapes.py` | Searches for the shapes with the fewest hash calls, and with `check` prints every round error of a shape with seeds |
| `last_level.py` | Estimates the bytes and calls of the tuned proofs with the polynomial-multiplier test as their last level. Run it with `python3 last_level.py` |
| `determined.py` | Checks that the circuit's rows fix every auxiliary word of this verifier, other than the bits of Merkle paths |
| `commit_time.cpp` | Times encoding, hashing and grinding, beside the cost model's two pairs of constants |

In `calls.out`, a line `gadget` gives the circuit's calls and auxiliary words, and a line `verifier` leaves out four calls for a toy public digest. The faults are a false value at the ring switch (1), a changed combination of the rows (2), a false early value (3), a changed $h$ (4), no grinding (6, 14), changed points (5), tags (7, 10), masks (8) and strata (9), a changed row handed down (13, 17), and at level 1 a changed combination (15) and $h$ (16). Faults 11 and 12 skip the grinding at the ring switch and at folds. This commitment grinds at neither, so they are not run. The tables are test data from a fixed seed. The times were taken on one core of a Xeon Platinum 8488C.

## Small tests: `toys/`

`bash run.sh` runs all three.

| File | What it does |
| --- | --- |
| `one_row.cpp` | Runs a one-row level against cheating provers, and checks the light tuples of Theorem 4's proof over all multipliers. It includes the field arithmetic of [`named_tower.cpp`](../multilevel-reed-solomon-johnson/named_tower.cpp) |
| `sampled_fold.py` | Checks the main step of Lemma 4 on planted words. Of 22,139 cases, 181 have enough bad challenges to test the count of triples, and none violates it |
| `layouts.py` | Checks the succinct evaluation of folded weights in the page's two layouts, the second in two ways, and counts multiplications |

In `one_row.out`, lines marked CONTROL or forced, and light tuples with $e=1$, deliberately lie outside the hypotheses. Rates are sampled, so a few events can put a run above a small bound: a false outside value passes 4 times in 150,000, where the bound gives a mean of 2.3. The fields are too small to exercise the bound of Theorem 3.
