# Code for the projected-quotient test

These scripts evaluate the bounds of [Testing Reed–Solomon rows with projected quotients](../../../notes/short-proofs/projected-quotient-testing.md), and test its lemmas over small fields. They need Python 3 with numpy, and g++. Run each in this folder; `NAME.out` holds the output of `NAME`.

## The bounds and the running example

- `bounds.py` computes the errors of the sample and the projection, rounded outward, and is the library for the other scripts. Run alone, it finds the least number of short samples for two parameter sets.
- `example_rows.py` gives the three lines of the running example's table and the figures around it.
- `example_bytes.py` compares bytes with the [polynomial-multiplier test](../reed-solomon-polynomial-multipliers) at the example's $k$, and on one set with 24-bit symbols. `example_best.py` does so at the best $k$ that it finds for each test. Both try the example with 20 and 21 bits of grinding at the queries.
- `hashed_example.py` gives the example's figures for the non-interactive form of section 4, and for quantum queries.
- `seeds.py` evaluates the Lemma (seeds) of section 9 on the example's projection round.

## The parameter sets of section 9

`layers.json` lists the parameters of the 137 sets in groups 1 to 4, and the errors that each allows its rounds before grinding, for ideal challenges. The scripts check inequalities; section 9 says what else a layer must meet.

- `integer_certificate.py` checks the sample, projection and query rounds of every set in integer arithmetic. With the argument `rows` it prints all terms for the sets of Appendix A (`integer_certificate_rows.out`).
- `short_samples.py` gives the bits of each round in groups 3 and 4, the margin of a false claim, and the least number of samples with and without Theorem 4.
- `ranges.py` gives the ranges of each group, the gain per query over the Johnson bound, the search that rejected points cost, and the forced and proved sample counts and interpolation margin of section 8.
- `fold_rounds.py` gives the bits of the block fold for groups 1 and 5. For group 2 they are in [the standalone proof's folder](../standalone-leaf-proof/rounds.out).
- `weight_cap.py` counts the extra symbols that the answer would need without the cap on weights.
- `lean_rows.py` writes the sets as rows for the checker in [the Lean folder](../../../lean/short-proofs/projected-quotient-testing), with the free parameters that it picks.

## Tests over small fields

- `list_counts.py` checks the closed form for $s=2$ in rationals, and the count of Lemma 3(ii) by enumeration.
- `sample_toy.sh` builds `sample_toy.cpp` and runs the settings in `sample_jobs.txt`. It tests ranks, thickness, the steps of Theorem 4 and the split term over prime fields. At the larger primes, sampling sees few cases.
- `module_toy.sh` runs `module_toy.py`, which tests general modules, masks and repeated abscissas. It takes a long time.

In the code, *strata* as a kind of sample means classes, *iid* means one set, *general* is the bound of Theorem 1G alone, and *stepwise* adds Theorem 4. A type $(p,m)$ is written `(i, u)`.
