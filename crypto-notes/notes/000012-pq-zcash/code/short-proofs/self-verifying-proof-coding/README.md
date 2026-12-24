# Sizing a self-verifying proof at three decoding radii

These programs compute the round errors and proof sizes in [the page on the three radii](../../../notes/short-proofs/self-verifying-proof-coding.md). `sh run.sh` writes every `.out` file but `proofs.out`. Pool is the shape of a mergeable proof and Seal that of a block proof, as in section 3 of the page.

- `rounds.py` computes the round errors of the Johnson, cube-root and unique-decoding shapes under each count of bad challenges. It prints the bits of the weakest round, and of the sum over one proof. `python3 rounds.py SOURCE SHAPE` prints the rounds of one shape, level by level.
- `shapes.py` evaluates the shapes of Appendix A: bytes, calls, the blocks left after the children's verifiers, hiding bounds, the randomness of one attempt, the thresholds under source (d), the extractor's products and modeled proving times.
- `search.py` counts the bytes of a proof and the hash calls of its verifier. It also searches for Pool and Seal shapes with 132 bits in every round, and lists those that trade bytes for modeled time.
- `closing.py` searches for shapes that can verify one another, at the cube-root radius or with unique decoding. Its byte counts for Pool leave out the accumulator.
- `inner.py` searches for levels of the history and service proofs at those two radii.
  The searches suggest shapes, and Appendix A lists the ones chosen, which differ in places.
- `times.py` sets [the measured times](../../systems/build-timings/) of the four variants side by side, as means of two series of medians, with the times for old notes and the memory.
- `cube_root_check.c` tests the two inequalities in the proof of Lemma 4(i) on every line of seven small cases: fields of 8 and 16 elements, degree at most 1, and 6 to 8 points. It takes one agreement set for each bad challenge, which its output calls a coin.

`sh proofs.sh` builds the sixteen circuits at each radius with [our prover](../../shared/recursive-proof), and writes `proofs.out`. It runs the ledger's test chain on real proofs, and then again with one check cut from three circuits, as in [the tests of the format](../../recursion/self-verifying-proof-format). It takes about 15 minutes.

A `SOURCE` names a count of bad challenges. A trailing `*` multiplies the count by the number of rows.

| Name | Count in section 2 of the page |
|---|---|
| `cubic`, `closed` | source (a), and its closed bound |
| `interp` | source (b), with its degrees given by a formula |
| `five` | the leading term of source (c) |
| `seven` | source (d), to which the Johnson shapes are sized |
| `cube` | Lemma 4(i) |
| `unique`, `square` | the two counts of Lemma 5, for one row |
| `mixed` | `unique` where it applies, and otherwise `cube` |

Round errors are for uniform challenges. Calls and bytes are exact for the four shapes of the cycle, and are counted relative to a base shape for the inner proofs. The times that guide the searches come from a linear model with assumed unit costs.
