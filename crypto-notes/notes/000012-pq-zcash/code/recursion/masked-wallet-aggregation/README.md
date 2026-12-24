# One masked proof over many wallet proofs

These scripts go with [the page on the seal](../../../notes/recursion/masked-wallet-aggregation.md) and [its supplement](../../../notes/recursion/masked-wallet-aggregation-layouts.md). Some evaluate the bounds at the seal's parameters, for uniform challenges. The others run small models of the protocol. Three folders go with [the prover and verifier](../../shared/masked-seal/): [the circuit files](circuit/), [runs on wallet proofs](prototype/) and [a second verifier](second-verifier/).

Run each Python script from its own folder; `hiding/cuts.py` needs numpy. The file NAME.out holds the output of the command shown. Terms are those of the page: a *pad* masks one word that the prover sends, and a *draw* is one round of challenges.

## Sizes and bounds

- `formats.py` holds the parameters: the sizes of the slot program, and the shapes, grinding and advice of the 19 formats. They have 70 levels in all, of which 51 are sampled and 19 are last. `shape.py` derives the lengths of rows and codes from them. Neither prints anything.
- `sizes.py` computes the mean length of a seal in each format.
- `levels.py` computes the error of every round of the commitment in exact arithmetic. It also counts pads, draws, words and grinding, and the least and greatest length of a proof.
- `advice.py` finds the least advice $L$ and $u$, and runs the parameter test of Lemma 3 in integers.
- `lean_table.py` prints the formats and their advice as [a Lean file](../../../lean/recursion/masked-wallet-aggregation/FormatTable.lean).
- `extractor_cost.py` estimates the field products of the extractor with the fast decoder.
- `summary.py levels.out` gives the fewest bits for each class of sampled level, the number of rounds in steps 1 to 7, the cost of locating errors row by row, and the full table of levels. Its line "cited bound only" uses the closed form of Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) (ePrint 2026/2056), about two bits weaker than the supplement's figure.
- `cited_bounds.py levels.out` gives the weaker guarantees that published coding bounds provide for the same parameters: that theorem, and Theorem 9.2 of [Bordage, Chiesa, Guan and Manzur](https://eprint.iacr.org/2025/2051) (ePrint 2025/2051). It ignores the seeds of the last level, and takes the minimum over the levels, whose composition under these bounds is not proved. It uses floating point.
- `retune.py levels.out` searches for better advice, in floating point, and finds that no sampled level keeps 132 bits with one point fewer. The "sharp form" is the bound that the page uses. The "plain form" has the slightly larger terms of Lemma 4 of [the page on multi-level proofs](../../../notes/short-proofs/multilevel-reed-solomon-rows.md), and misses 132 by about 0.01 bit at 2 of the 51 sampled levels.
- `hiding/stops.py` computes, for every format, the probabilities of stops (Proposition 6) and the hash calls of an attempt. Its last line is the bound for the sketch at the end of Section 6.
- `hiding/bounds.py` evaluates the bounds of Theorems 3 and 7, and the costs of the extractor that follow Theorem 3. It reads `extractor_cost.out`.

## The small models

The models of the protocol end with the folds of level 0, and draw their challenges at random in place of a hash.

- `toy_protocol.py` runs steps 1 to 7 over GF(256) against a greedy cheater, and tests the last claim directly on the table. It also runs seven mutants of the protocol, listed at the top of the file. `toy_protocol.py row 0 3000 1` is a single experiment (kind, mutant, runs, seed). Pass rates carry sampling error, and at this size mutant 6 cannot be told from the protocol. A few honest runs stop on a zero challenge.
- `toy_lemmas.py` checks the borrow constraints of Lemma 1, the rounds of Lemma 2, the basis of the subfield, the parameter test of Lemma 3, the last level and the decoder, mostly on small fields.
- `hiding/toy.py` runs steps 0 to 7 over GF(2^16), with the samples and opened columns, and compares the distributions of views exactly, as affine spaces. Its mutants remove masks or fix challenges. It is a long run.
- `hiding/cuts.py` does the same for the words sent before a stop. It also checks the tail bound for the cap on grinding, and the bound for redrawing a set.
- `hiding/basis.c` measures how often a layer's basis search fails. Its first line holds the command, and it needs carry-less multiplication.

In the outputs, a "coin" is a challenge and a "shut" column is an unopened one.
