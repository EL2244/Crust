# Scripts for the recursive design's inner proofs

These scripts go with [the page on the four inner proofs](../../../notes/short-proofs/recursive-inner-proofs.md): the history proof H, the service proof Sv, and the wallet proofs V and S. They compute figures from the protocols as written there, and test the proofs' logic on small cases. The prover and verifier of H and Sv are in [`shared/recursive-proof/inner`](../../shared/recursive-proof/inner/), and `prover.sh` runs them.

Run each with Python 3 from this folder. `NAME.out` is the output of `NAME.py`. The scripts say "row" for a constraint, "coin" for a challenge and "leaves" for V and S.

## Figures

- `levels.py` computes the round errors of Theorems 1 and 3 in exact arithmetic, for uniform challenges. For H and Sv it also tries other agreements, and the closed bound of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056). It counts their rounds, hash calls and grinding, and the extractor's products.
- `sizes.py` counts the bytes of H and Sv, part by part, and their verifiers' hash calls, at all three decoding radii. The round errors of Theorem 1′ come from [`rounds.py`](../self-verifying-proof-coding/rounds.py).
- `rows.py` lists the constraints and adders of Appendix A, and prints how many there are. The counts do not depend on the constants PK and k0, for which it takes test values.

## The prover and verifier of H and Sv

`bash prover.sh` needs Rust and g++, and writes two files. `faults.out` has the verdicts on honest proofs, false statements, altered tables and altered proofs. An altered table must be accepted exactly when a direct evaluation of the constraints finds that it still meets them, as when the bit lies in a Keccak call that a short path skips. `times.out` has sizes, hash calls and median times on one core, at the three sets of sizes in Appendix A of [the coding page](../../../notes/short-proofs/self-verifying-proof-coding.md). `times.out` and `times_avx2.out` come from one core of a Xeon Platinum 8488C, the second with `RUSTFLAGS="-C target-cpu=x86-64-v3 -C target-feature=+pclmulqdq"`.

`bash prover.sh lean` also runs [a Lean program](../../../lean/systems/recursive-machine-checks/tools/InnerColumns.lean), and [a second one](../../../lean/short-proofs/self-verifying-proof-coding/cube-root/run/InnerColumns.lean) for the cube-root formats, and writes `lean_agreement.out`. It evaluates Lean's text of each verifier on the words that ours computes, for honest proofs, proofs with a flipped bit and proofs of tables with a flipped bit, and compares the verdicts, the start strings and the record of a toy chain.

## Checks

- `compare_rows.py` compares the constraints of H with those of the program for non-spend proofs. Its first lines give the command.
- `extract_full.sh` runs that program's extractor on a full table, and counts its products.
- `tags.py` checks Lemma 2(b) for the columns and nodes in the first and last stratum of each level, in all six formats: each tag has one parent, of higher rank, and one slot there. It also prints where the roots of V and S fall in their steps.
- `reads.py` checks the selectors of Lemma 1, and its borrow and adder constraints on 5 bits. Over a small field, it also shows why Theorem 1 lets public summands vary by line, but not the constraints themselves.
- `run_logic.py` checks that the constraints force a run of reads, exhaustively on 1, 2, 3 and 5 lines, with one port and one-bit values. It then drops each constraint in turn, and finds a counterexample each time.
- `format_game.py` plays the game of Theorem 2 with random queries, on a toy format with digests of 6 to 14 bits. In the terms of Section 4 of the page, it checks that no reading changes before a cell draws a barred digest, and prints how often one is drawn beside the bound. The bound is below 1 in the first three settings. The last two make more queries, so that more readings reach a column, and there the bound is vacuous.

The last line of `format_game.out` counts failures under five changes. Failures appear if a digest of the same class is no longer barred (`nosame`), if a parent's slot is no longer barred (`noparent`), or if columns lose their index (`noindex`). None appear when the two toy formats share a start string (`samefd`) or a constant (`oneC`), since each digest then still has one slot.
