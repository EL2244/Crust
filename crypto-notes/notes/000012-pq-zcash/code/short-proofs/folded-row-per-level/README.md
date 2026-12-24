# Parameters and sizes for one word per symbol

This folder holds the parameter sets of [Shorter recursive proofs, by committing one word per symbol](../../../notes/short-proofs/folded-row-per-level.md), with their round errors and lengths. `sh run.sh` writes the two outputs below, using the programs in [`shared/row-tails`](../../shared/row-tails).

| File | What it holds |
|-|-|
| [`shapes.txt`](shapes.txt) | One parameter set to a line. A number before `=` is the padded length in bytes, and the header of [`tail_rounds.py`](../../shared/row-tails/tail_rounds.py) gives the order of the other fields |
| [`tail_rounds.out`](tail_rounds.out) | For each level, its threshold, its list sizes and the bits of its rounds, in exact arithmetic |
| [`wire.out`](wire.out) | For uploads and block proofs: the decoded length (`long`), the mean and 99th percentile of the encoded length, and the probability of overrunning the padded length |

A figure in bits is $-\log_2$ of the error of one round of one proof, with uniform challenges.

## Reading the names

The tails HA, HL and HH are defined in section 3 of the page.

| Part of a name | Meaning |
|-|-|
| `samples`, `multipliers` | The tails HL and HA |
| `clear` or `johnson`; `cube` | The tail HH on Johnson folds; on cube-root folds |
| `.upload`, `.block`, `.big`, `.mid` | The mergeable proof, the block proof, and the two wide shapes Big and Mid, which merge many proofs at once |
| `thin-`, `.inner` | The [thin registry](../../../notes/short-proofs/proof-codecs-split-merge.md#masking-only-the-release), which masks only the last proof before a release; the unmasked proofs before it |

Each row fold in `tail_rounds.out` is shown under up to four bounds. The sets are sized with `closed`, the closed form in Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056), or with `cube`, the cube-root bound. For comparison, `seven` is the older Johnson-range bound with exponent 7, and `own` is ours. [The page on the coding step](../../../notes/short-proofs/self-verifying-proof-coding.md) compares all four.

## What general bounds give

[`checks/word_coins.py`](checks/word_coins.py) computes what general bounds on correlated agreement guarantee, without Theorems H and L, for a round whose coefficients have 64 bits. That is 41 to 48 bits at the best threshold. At the thresholds that step H uses it is 14 to 35 bits, and 44 on one wide level that lies within unique decoding. The bound of [Chiesa, Weissenberg, Yogev and Zheng](https://arxiv.org/abs/2611.15128) for multipliers of degree one gives step H 40 to 56 bits at the best threshold. The script also finds the numbers of classical queries at which the bound for one proof reaches 1/2 and $2^{-20}$. Run `python3 word_coins.py < ../shapes.txt` in `checks`.

[`checks/lean_rows.py`](checks/lean_rows.py) confirms that the levels in [the Lean certificate](../../../lean/short-proofs/folded-row-per-level) are those of `tail_rounds.out`, with the same queries and grinding, and that the pairs of levels for HH and HL have the prover's numbers of bits in each rider and each test.

[`checks/extractor_time.py`](checks/extractor_time.py) counts the extractor's products for each shape, from the levels in `tail_rounds.out`.

Proofs with the tails HL and HH are made, verified and timed in [the companion page's folder](../proof-codecs-split-merge/proofs).
