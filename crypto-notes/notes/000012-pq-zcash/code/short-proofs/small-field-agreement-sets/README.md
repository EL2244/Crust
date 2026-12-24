# Code for short agreement sets

These scripts compute the figures in Sections 7 and 8 of [Decoding short agreement sets in a small-field polynomial test](../../../notes/short-proofs/small-field-agreement-sets.md). They need only Python 3. Run `python3 NAME.py`; its output is stored in `NAME.out`.

| Script | What it computes |
|-|-|
| `thresholds.py` | Options 2 and 3 in shapes 2 and 3: the least threshold in the dual and product forms, and the bits of each round. It also shows why shape 1 gains nothing, and prices the seeds and the verifier's direct check. It takes the other options' thresholds as inputs. |
| `options.py` | Options 1 and 4 to 7 in all three shapes. From our choices of $e$, $r$ and $A$, it computes the threshold, the bits of each round and the change in bytes. |
| `family.py` | The gain from Theorem 1 on the 396 parameter sets of family 2, which it reads from [the polynomial-multiplier test's list](../reed-solomon-polynomial-multipliers/parameter_sets.jsonl). It uses floating point. |
| `first_moment.py` | The points that a cheater passes by linear algebra, and by the first-moment estimate, which gives it unlimited computation. |
| `bought_poles.py` | The attack on our test by a prover whose rows are fractions, on toy fields: the seeds that it tries, the points that it passes and the length of its search, which it also estimates for shapes 2 and 3. An argument of `64` or `256` selects one field. |

A figure in bits is $-\log_2$ of one round's error, with ideal challenges.
