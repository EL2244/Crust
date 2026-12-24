# Scripts for the polynomial-multiplier test

These programs compute the errors and sizes in [Testing Reed–Solomon rows with polynomial multipliers](../../../notes/short-proofs/reed-solomon-polynomial-multipliers.md), and check its lemmas over small fields. Run `python3 NAME.py` in this folder. Each program's saved output is in the `.out` file of the same name.

| Script | Sections | What it computes |
|-|-|-|
| [`running_example.py`](running_example.py) | 1, 5, 7, 9 | Thresholds, errors and response sizes in the running example, for six distributions of the multipliers. It also counts the 71 scalar responses that reach the ceiling, and the bits that the divisor in Theorem 1 gains |
| [`opening_bytes.py`](opening_bytes.py) | 1 | The size of an opening of the commitment, beside scalar multipliers and the Johnson bound, in floating point. Scalars take the threshold that gives the fewest bytes, and so fewer responses than at the ceiling |
| [`tuned_sets.py`](tuned_sets.py) | 8 | The last round's bits for two folding proofs, with $r$, $e$ and $A$ retuned for an error of $2^{-132}$ |
| [`johnson_baseline.py`](johnson_baseline.py) | 8 | The same two proofs with every level after the first at the Johnson bound. Its argument is the path of the program `bits`, built from [the cell prototype's prover](../../shared/cell-prototype/prover) |
| [`published_bounds.py`](published_bounds.py) | 8 | What unique decoding and the bounds up to the Johnson radius guarantee for the same two last levels, with the protocol unchanged, in floating point |
| [`round_errors.py`](round_errors.py) | 8, Appendix C | The errors of three rounds (multipliers, $\zeta$ and points) for every parameter set, in exact arithmetic, with their ranges by family |
| [`query_bounds.py`](query_bounds.py) | 6, Appendix A | The numbers of oracle queries at which Theorem 5's bound and a quantum bound of the same shape reach 1/2, and the nonces that open one root to two arrays |
| [`lean_rows.py`](lean_rows.py) | Appendix C | Matches the parameter sets with the rows that Lean checks |

A figure in bits is $-\log_2$ of the error of one round, against classical attackers and with the verifier's randomness taken to be ideal.

## The parameter sets

[`parameter_sets.jsonl`](parameter_sets.jsonl) has 906 sets, one to a line, and the header of `round_errors.py` explains their fields. Of these, 900 are distinct, or 895 if we ignore the factors for grinding, rejection and union bounds.

The sizes, factors and target of a set are inputs, and a set is marked `ok` if it meets its own target. Targets run from 99.8 to 256.5 bits. Most are 128 or 132, and 23 lie just below a whole number.

The output of `round_errors.py` ends with ranges by family, including the gap in bits to the attack of Section 6. Against the direct test, the attack that we count passes at most $k-1$ points. Where symbols are split over a subfield, with $\beta>1$, we estimate that it passes $k_2-\lceil c/\beta\rceil$.

[The Lean development](../../../lean/short-proofs/reed-solomon-polynomial-multipliers/README.md) checks the same sets.

## Checks over small fields

In [`small-fields/`](small-fields), `bash run.sh [NAME ...]` builds and runs the checks. The C++ programs need g++ with OpenMP. Probabilities are computed exactly, but the searches for bad words are not exhaustive.

| Programs | What they check |
|-|-|
| `failure_probability` | The largest failure probability found, beside the bound $\epsilon_1$ |
| `relations`, `short_seeds`, `coprime_groups`, `uniqueness`, `structure` | The deterministic steps of Theorem 1G, on syndromes |
| `seeds_and_witnesses`, `seed_blocks`, `growth`, `short_sets` | The lemmas on seeds, witnesses, growth and short agreement sets |
| `second_polynomial`, `dual_basis` | Theorem 3, the dual basis of Section 8, and the whole commitment against fractions |
| `tight_examples` | The examples that meet the bounds or mark their limits |

Some cases lie outside the hypotheses on purpose: monomial bases below $k+3r$ points, too few seeds, and unscaled powers. They are controls, and their outputs show failures.
