# The deep pin: sizes, tests and a prover

These scripts compute the parameters and proof sizes in [the deep pin](../../../notes/short-proofs/deep-pin.md), and test its lemmas over tiny fields. The prover and verifier are in [`prover`](prover).

Run each with `python3` in its own folder. They need numpy and scipy, and `NAME.out` is the output of `NAME` without arguments. The cost model, which assumes a price for encoding, and the size model for multi-round folding are in [`shared/polynomial-test`](../../shared/polynomial-test).

## Sizes

`sizes.py` searches a grid of parameters for the shortest proof. Each line of its output gives a mode, the base-2 logarithm of the prover's budget, the target in bits, and the parameters, where `w` is the base-2 logarithm of the witness length and `tot` is the expected size in bytes.

| Mode | Argument |
| --- | --- |
| `dp` | The deep pin, with the block fold |
| `dps` | The same, restricted to $D'=D$ and $t$ coprime to $L$ |
| `nf` | The pin without the block fold (Remark 4) |
| `rt` | The polynomial test |
| `rf` | The polynomial test with the block fold, as an estimate |

Four scripts read `sizes.out`:

- `certify.py` rechecks every round error of the `dp`, `dps` and `nf` sets with exact binomials and the full sums of Theorem 1. It also checks that the grinding fits the budget, and reports how much slack the bounds have.
- `equal_work.py` gives the saving when the deep pin is held to the polynomial test's tree, queries and agreement.
- `estimates.py` gives the savings on all the sets, the crossovers with folding, the sizes of wraps, the cost of the verifier in a circuit and the extractor's count of operations.
- `lean_rows.py` gives the parameters that Lean certifies. Its bound is a little looser, so some sets need a pin up to four symbols longer.

Three more give comparisons:

- `budget_sweep.py` gives the savings across budgets.
- `averaged_baseline.py` estimates what the polynomial test would gain from the double counting in the proof of Theorem 1.
- `folding_baseline.py` estimates the sizes of multi-round folding at the Johnson bound. Its last line gives nine tenths of the grinding to the query rounds, where the others give half.

## Tests

The tests exercise the oracle proof, without Merkle trees or grinding.

- `end_to_end.py` runs the protocol, the rebuilding of its messages and the extractor over GF(16), for six shapes.
- `rank_lemma.py` tests Lemma 2, the extractor and the block fold on planted sets over GF(16).
- `checks/exhaustive.cpp` enumerates challenges and answers over GF(4) and GF(8). `sh exhaustive.sh` builds it and runs twelve shapes.
- `checks/fold_round.py` shows that the bound for the fold round is attained over GF(2).
