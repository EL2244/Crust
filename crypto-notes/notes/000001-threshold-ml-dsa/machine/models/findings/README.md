# Choice of signer sets in majority Moulin

Here is a Lean model of Algorithms 11 to 13 of [majority Moulin](../../../specs/moulin-majority.md#10-choosing-the-next-set), by which the coordinator records findings and picks the next signer set after a failure. Soundness of findings (`Sound`) is assumed, and these files do not prove it. See [the proof file](../../../proofs/moulin-majority-rules.md#1-late-parties-the-claims) for the claims and for [how the model differs from the text](../../../proofs/moulin-majority-rules.md#6-how-the-models-differ-from-the-text).

## Definitions

The statements build on [Basic](lean/Basic.lean) up to line 41 (sets, pairs, covers), on [Model](lean/Model.lean), and on `honestSilent`, `anyLate` and `RunH` in [Outage](lean/Outage.lean) (lines 204 and 374 to 385), which count honest silences.

## Theorems

| Lean | Claim |
|-|-|
| [`never_bottom`](lean/Main.lean) | Theorem 1: a set is always found |
| [`no_false_blame`](lean/Main.lean) | no honest party is identified, and no dispute pair has two honest ends |
| [`failed_sets_bounded`](lean/Main.lean) | the count of section 10 holds, for sets that fail with a finding |
| [`outage_exact`](lean/Exact.lean), [`outage_bound`](lean/Outage.lean) | Theorem 2: the count with honest silences, in two forms |
| [`failed_sets_sharp`](lean/Refined.lean) | Theorem 3: a count that is sharper where $`T - 2f \ge 2`$ |

Four witnesses confirm that the statements are not empty. Algorithms 12 and 13 always have a next step (`notes_total` and `chooses_total` in [NeverBot](lean/NeverBot.lean)), polynomials over a field make up a code of the kind the model expects ([Poly](lean/Poly.lean)), the count is attained at 3 of 4 ([Examples](lean/Examples.lean)), and honest silences do arise ([Silences](lean/Silences.lean)). [A script](../../../code/calc/moulin/failed-sets.py) applies the same rules to shares modulo a small prime.

## Build

Lean 4.34.1 and its core library are all the files need. [Check](lean/Check.lean) lists the theorems; running `./check.sh build WORK models/findings` in [machine/](../../README.md#checking) builds them.
