# Quantum queries to a low-degree oracle

These programs go with [Proof-carrying data against quantum queries to a low-degree oracle](../../../notes/quantum-proofs/quantum-query-pcd.md). The Python programs need Python 3 and numpy. `bash run.sh` runs all of these and writes `NAME.out` beside each, and `bash run.sh calls/pinching` runs one.

`bounds.py` evaluates the page's bounds for extraction, zero knowledge and games, the forms of Theorems 14 and 16 as stated in Lean, the degrees they require, and the size of the register in Lemmas 25 and 26. Its inputs are the parameters of [the prototype](../../recursion/low-degree-oracle-pcd) and the counts of calls that `costs/queries.py` there prints. Its bits count oracle queries.

## The prototype and the hypotheses

The C++ programs in `prototype/` include the prototype's headers. Run `bash build.sh two` in the prototype's folder, and then `bash prototype/run.sh`, which takes about five minutes.

| Program | What it does |
|-|-|
| `recursion.cpp` | Reads the index that `dump_index` writes, and checks (I1) to (I5) of [the classical page](../../../notes/recursion/low-degree-oracle-pcd.md) and (H3) against the verifier's list of operations. Then it plants 27 faults in the list and the index, one at a time, and shows which check finds each |
| `types.cpp` | Logs a prover's calls on the cube, finds which digests each point holds, and reports types, slots, heights of trees and λ, for mergeable and final proofs |
| `verifiers.cpp` | Changes each word of an honest proof and of each digest in turn. Then it writes random strings that pass the three algebraic tests, and the same strings with the last equation unsolved, for `plain_verifier` to judge |

In `verifiers.out`, five changes are not refused by a test other than grinding. The two words of the last round's digest are never used. A change to the last counter, or to a word of the digest before the last round, changes only the last challenge. An honest message passes every value of it, so only that round's three grinding bits refuse the change.

In (I4), `recursion.cpp` counts among the masks the word z that multiplies u_A, which the prover sets to 0.

## Single steps of the proofs

The other programs test single steps of the proofs, by seeded random trials over fields of at most 16 elements and cubes of dimension at most six. Many also run *controls*, which lower the degree or leave out part of the construction. A control lies outside the claim, and may show failures.

| Programs | What they test |
|-|-|
| `locator/individual_degree.py`, `four_copies.py` | Lemma 10 at individual degree 4, and at degree 1 with four copies of the variables |
| `locator/greedy_set.py`, `binary_offsets.py`, `degree_budget.py`, `binary_pipeline.py` | Lemma 10 in the total model: the tied set B, the offsets, the degree needed, and all parts together |
| `locator/state_vectors.py` | The compressed oracle against the true one, on state vectors |
| `locator/cell_norms.py`, `wide_cell.py` | Lemma 12: the commutators on one cell, and the bound on a bad challenge in an empty cell |
| `calls/second_locator.py`, `call_states.py`, `empty_cell.py` | The second locator of Theorem 14: on labels, on real states (with the norms of the tracked vectors, history by history and summed over histories) and on all states |
| `calls/reprogramming.py` | Lemma 15: programming by swaps, as exact operators |
| `calls/recorded_picture.py` | Theorem 20: the change of picture when a call is recorded |
| `calls/pinching.py`, `progress.py` | Theorem 20: pinched swaps and groups of errors, on a plain random oracle |
| `calls/hidden_points.py` | Lemma 23: two runs whose functions differ at a hidden point |
| `locator/matroid_union.py` | Lemma 26: the set B computed from a greedy basis of a matroid union |

`locator/labels.py`, `calls/operators.py` and `calls/tables.py` hold shared tools for small fields. In the programs for Lemma 10 in the total model, `a`, `aJ` and `T0` are the page's δ, δ′ and n₀.
