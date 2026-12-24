# Lower bounds on storage and reads in a pruned ledger

These files prove Theorem 3(d) and Lemma 7 of the [lower bounds for a pruned ledger](../../../notes/sets/pruned-one-time-notes.md), and check counting arguments and real inequalities from the other proofs. The steps that involve entropy, oracles or reductions are proved on that page, and are not formalized.

The storage bounds use the namespace `StorageCounting`. Keys and coins are uniform on finite types, so probabilities appear as counts of points. The page's setup $\sigma$, which holds the public parameters and the helpers' secrets, is fixed, and the counts hold for each value of it.

| Theorem | File | What it says |
| --- | --- | --- |
| `filter_count`, `filter_bits` | `StateFilterCount.lean` | Few tuples of `n` keys can have `m` of their keys accepted by a short state that accepts at most `a` keys. This is a counting form of the term for the keys in Lemma 2. In `filter_bits` the states are strings of at most `S` bits. |
| `pairs_count` | `StateFilterCount.lean` | If at most `a` keys get an answer, each a list of at most `z` contents, then at most `a * z` pairs of a key and a content are accepted, as in the remark on lists after Lemma 2. |
| `swap_count_rate` | `StateFilterCount.lean` | The count under the hypotheses of Theorem 2, without contents. The worlds `B i` are arbitrary, and enter only through liveness and blindness. In the real world `A`, long states are rare and the total number of accepted keys is bounded, which is the rate η. It rests on `swap_count` and on Markov's inequality, `markov_out`. `swap_count_instance` meets the hypotheses for any number of keys of any length, with a state that lists them, the same in all worlds. |
| `swap_count_bits` | `StateFilterCount.lean` | The same count in bits. If η = 2^-(b+1), 2^(b+1) divides the number of keys, g ≤ 1/8 and n(ε + δ) ≤ (n − m + 1)/8, then S + 3 ≥ bm − log₂ C(n, m). For n(ε + δ) ≤ 1/8 we take m = n, and η = 2^-40 gives 39 bits per key. |
| `cap_chain` | `ValueCap.lean` | Theorem 3(d), for a ledger that is a multiset of values and any history of transactions that spend live notes, each with j ≥ 1. The step is `cap_step`, and the bound is reached by minting (`cap_chain_tight`) and by a split (`cap_chain_tight_split`). |

The bounds on batches and messages use the namespace `BarrierInequalities`, in `PivotBarriers.lean`.

| Theorem | What it says |
| --- | --- |
| `route` | For non-negative weights, the sum of the products over ordered pairs of distinct indices is at least the square of the total without a largest weight. This is the inequality in Step 3 of the proof of Theorem 5. |
| `pivot`, `pivot_exposure` | Lemma 7, and its case D = 4k. |
| `quarters` | Two inequalities in the proof of Theorem 6(a). If each attempt's exposure is at least 4k times its loss and the exposures sum to at most k, the losses sum to at most 1/4. If θ > 1/(4T) and every one of T attempts has exposure at least 4kθ, the exposures sum to more than k. |
