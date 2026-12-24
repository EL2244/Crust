# Lean proofs for routed nullifiers

These files prove the core of the double-spend theorem of [routed nullifiers](../../../notes/sets/routed-nullifiers.md), and several of its lemmas. Numbers of results refer to that page.

## No double spend

`ExclusionSafety.lean` models consensus as an executable rule on one chain that starts at genesis. A spend names its anchor, its filing epoch and its target, and C1 has its general form. Proofs, inclusion in the note tree and tiles are ideal: a note is its leaf, a checkpoint is a record of an earlier slot, and an admitted tile holds the key of every entry filed in its interval. Identifiers, labels and tile keys are arbitrary functions, so they may collide. The names below are in the namespace `ExclusionSafety`.

`no_double_spend` says that no accepted sequence of events spends a note twice, and `spent_subperm` that only created notes are spent. Both assume the facts in `Good`:

- the epoch of a height and the frontier are monotone;
- the key that a tile takes from a note's entry is the note's tile key;
- two entries of one note conflict if each is filed at or after the other's era term, $Q\,\mathrm{era}(e)-B$.

`Era.good` proves these facts for era identifiers with bridges, provided that $`0<Q`$, $B\le Q$, the frontier is monotone, and every inner node of an epoch lies in that epoch's era. The result is `era_no_double_spend`, the three steps of Theorem 1. On the way, `cover_sem` (Lemma 7) and `excl` say what a slot's lookups establish. `basic_form` is Lemma 3, `era_open_iff` matches the model's test for an open epoch with the page's, and `era_f_eq` is the last step of Lemma 2(g).

`DefaultSchedule.lean` puts in the binomial schedule with its unit nodes, for any $w_0\ge 1$ and $k_0$, any $B\le Q$ and any monotone frontier (`scheduled_no_double_spend`). The default parameters meet `Good` (`Default.good`), and the kernel evaluates chains at those parameters.

| Theorem in `Default` | What the chain shows |
|-|-|
| `old_note_spent` | A note born in epoch 1 is spent in epoch 378 with seven lookups |
| `general_form` | A spend from a checkpoint, and a spend outside the basic form of C1 |
| `refused` | Second spends are stopped by an era tile, an inner tile and the window, and a tile that omits a key is not admitted |
| `bridge_needed`, `era_term_needed`, `monotone_needed` | A double spend passes if entries carry no bridges while C1 keeps its era term at $B=3$, if C1 has no era term and the frontier lags, or if the frontier falls back |

## Honest spends and queries

`no_block` and `no_block_ckpt` take a run of admitted tiles that hold exactly the filed keys and leave no gap from the source's epoch to the target, and a source and timing that the rules accept. An honest spend or checkpoint over that run is then accepted, unless a filed entry matches the note's key in a tile that is read or, for a spend, an entry in the window conflicts with its own. `era_no_conf` gives conditions under which two entries do not conflict. `young_no_lookup` says that a note at or past the target needs no lookup, and `unit_from_window` that a closed epoch still in the window has a unit tile that can be computed from it.

`era_queried_not_published` is the timing argument of Lemma 10(a) on one chain: a node that had closed when it was queried is not among the points that a later entry shows, even as a bridge. `pub_congr` checks that list of points, by showing that an entry is a function of the note's values at them. Neither says that those values look random.

## The other files

| File | Theorems | What they show |
|-|-|-|
| `BinomialSchedule.lean` | `RoutedTileTables.binomial_attains`, `periodic` | The schedule spans $\binom{W+K}{K}$ epochs, and extends to eras, when tiles are ready at once |
| | `slots_distinct`, `slot_fixed`, `rd_len`, `rd_tiles`, `closing`, `end_unique`, `wr_spec`, `ended_inside`, `inner_spec` | Lemma 1(a) to (d) and (f) |
| | `default_count` | At the default, an era has 126 epochs and 181 inner nodes |
| `SortedLeafTables.lean` | `RoutedTileTables.nm_sound`, `nm_complete` | Lemma 5, without hashing |
| | `canonical`, `grand_product` | The steps of Lemma 6 on sorted lists and polynomials |
| `TreePathBinding.lean` | `Path.false_path`, `complete` | Lemma 4 for a full tree and an injective packing of children, with the collision named, and that honest paths verify |
| `EntropyBarrierCount.lean` | `CollisionCounting.prod_hit`, `half`, `hybrid` | The counting steps of Theorem 6 |

The frontier rule C5, ports, input digests and the wallet rules are not modeled. Lemma 8, the blocking and privacy theorems, and the bounds on the error terms are proved on paper.
