# Lean for generational nullifiers

These files model the ledger of [Generational nullifiers](../../../notes/sets/generational-nullifiers.md), and prove that it has no double spend and stays in balance. They say *lane* for an account.

The model is one chain, with each segment's witness given, so it has no probabilities, extraction or reorganizations. Hashes are arbitrary functions. As in section 5 of the page, a set of hash calls (`made`) holds the calls of the witnesses and of honest wallets, and the theorems assume that it has no collision. The commitment tree, the claim map and the tables are sets, a segment reads the true schedule at its anchor, and values are unbounded integers. Of rule R3 the model keeps $k\ge fl$ and $c\ge A_k$, so it has no lottery, and the burn is any amount within the signed limit.

| On the page | In Lean | What is proved |
|-|-|-|
| Theorem 1 | `Generational.no_double_spend`, from `fresh` | No instance is consumed twice, on any nested schedule. The model has floors, two slots per lower class, the restricted lookup of C3, and tables built from retained entries. The nullifier, label and key functions may collide. |
| Theorem 2 | `Generational.ledger_gn` | An opened account has one live state, no note is claimed twice, and the pool balances and is non-negative. |
| Theorem 2(1) | `SpendAuthority.nf_unique` | A pair of identifier and counter names at most one segment, and no nullifier is filed twice. |
| Theorem 3(1) | `SpendAuthority.auth`, `auth_effect` | Every segment of an honest account opens the account's keys for its counter, was signed for that counter, writes the account's next keys, and has the outputs and value balance of the signed effecting data. Unforgeability is a hypothesis. |
| A step in Theorem 3(3) | `SpendAuthority.floor_le` | The floor of a live state in the tree is at most $J(H)$, where $H$ bounds the anchors so far and $J$ is any monotone bound in rule R8. |
| A step in Theorem 4(2) | `Generational.lane_forced_count` | The counting step for one account, on sequences of heights. That an account's segments give such a sequence is proved on paper. |
| A step in Theorem 5 | `SpendAuthority.succ_det` | Among segments acceptable on one ledger state, the new state fixes the context, the effecting data, the consumed instance and the list of claims. |
| Theorem 7 | `AggregateRetention.young_held_bound` | The bound with $2K+1$, per unit of traffic, for finitely many secrets. Lean takes drop times to be finite, and the time $T-w+y$ stands in for that of a store that is never dropped. |
| Lemma 2 | `Runs.gap_sound`, `Runs.gap_complete` | A value strictly between the ends of a sorted list has a gap exactly when it is absent. |
| Lemma 3 | `Merkle.path_update`, `Merkle.root_inj`, `Merkle.gap_witness` | In a binary tree, paths and roots bind their leaves, and a gap witness under a table's root excludes its key. The ternary trees of the circuit are covered on paper only. |
| Steps in Lemma 6 and Theorem 8 | `Runs.grand_product`, `Runs.chunk_prod`, `Runs.run_table_sound` | Different multisets of at most $N$ keys have equal products at no more than $N$ points, and products multiply across chunks. A table streamed in sorted chunks, with the right multiset of keys, has no gap at any of them. |
| Rule C2 | `AggregateRetention.cover`, `keep_spec` | If a tree of merged statements was built from valid ones, then every statement that a block opens under its root is valid. Opening fewer of them leaves the root unchanged. |

`SpendAuthority.Full` is the whole ledger, with the rules on nullifiers and those on signatures. `GenerationalTrace.reach` is a chain of it at the parameters of section 11, on 256-bit digests with a toy compressing hash. An honest account opens in class 0, and later spends in class 1 with a lookup in each of two tables.

`AggregateRetention.cover_instance` meets the hypotheses of `cover` under a one-byte hash, and with a collision a statement that is not valid opens (`collision_opens`).

`GenerationalTrace.rule_needed` drops one check at a time: the test $c\ge A_k$, the second table slot, the limit on an anchor's age and the lookup of C3. Each time, a ledger that is reachable at the same parameters accepts a segment that consumes an instance a second time. `valid_iff` shows that each weaker test lacks only its one check.
