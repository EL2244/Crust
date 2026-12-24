# Counting arguments for mergeable digests and addable commitments

`SubsetDigestCollisions.lean` proves the counting steps in parts (a) and (c) of Theorem 1 of [the lower bounds for mergeable digests and addable commitments](../../../notes/sets/mergeable-digest-barriers.md). Each statement is about an arbitrary map to $s$-bit strings, and two subsets *collide* if they get the same string. The theorems are in the namespace `SubsetDigestCores`.

- `capped_collision` is the first case of part (a). With $Q$ indices and $`2^s<\binom{Q}{M}`$, two distinct $M$-subsets collide.
- `small_collision` is the second case. With $Q>s\ge 1$ indices, two distinct nonempty subsets collide. `collision_257` is the instance with 257 indices and 256 bits.
- `indep_proper` is the count in part (c). Each index carries a string, and the map reads the multiset of strings of an $M$-subset. Suppose that the first $M$ strings are distinct and that $`2^s<\binom{m}{M}`$. Then all but at most $m-1$ indices lie in the symmetric difference of some two colliding $M$-subsets, each with distinct strings.

These are finite counts. Part (b), the oracle, the attackers and their queries are treated in the written proof.
