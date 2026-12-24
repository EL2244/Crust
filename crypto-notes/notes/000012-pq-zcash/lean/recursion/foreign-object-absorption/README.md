# Lean: counting arguments behind lower bounds on digests and verifiers

`AbsorptionFloor/CountingBarriers.lean` holds two short finite arguments, which serve three pages. Neither models a distribution of oracles, so probabilities over hash answers lie outside the formal statements.

## Spot checks

These theorems give Lemma 3(a) of [Lower bounds on the hash calls needed to check an object against its digest](../../../notes/recursion/foreign-object-absorption.md), and the counting behind the single-layer case of Theorem 2 of [the page on stored vectors](../../../notes/short-proofs/stored-polynomial-oracle.md). A verifier draws a *view* from a fixed distribution, and each view touches at most $t$ positions of a finite set $X$.

- `Barrier.average`: if $t\le a\le|X|$, then some set of $a$ positions contains the whole view with probability at least $\binom{a}{t}/\binom{|X|}{t}$.
- `Barrier.view_read_pinned`: the data are a vector, and each position holds $m$ or fewer linear functionals of it. A view reads a set of functionals at the positions that it touches, and this set does not depend on the data. A set of functionals, the *pins*, is fixed as well. If $t\le a\le|X|$, and the number of pins plus $am$ falls short of the dimension, then there is a different vector that agrees with the data on every pin and, with at least the probability above, on everything the view reads. `Barrier.kernel` supplies the linear algebra.
- `Barrier.rate_cover` is Lemma 3(a). The positions are the $N$ nodes of a graph, and a run calls at most $e$ data nodes. If $e\le K\le N$, then some set of nodes has at most $K$ data nodes in its interior, and the run misses its boundary with probability at least $\binom{K}{e}/\binom{N}{e}$. `Barrier.interior_or_boundary` checks the definitions: the root and every child of the interior lie in the interior or on the boundary.

## Set digests that are updated without an oracle query

These theorems give the first case of Theorem 1(a) of [the lower bounds for mergeable digests](../../../notes/sets/mergeable-digest-barriers.md). They say how long such a digest must be to bind against an attacker with unlimited computation: it needs at least as many values as a collection $Q$ of elements has subsets of size $n$.

- `Barrier.table_attack`: suppose that the digest of an $n$-set depends on the oracle only through one value for each of its elements, and that there are fewer than $\binom{|Q|}{n}$ digests. Then some function of the table of these values on $Q$ gives two different $n$-sets with the same digest, for every oracle. The function comes from the pigeonhole principle (`Barrier.pigeon`), with no bound on the time to compute it.
- `Barrier.queryfree_attack`: for $n>0$, the same holds for a digest in which inserting an element combines the old digest with the element's own, without an oracle query. The table then holds the digests of single elements, which determine those of all nonempty sets of size up to $n$ (`Barrier.determined`).
