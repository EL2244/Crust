# The pole check

`PoleCheck.lean` proves the algebra and counting at the core of [the pole check](../../../notes/sets/pole-check.md). It works over any field, with distinct row points and with evaluation points that avoid every row. Below, $h'$ is the number of rows, and all names are in the namespace `Pole`.

- `false_pass_count` is the count in Theorem 2, for vector hints. Take $q$ attempts, each chosen by a deterministic strategy after seeing the earlier answers. The secrets for which any hint that is not canonical passes number at most $q(2h'-1)$. It joins `pf_unique`, `lhs_pf` and `adaptive`.
- `pf_unique`: two different hints $(c,D)$ agree at fewer than $2h'$ points. `list_hint_unique` is the case of list hints, which agree at fewer than $h'$ points if their payloads lie in $[T,2T)$, where $T>0$ and $2T$ is at most the field's characteristic if that is positive. Together they are Lemma 5(d), and they rest on the root count `roots_lt`.
- `lhs_pf`: the left side of the test equals the partial fractions that the holder computes, for any natural numbers in the cells (Lemma 5(b) and (c), with $D$ read in the field). It rests on the identity for one pair, `pair`.
- `adaptive`: if good attempts always pass, and each bad one passes for at most $B$ secrets, then the secrets for which any bad one among $q$ adaptive attempts passes number at most $qB$. For $B=1$ the bound is reached (`adaptive_tight`).
- `decode_mod`: under the wrap condition $`2n(2T-1)<p`$, a sum of at most $2n$ payloads in $[T,2T)$, read modulo $p$, is 0 exactly when it has no term, and lies in $[T,2T)$ exactly when it has one (Lemma 2, given the bound on the number of terms). `decode` is the statement over the integers.
- `prime_p`, `wrap_params`, `wrap_max` and `rows_inj` check the parameters of Section 9: $p=2^{61}-1$ is prime, the wrap condition holds in all four columns, and the rows are distinct modulo $p$.

Four more theorems concern the counting variant of Theorem 8, whose hint is the vector $c$ alone.

- `cp_complete`: if no probed cell is occupied, the canonical vector passes at every point.
- `cp_sound`: let each row be probed at most $A$ times and each cell hold at most $B$ values, with $AB$ below the field's characteristic if that is positive. If a probed cell is occupied, or $c$ is not canonical, the test passes at fewer than $2h'$ points.
- `cp_adaptive`: the count over $q$ adaptive tests, $q(2h'-1)$, when every test meets the bounds of `cp_sound`.
- `wrap`: the bound on $AB$ is needed. In a table with one cell, which holds as many values as the characteristic, $c=0$ passes at every point.

Lean leaves aside the choice of extension field, the block rules and the hash trees; the page deals with them.
