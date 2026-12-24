# Lean proofs for canonical set digests

These files prove two algebraic results of [the page on canonical set digests](../../../notes/sets/canonical-set-digests.md): Theorem 8 and Proposition 5(e). The page's games, probabilities and figures are not formalized.

## A blind digest is constant on the cosets of a lattice

`BlindDigestQuotient.lean` proves Theorem 8. A multiset on m elements is a map `Fin m → ℕ`. The hypothesis `Canon.Blind` is the page's: up to the capacity n, the digest of u + w is a function of w and of the state of u. The lattice is spanned by the differences of pairs in the box {0..b}^m that have equal size and equal state.

- `Canon.sSteinitz_full` shows that the digest is constant on each coset of the lattice, among multisets of size at most n whose coordinates are all at least m·b.
- `Canon.slice_cosets` shows that the vectors of one size in the box meet at most as many cosets as there are states.
- `Canon.blind_instance` is an additive digest of 256 bits and a size, on 265 elements. It is blind, and two sets of one size share a state, so it has a nonzero period already for b = 1.

The proof walks from one multiset to the other in steps that keep the digest (`Canon.walk`). The steps are ordered so that the walk stays near a straight line, by the Steinitz lemma in the form of [Grinberg and Sevastyanov](https://doi.org/10.1007/bf01086559), which the file also proves (`Canon.steinitz`).

## Explicit defects let a name drift

`DefectUnionSlack.lean` proves Proposition 5(e). Names lie in an abelian group. A derivation, `Slack.Der`, starts from honestly named singletons and counts the records that it uses as unions or as quotients. Honest unions are accepted (`Slack.Complete`).

- `Slack.shift` is the double-and-add step: 2(r+1)k records move the name of a singleton by ∑ c_j(e_j − e_0), for any coefficients below 2^k.
- `Slack.rename` is the proposition. Let n ≥ 2, let e_0, …, e_r be accepted defects, and let y(S) be the sum of D({i}) − e_0 over the elements i of S. If S and S' have the same size, between 1 and n, and y(S') − y(S) = ∑ c_j(e_j − e_0) with every c_j below 2^k, then at most n + 2(r+1)k records give S the name D(S').
- `Slack.rename_instance` meets the hypotheses with names modulo 5, for two sets with different names and two defects that both occur in honest unions. With an additive digest and the single defect 0, every derived name is the honest one (`Slack.der_exact`).
