# Lean for batching with shared challenges

`PinnedDenominator.lean` checks the algebraic and counting steps of [Many wallets, one proof](../../../notes/recursion/shared-challenge-batch-proofs.md), for general fields and sizes. It does not model the protocol. The declarations are in the namespace `SharedChallengeCore`. In their names and comments, "pin" is the polynomial-multiplier test and a "client" is a wallet.

## Lemma 1, the common denominator

`common_denominator` is part (a), for a finite field $K$, a finite extension in the place of $F$, and any numbers of rows and wallets. Call the multipliers bad if some group passes the test on more than $k+2s$ points of $D$, while some scalar combination of the rows has no denominator of degree at most $s$ that serves all its wallets there. With $n$ wallets, the fraction of bad multipliers is at most $2^n\binom{|D|}{k+2s+1}|K|^{-(s+1)}$. `common_denominator_params` shows that this is at most $2^{-1048}$ at the parameters of Section G. `den_agreement` is part (b).

The three steps of the proof are `pin_probability`, `pin_denominator_over_extension` and `pin_agreement`. In the first two, `N` is the degree bound $k+s$.

## Steps of other results

| Theorem | Used in | What it says |
|-|-|-|
| `johnson`, `johnson_list` | Lemma 3(a) | The counting inequality for sets of one size with small intersections, and the bound $\ell$ on their number. `johnson_params` gives $\ell=59$ at the parameters of Section G |
| `ring_switch` | Lemma 4 | A weighted sum of the bits of one word $x$ is a linear combination of the powers $x^{2^j}$ |
| `strata` | Item 8 of Theorem 1 | If each of $G$ lists of $t$ nonnegative numbers has mean at most $\alpha$, then their products sum to at most $G\alpha^t$ |
| `row_mask` | Lemma 6(iii) | A polynomial of degree at most $2m$ that vanishes at $r$ is $(X-r)(A+X^mB)$ for exactly one pair $A,B$ of degree below $m$ |
| `causal_run` | Lemma 7 | A responder and a challenger that each use only what they have already seen have exactly one consistent transcript |
| `adaptive` | Lemma 7 | For a fixed number of messages and a deterministic challenger that uses only the messages it has already seen, two such responders with equal message distributions for every fixed challenge vector have equal distributions of transcripts |
