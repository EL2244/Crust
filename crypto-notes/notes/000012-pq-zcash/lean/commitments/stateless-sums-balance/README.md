# Stateless sums and balance among strangers

These files prove parts of the counting and algebra of [the three constructions](../../../notes/commitments/stateless-sums-balance.md), as the tables below list them. Constructions 2 and 3 are treated at the page's parameters, and Construction 1 through identities for one setup matrix, over any commutative ring. PRFs, Module-LWE, the KEM, quantum queries and the early and late proof systems are not modeled. Where a theorem needs what a proof system yields, such as the opening of a commitment, it takes that as given. A probability is a fraction of a finite set (`Counting.prob`), except in Lemma A1, which uses Mathlib's distributions.

## Sums and edges

| Statement | File | Theorems |
|-|-|-|
| Lemma A1, correctness | [EdgeSumCorrectness.lean](EdgeSumCorrectness.lean) | `EdgesGiveSums.correct` |
| Lemma A1, simulation, with uniform shares and a simulated edge | the same | `EdgesGiveSums.real_eq_ideal`, `left_right` |
| Lemma C1 | [PadSteps.lean](PadSteps.lean) | `LatticeEdgeLaws.rec_identity` |
| Theorem 1, identities of the first sweep | the same | `keySweep`, `keySweep_pad` |
| Theorem 1, identities of the second sweep | the same | `padSweep_pad`, `padSweep_sum`, `padSweep_xfree`, `pad_uniform` |

`real_eq_ideal` starts where the shares are uniform and the edge has been replaced by its simulator. A randomized adversary asks for any number of answers, in any contexts and in any order, and sees the exposed values of each. Every context has at least two members, and in both games a second request to the same member in the same context gets no reply. The theorem says that its view has the same distribution in the real game and in a game run by the simulator `sim`, which is given only the honest sum, at the last honest answer.

Four more statements show what the two games hide and reveal. In the first two, the inputs come from a table, and the adversary chooses who answers next from the replies so far. By `ideal_replies`, the replies in the ideal game depend on the inputs only through the honest sums, whichever simulator runs. Hence `left_right`: in the real game, two tables of inputs with equal honest sums give the replies one distribution. By `reveals`, the replies to all honest members of a context add up to the honest sum. Hence `sum_needed`: over any group with more than one element, a simulator that ignores the sum fails as soon as some context has an honest member.

The identities in `PadSteps.lean` hold over any commutative ring, for one setup matrix and before rounding. `pad_uniform` shows that the pad is uniform when the entries of $x$ generate the ring.

## One-message balance

[Ring256.lean](Ring256.lean) defines $R=\mathbb{Z}[X]/(X^{256}+1)$, the lengths `len` and `rms`, and the spectral norm as a bound at the roots of $X^{256}+1$. [BalanceParameters.lean](BalanceParameters.lean) defines the widths of D.2 and the radii of D.3 as real numbers. Its list `sets` holds the two parameter sets at $K=2$, 5 and 16, with the dimensions and moduli of D.5. Names without a prefix are in `OneMessageBalance`.

| Statement | File | Theorems |
|-|-|-|
| $N_g$ is prime and $R/g$ has $N_g$ elements; $q_1$ and $q_2$ are prime | [ValueMap.lean](ValueMap.lean) | `N_prime`, `q_prime` |
| Bound (F) | [Carrying.lean](Carrying.lean) | `bound_F` |
| Lemma D2(i) and (ii), for every prime $q\equiv 5\pmod 8$ above $16Y_1$ | [ShortVectorCount.lean](ShortVectorCount.lean) | `ShortVectorCount.card_box`, `ShortVectorCount.binds_prob` |
| Lemma D2(iii) | [ValueMap.lean](ValueMap.lean) | `diff_invertible`, for $\varphi$ and $q_1$; `ShortVectorCount.isUnit_red`, for any such $q$ |
| $\delta\le 2^{-149}$ | [ValueMap.lean](ValueMap.lean), [BalanceInstances.lean](BalanceInstances.lean) | `binds_sets`, `third_quantity` |
| Theorem 2(a), for classical queries and given the openings | [TwoAnswerOpening.lean](TwoAnswerOpening.lean) | `balance_core`, `balance` |

`balance_core` is the deterministic part. If both matrices bind on their sets and the verifier accepts a wrong total, then some party's input to $H_c$ has a single answerable challenge. `balance` adds uniform matrices and a uniform $H_c$. A deterministic adversary that makes $q$ classical queries passes a wrong total with probability at most $2\cdot 2^{-149}+(q+K)/|\mathcal{C}|$. It wins only with values of size at most $2^{51}$ to which the early commitments open, so the term $K\varepsilon_{ext}$ is outside the theorem, and so is the quantum bound. The bound on the search is `Counting.search`, in [OracleSearch.lean](OracleSearch.lean), where `one_query` shows that the queries have to be counted.

The verifier's tests are those of D.2, relaxed in three ways that only help the adversary. The noise terms may be any short lifts of their residues, rounding and canonical encodings are not required, and $\mathcal{C}$ is any nonempty set of ternary elements of weight $t_c$ that pass the spectral test. The bound is as good as $\mathcal{C}$ is large. `many_chal` exhibits 512 such elements in each set, and the size of the page's $\mathcal{C}$, $2^{132}$ or $2^{261}$, comes from sampling and is not proved.

The count used in the proof of Theorem 2(c) is `no_short_opening`. After multiplication by 1 or by a difference of challenges, a uniform commitment has a short opening with probability at most $2^{-150}$. The same file shows what the verifier accepts and that the game can be won.

- `answerable_printed` and `tested_printed` show that (V1) to (V3) accept all vectors within the bounds that [sets.py prints](../../../code/commitments/stateless-sums-balance/one-message-balance/sets.out). This tests the widths in Lean against that program.
- `integer_tests` shows that a vector passes one of the integer bounds that [the prototype prints](../../../code/commitments/stateless-sums-balance/one-message-balance/balance.out) exactly if it is within the matching bound of (V1) to (V3).
- `honest` builds an accepted close, with zero masks, for every roster of at most $K$ parties, all values in range and all challenges.
- `known_challenge` builds a wrong total that passes when one party knows its challenge in advance, and `guess` turns it into an adversary that makes no query and wins with probability at least $1/|\mathcal{C}|$.
- In each set, `core_met` and `balance_met` show that the hypotheses of `balance_core` and of `balance` hold together, and `honest_met` is an accepted close of the values 10 and $-7$.

`ShortVectorCount.not_binds` shows that the condition $`16Y_1<q`$ is needed.

The primes come with elliptic-curve certificates, which the kernel checks. [CurvePrimality.lean](CurvePrimality.lean) proves the checker sound (`prime_of_chain`) from Mathlib's group law and the bound $2p+1$ on the number of points. [tools/curves.gp](tools/curves.gp) writes the certificates to [PrimeData.lean](PrimeData.lean), which takes about a minute to compile. [NegacyclicNorm.lean](NegacyclicNorm.lean) bounds the norm of an element by its length, through Hadamard's inequality (`norm_sq_le_pb`).

## Two-flow balance

| Statement | File | Theorems |
|-|-|-|
| Lemma F2 | [XorPadBalance.lean](XorPadBalance.lean) | `TwoFlowBalance.binding`, `binding_matrix`, `no_opening` |
| Lemma F4 | [Adder.lean](Adder.lean) | `Adder.adder`, `degree_le`, `map_c` |
| Theorem 4(a), given values, pads and masks | [XorPadBalance.lean](XorPadBalance.lean) | `TwoFlowBalance.balance_core`, `balance` |
| The count that ends Theorem 4(b) | [XorPadHiding.lean](XorPadHiding.lean) | `TwoFlowHiding.simulate`, `simulate_silent` |

The theorems on Theorem 4 work over $\mathrm{GF}(2^{128})$ in any basis, with 64-bit pads and the ranges of A.3 and F.3. `TwoFlowBalance.balance_core` proves that a wrong total can pass only when some edge has a false $s$ and draws the single point $x$ where that edge's check holds. `TwoFlowBalance.balance` yields the term $Q2^{-128}$, for an adversary's classical queries plus one verifier query per edge. Its hypothesis is a map from labels to rosters, together with their values, pads and masks, that is fixed before the challenges are drawn. In `balance_any` the labels are the rosters themselves, so the adversary may pick any roster as it goes. Going from hashed labels to such a map is argued on the page itself, using Lemmas F1, F2 and F4.

`honest` shows that an honest close is accepted, and `largest` that rosters of $2^{12}$ parties reach both ends of the range. `known_challenge` is a wrong total that passes at a point known in advance, and by `guess` an adversary with no query wins with probability $2^{-128}$. By `TwoFlowBalance.range_needed`, an honest close would also pass with $2^{64}$ added to its total if $V$ were not checked for range.

`Adder.adder` evaluates the recursion of Lemma F4 at bits, `degree_le` bounds its degrees as polynomials, and `map_c` shows that the two agree under substitution. `too_many` shows a wrong sum that passes with more than $2^A$ words. The chain of adders for $k>d$ is not modeled.

For hiding, fix a label and any challenge function, and draw the honest pads and masks uniformly. A view holds every $(s,N',y)$, the honest padded values, and the pads and masks on edges with a corrupt end. The theorems take the views for all choices of the corrupt posts together, which covers any number of flows under the label. `simulate` shows that they are distributed as if one honest party held the honest sum and the others held zero. `simulate_silent` shows that without one honest member's padded value, the same member's in every flow, they are distributed as if all values were zero. Both follow from the bijection `view_bij`, which acts on each edge separately.

A view determines the honest sum (`sum_revealed`), so a simulator with another sum fails (`sum_needed`). It holds the pairs that corrupt members post (`posts_used`). If all parties are honest but use zero masks, then at the constant challenge 1 it determines every value (`mask_needed`).
