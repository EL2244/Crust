# Lean proofs for short, sorted Merkle trees

These files check the counting steps behind Theorems 1 and 5 of [Shorter Merkle paths by tolerating collisions and sorting](../../../notes/sets/short-digest-merkle-trees.md). For Theorem 1, the adversary is classical and adaptive, and the hash's answers are uniform over a finite type. The treatment of links and hits, the assembly of Theorem 1, and Theorems 2 to 4 are proved on that page only.

`SortedTreeBounds.lean` and `AdaptiveTailBound.lean` import `FiniteOracleProbability` from [recursion/keccak-layer-tower](../../recursion/keccak-layer-tower).

## SortedTreeBounds.lean

The names are in the namespace `SortedDigestTree`.

**Collisions enlarge the set only a little.** `reach_le` and `mass` are Lemma 2. From a cap of at most $n_0$ digests, at most $`n_d(1+\sum_{l\le d}C_l/n_l)`$ inputs can be reached at depth $d$, where $`n_l=n_02^l`$ and $C_l$ is the number of valid evaluations at level $l$ minus the number of their distinct digests. `path_mem` shows that every accepted path ends in the set that is counted.

**Finding collisions does not pay.** `moment_page` is the tail bound of Lemma 3 together with Case 0 of Theorem 1(b). It is stated for an abstract game with at most $2^{600}$ classes, which stand for pairs of salt and level. At each step a strategy either completes an evaluation in a class, with a fresh answer, or makes a challenge call, within a budget of $t=\tau 2^{128}$ calls, where $0<\tau\le 1$. Each challenge call is assumed to flip with probability at most $\eta e^{\theta Y}$, for the mass $Y$ at that time, and `flip_of_mass` is the inequality that leads to this from the hypothesis of part (b) for one tree: if $S\le n(1+Y)$, as in Lemma 2, then $\eta\max(1,S/n)^\theta\le\eta e^{\theta Y}$. In a class with $b$ zero bits and $\sigma$ digest bits, an evaluation costs at least one call, is valid with probability at most $2^{-b}$ and gives any one digest with probability at most $2^{-b-\sigma}$, and its cost times $2^b$, the page's $W$, is at most $2^{60}$. With the page's $X$, which must be at most 2.45 unless $\eta=0$, some call flips or $\theta Y$ reaches $y>0$ with probability at most

```math
(1+2^{-44})\eta t+\tau\frac{e^X-1}{e^y-1}+2^{-2000}.
```

`moment_page_flat` is the form for part (a), which Section G uses. Each challenge call flips with probability at most $\eta$, the first term is $\eta t$, and $X$ may exceed 2.45. `row1_part_a` is its instance at the first row of the table in Section G, with 256-bit salts and answers, $\theta=25$ and $X=10.01$. There a call flips or the mass reaches $Y_0=1/2$ with probability at most $\eta t+0.085\tau+2^{-2000}$, and $\eta=2^{-128.2}$ makes the first term at most $0.871\tau$ (`row1_two_terms`). The widths of that row meet $X\le 2.45$ at $\theta=6$, and `row1_part_b` is `moment_page` there, with $\theta Y_0=10.5$, so $Y_0=1.75$, and second term $\tau2^{-11}$. It shows that the game's conditions for part (b) can hold, and not that the row's proof system meets the hypothesis of part (b).

`moment_page` specializes `moment`, which follows from `potential_bound` and from `one_sub_mul_exp_sq_le_one`, which is Lemma 5. `upd_inv` shows that the game's collision counter is the $C_l$ above. By `win_two_evals`, `budget_needed` and `win_flip`, a constant hash loses the game, evaluations are charged, and a flip counts as a win. By `win_calls`, $n$ challenge calls that each flip with probability $p\le\eta$ are allowed and win with probability $1-(1-p)^n$.

## AdaptiveTailBound.lean

`FiniteOracles.Run.ge_le` and `FiniteOracles.Run.ge_le'` give the tail bound used in Case 1. If each of $t$ adaptive calls flips with conditional probability at most $p$, then at least $m\ge 1$ of them flip with probability at most $\binom{t}{m}p^m\le(etp/m)^m$. For $p=1$ the probability can be 1 (`FiniteOracles.Run.ge_all`).

## WeightedCut.lean

Theorem 5 is a lower bound on the digests that a verifier reads. This file proves its combinatorics, in the namespace `WeightedCut`. The model is a finite graph of calls and symbols, with an edge from each call to each of its inputs. A `Good` pair is the page's cut: the calls that a cheater invents and the calls that it computes. In `weighted_pigeon` and `floor_mean`, every set that the verifier evaluates contains the page's starting set $R_0$ of calls, which Lean names `Y`, and no symbol. The page's $\phi$ and $\partial$ are `f` and `N`, and the comment on `floor_mean` writes $m$ and $z$ for $D$ and $q$.

| Lemma | What it shows |
|-|-|
| `sampler` | The claim in the proof. Let weights be nonnegative, and at least 1 on calls. From a state $(X,Y,\lambda)$, with $X$ and $Y$ disjoint sets of calls and $\lambda\le\phi(A)$ for every $A\supseteq Y$ that avoids $X$ and the symbols, there is a distribution on cuts such that, for every $R\supseteq Y$ that avoids $X$ and the symbols, the mean of $2^{-(\text{weight above the cut})}$, counted on cuts whose invented calls miss $R$, is at least $2^{-(2\phi(R)-\lambda)}$. |
| `weighted_pigeon` | The first bound, for one cut. If weights are nonnegative, calls weigh at least 1, and the mean of $2^{-2(\text{weight read})}$ exceeds $2^{-G}$, then some cut has weight at most $G$ above it, and its invented calls go unevaluated with probability at least the difference. |
| `floor_mean` | The second bound. Let $K>0$ and $s\ge0$, and let symbols have nonnegative lengths. If every cut with length at most $K$ above it has its invented calls unevaluated with probability at most $2^{-s}$, then $(s-1)/2\le\mathbb{E}D+s\,\mathbb{E}q/K$, where the evaluated set reads $D$ digests and symbols of total length $q$. |
| `rebuild_adaptive` | In an acyclic graph, the symbols that are not above a cut can be chosen again in order, and the calls recomputed. The cut and the symbols above it keep their values, and only invented calls can be wrong. |

`flat_std` proves the hypothesis of `floor_mean` at $s=108$ and $K=2^{15}$, for a root over $2^{19}$ leaves of which the verifier opens 30, so the hypothesis can be met. `flat_floor` is the resulting bound. That verifier reads far more digests than the bound asks.

The random oracle and the theorem's hypothesis of freeness are not modeled.
