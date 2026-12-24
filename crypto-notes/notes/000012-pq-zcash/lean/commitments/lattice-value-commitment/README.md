# A lattice value commitment that adds

These files prove the lemmas of [the lattice value commitment](../../../notes/commitments/lattice-value-commitment.md), the steps of its theorems that involve no proof system, and the statistical bounds at its parameters. Names are in the namespace `LatticeCommitment`, except for those of `Basic.lean` and `ModuleUnits.lean`, which are in `FiniteLaw`. Poisson summation comes from [the Gaussian sums](../../shared/gaussian-sums/README.md).

## The model

The definitions follow Sections A and B of the page.

- **The key** (`Key.lean`). `Rq q` is $`\mathbb{Z}_q[Y]/(Y^{64}+1)`$, a `Key` is a matrix over it with $\kappa+1$ rows and $m/64$ columns, and `keyMap` is the map $K$. Results that use only additivity are stated for any additive map whose second block has four entries modulo $q$.
- **Limbs and relations** (`Limbs.lean`, `Balance.lean`). These define `val`, `Λ`, `lim`, `Open` and `Cl`. The ranges $N$, $X$ and $k_b$ of the relations are parameters. Balance holds for any ranges with (W) and $X\ge\beta$, and completeness is for the ranges of Section A.
- **Probability.** `prob` and `SD` are for finite types (`Key.lean`, `Basic.lean`). The limbs have infinite support, so statements about them use Mathlib's `PMF`. There `Near ε p q` says that no randomized test accepts $p$ with probability more than $\varepsilon$ above $q$. It is symmetric (`LatticeCommitment.Near.symm`), and on finite types, for $\varepsilon\ge 0$, it is `SD ≤ ε` (`near_iff_SD` in `Distance.lean`).
- **Random limbs** (`RandomLimbs.lean`). `D` and `P` are the distributions $D_w$ and $P_v$, and `IsSampler` describes a sampler by the law of its output.

Proofs, extractors, simulators, the PRF, running times and the relation $\mathsf{Act}$ are not modeled.

## Lemmas

| Page | Theorems | File |
|-|-|-|
| Lemma 1 | `carries`; `close_complete` for the truth of a close; `open_sum` for sums of honest openings; `tree_complete` for a whole bundle | `Limbs.lean`, `Balance.lean`, `Honest.lean` |
| Lemma 2 | `universal`, from `short_isUnit`; `universal_matrix` for a matrix over $`\mathbb{Z}_q`$ | `Key.lean`, `ModuleUnits.lean` |
| Lemma 3 | `leftover`; `eps1_mean`, `eps2_mean` and `eps_tail` for any universal family | `Leftover.lean` |
| Lemma 4 | `limbs_sum`, `limbs_tail`; `P_val` for the value of a sample | `RandomLimbs.lean` |
| Lemma 5 | `one_part`, `commitments_near_joint` | `Hiding.lean` |
| Lemma 6 | `guessing`, for $\omega$ in a finite set; `guess_outsider` and `guess_closer` for its two uses | `Leftover.lean` |
| Lemma 7 | `hedge_uniform`, `hedge_fresh` | `HedgedTape.lean` |

In Lemma 1, check (G) enters without its bound on $\mathrm{val}(X')$, which only keeps the sampler's input in range. In Lemma 7, strings are elements of finite abelian groups, keys and views come from finite sets, all tapes have one length, and the requests are a fixed function of the earlier answers.

## Steps of the theorems

**Balance.** A `Bundle` holds a witness for every leaf and close. It is `Valid` if $b$ is below $2^{63}$ in size, each witness satisfies its relation, and each level of the tree cuts its list into consecutive groups of at most $N$. For ranges with (W) and $X\ge\beta$, `balance` says that the values of a valid bundle add up to $b$ over the integers, or one of the vectors $\sum_ir_i-S$ computed from the witnesses is a nonzero vector in the kernel of $A$ with entries of size at most $N$. Conversely, take up to 4,096 honest leaves with values below $2^{55}$ in size and a sum below $2^{63}$, and any honest commitments to the totals of the groups. Then `tree_complete` gives valid closes on the verifier's tree, with every one of these vectors zero.

**Hiding.** A `Process` models the attacker and the rest of the game once proofs are simulated. Each round, it names the values of a part, each at most $2^{67}$ in size, and gets back the commitments and the part sum, up to $h$ commitments in all. These answers are lists of honest commitments with the sum of their openings (`mem_partLaw`), and honest commitments satisfy the relation that `balance` uses (`IsCom.opens`). For a sampler with error $\tau$, under the assumption of Lemma 4, `hiding_parts` bounds the distance between the real and the ideal outcomes by $h(\delta(K)+\tau)$. The ideal answer depends on the values only through their number and net. It is not efficient. `hiding_simulated` has the bound $h(\delta(K)+2\tau)$ for the efficient simulator, which commits honestly to the net and to zeros, when each net is at most $2^{67}$ in size. `same_net` compares two parts of equal size and net directly. When only commitments are returned, `hiding_no_show` gives $h\varepsilon_1(K)$ for limbs with any law, drawn independently of the $r_i$. That the net of a part stays hidden until the part is shown is the last step of the written proof.

**Atomicity.** A `Strategy` is an attacker of any running time that holds all the values $Kr_i$. It asks for sums of the $r_i$, one after another, and finally reports its parts and the data of one close. A run is `Legal` if each sum is one opened $r_i$ or the sum of a shown part, and the unopened commitments of each part are numbered consecutively. So parts, opened leaves and shown parts may all be chosen adaptively. For every key, `atomicity` says that a run is legal and its close is accepted and wins, while the vector $y$ fails to solve SIS, with probability at most $h(2^{L-m}+g)$. This covers one run. The reruns of an extractor that rewinds are treated on paper.

**Looped pads.** `Pads.pads_balance` is Proposition 1(a) given witnesses: for up to 4,096 leaves with values below $2^{55}$ in size, and $b$ below $2^{63}$ in size, the values add up to $b$, or two of the witnesses open one commitment or link to different messages. An honest loop of up to 4,096 leaves, with values below $2^{55}$ in size and a sum below $2^{63}$ in size, meets its hypotheses (`Pads.pads_complete`). `Pads.pads_one_part` (in `PadsHiding.lean`) is the bound for one part in the proof of (b). With $u$ unopened leaves and $j$ inner links it is $(j+u)\varepsilon_c$, where $j=u$ for a loop and $j=u-1$ for an arc (`loop_cancels`, `arc_cancels`).

## Parameters

`Parameters.lean` proves that $q=67{,}694{,}954{,}581$ is prime (`q₀_prime`) and that (W) holds (`noWrap_smaller`, `noWrap_larger`, `noWrap_wide`). The binomial sums are bounded by exact integer sums that the kernel evaluates (`Binomial.lean`), which makes `Bounds.lean` the slowest file, with about 6 GB of memory.

| Bound | Smaller set | Larger set | Theorems |
|-|-|-|-|
| $\varepsilon_2$, on average over keys | $2^{-165}$ | $2^{-296}$ | `leftover_smaller`, `leftover_larger` |
| $\varepsilon_1$ and $\varepsilon_2$, for all but $2^{-63}$ of keys | $2^{-3000}$, $2^{-135}$ | $2^{-3000}$, $5\cdot 2^{-265}$ | the same |
| $\gamma$ | $27\cdot 2^{-139}$ | $157\cdot 2^{-268}$ | `γ_smaller`, `γ_larger` |
| $\tau_0$ | $2^{-1220}$ | $2^{-637}$ | `τ₀_smaller`, `τ₀_larger` |
| $g$ | $2^{-166}$ | $2^{-298}$ | `g_smaller`, `g_larger` |
| $\delta$, for all but $2^{-63}$ of keys | $2^{-133}$ | $2^{-260}$ | `δ_smaller`, `δ_larger` |

The three steps above are stated at these parameters by `balance_smaller`, `hiding_smaller` and `atomicity_smaller`, and by `balance_larger`, `hiding_larger` and `atomicity_larger`. `leftover_narrow` and `matrix_47` bound $\varepsilon_1$, the error when no part sum is shown, for the narrow set and for the 47-row commitment, and `pads_47` puts the second in the form that `Pads.pads_one_part` assumes. They can be found in `Parameters.lean`, `Bounds.lean` and `Totals.lean`.

## Instances and variants that fail

The hypotheses can be met. Both widths have samplers with error $\tau_0$ (`samplers`). These are laws, $P_v$ with oversized limbs replaced by digits, and not programs. Honest commitments exist for all values and random bits (`exists_com`), and so do the conditional laws of the ideal game (`exists_conditional`). `alice_smaller` compares the parts $(10,-7)$ and $(1000,-997)$. In `Instances.lean`, a process of two rounds whose second part depends on the first answer (`replying`) meets the hypotheses on hiding in the smaller set, with each bound at most $2^{-130}$ (`hiding_met`), and a loop of three padded leaves is valid (`Pads.loop_three`), also under toy links and commitments that show their messages and so bind perfectly (`Pads.binding_met`).

Other statements show that the definitions ask enough of the scheme and allow enough to the attacker.

- A toy key of one column has no SIS solution, and its valid bundles balance outright (`toyKey_balance`). Commitments and links that bind perfectly have no collision, and looped pads under them balance outright too (`Pads.not_collision`, `Pads.pads_balance_binding`).
- The verifier cuts ten leaves into seven and three (`groups_ten`).
- A process sees each answer whole, and its second request may be any function of the first answer (`Process.ofRule_two`). The same holds for the sums that a strategy asks for (`play_two`) and for requests to the hedged tape (`answers_two`).
- Whoever knows the $r_i$ makes any choice of at most $N$ inputs accepted with $y=0$ (`known_randomness`). After a legal run, such a choice counts against the bound as soon as it wins (`known_randomness_breaks`), and `wins_iff` lists the choices that win. `two_parts_legal` is a legal run with two parts.
- Under looped pads, the closer sees the commitments with all that opens them (`Pads.mem_padLaw`).

Every change below breaks a statement.

| Change | What fails | Theorem |
|-|-|-|
| Carries up to $2^{21}$, against (W) | A leaf of value 0 closes to the balance $q$ | `wide_carries_create_value` |
| $m=5{,}056$ | $\varepsilon_2\ge 1-2^{-1790}$ for every key | `narrow_eps2` |
| The zero key | One commitment is far from uniform | `zero_key_leaks` |
| Limbs $\mathrm{lim}(v)$ | The closer tells $(65535,1)$ from $(65536,0)$ | `fixed_limbs_leak` |
| $m=5{,}056$ | An unbounded closer splits a shown part of two, except with probability $2^{-1790}$ over the key and the $r_i$ | `narrow_splits` |
| A leaf is opened, or a part sum is shown | The leaf or the whole part can be closed afresh | `shown_part_moves` |
| No function $U$ | Tapes that differ only in $t$ give related randomness | `no_salt_mixing` |
| Links are not matched | A leaf of value 0 closes to any balance, with no second opening | `Pads.unmatched_links_create_value` |
| A link is its pad | The closer tells any two lists of values apart | `Pads.open_links_leak` |
