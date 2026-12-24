# Rules in memory: what stays of a count for each signer set

This page asks how much of the gain of [a count for each signer set](../glaze-set-counts.md) in Glaze survives when signers keep no record on disk that never rolls back. With the count, Glaze's test covers less of the key where few honest parties sign. Throughout, the key is short-lived and is used for $`Q_p = 2^{44}`$ attempts of each party, counted as in [the sized rows](../glaze-sized.md#1-what-changes).

Suppose every set of $`T`$ may keep signing alone at roughly the mean number of attempts for a release, with no clock and with processes started at will. Then the gain is lost entirely. If sets merely take even turns, the shortest keys save an estimated 23 to 28% of their bytes, because $`2^{44}`$ attempts still provide $`2^{18}`$ releases to each set. A set retains this share only under a bound on starts or under a clock with an end date. We examine three rules that aim at it; each requires more than $`T`$ live parties, a long warm-up or an end date. That leaves a key on changed terms, namely marks in memory under such a bound or clock. If the conjecture of section 4 holds, and extends to copies for sets of more than three parties, they keep this share at $`2^{44}`$ attempts, and more of it below that.<sup>[estimated](../../code/calc/variants/memory_rules_doors.py)</sup> For comparison, [one more signer than <i>T</i>](../../ideas/test-hidden/glaze-more-signers.md) cuts the attempts steeply in large groups without any rule.

Below, SC denotes the file on counts, G [the key on small groups](../glaze-group-keys.md) and J [the joined form](../glaze-joined.md). We set $`m = N - T + 1`$, which equals 9 at 17 of 25. [The bounds](../../code/calc/variants/memory_rules.py), [the prices](../../code/calc/variants/memory_rules_prices.py) and [those of section 4](../../code/calc/variants/memory_rules_doors.py) are computed by scripts, and the results are collected in Table 1.

| Result | Class | At 17 of 25 | It binds |
|-|-|-|-|
| Theorem 1 | all linear Gaussian sharings, under looks on all sets of each level | a factor of 2.21 with no count, 2.06 at $`r_S = 1.4`$ and 0.95 at 360 | designs whose key must keep its width in the view of a curious coalition |
| Theorem 2 | the keys of section 2 of G | the values that the search of SC found, within 2% | proofs under the budget (2′) of SC |
| Corollary 4 | rules in memory with a lone right at $`D = 119`$ (270 on groups) | the factor falls by under $`10^{-5}`$, or $`10^{-2}`$ on groups of three or more | as the two theorems |
| Corollary 5 | any rule, on disk or not, under which all sets take even turns | with attempts spread too, 2.21 falls to 1.97 and 2.07 in the two parts at best (at $`D = 77`$), and on seeds 548 kB to 410, on one block at a time | the same; these figures read an estimated row |
| Section 3 | the counted rows with their marks dropped | the key after $`2^{31.4}`$ to $`2^{35.4}`$ attempts of each party | these designs (an attack, by a sketch) |

**Table 1.** All attackers follow the protocol. The *factor* is the variance of a rest over the variance that the key keeps, and prices are for ML-DSA-65's verifier.



## 1. Looks and the shortest sharing

Take [the model of Theorem B1](../rime-variants.md#91-the-shortest-linear-sharing), with its views, values $`x_{S,i}`$, $`n_U`$, $`P_j`$ and $`d_j`$, but drop the demand on the sum. The *miss* of a set $`S`$ is $`\mathsf{d}_S = s - \sum_{i \in S}x_{S,i}`$. A *look* shows $`\mathsf{d}_S`$ plus a fresh normal noise. The looks of a coalition $`U`$ on $`S`$ add up to one look, whose noise has the precision $`\pi_{S,U}`$. The key *keeps* $`\rho`$ if its deviation is at least $`\rho`$ given the view and all looks of each $`U`$. The *level* of $`S`$ is $`t = \lvert S \setminus U\rvert`$, and a level holds $`N_t`$ sets, as in SC.

A release of Glaze is such a look. It shows $`c\,\mathsf{d}_S`$ under the sum of $`t`$ honest nonces (Lemma 1 of SC is the case of G), so $`n`$ releases give $`\pi = n\tau/t\sigma^2`$ on a polynomial of nonce variance $`\sigma^2`$. On the second part a coalition sees cells only, so there $`\sigma^2`$ holds the variance $`4092^2/12`$ of a cell too. We read this at a root where $`\lvert c(\zeta)\rvert^2`$ has a mean of $`\tau`$ or more. One exists for all levels if the distribution of a released challenge does not read the set, since the mean over the roots is $`\tau`$.

Fix $`i \in S`$. Let $`\mathbf{b}_t`$ have the entry $`1/t`$ at the sets $`U \not\ni i`$ with $`\lvert S \setminus U\rvert = t`$, and 0 elsewhere. A *certificate* is a vector $`\mathbf{y} = \sum_j\sqrt{d_j/n_U}\,\mathbf{u}_j`$, with $`\mathbf{u}_j`$ of length at most 1 in the range of $`P_j`$. Put $`g_t = \langle\mathbf{y}, \mathbf{b}_t\rangle`$ and $`A = \sum_tg_t`$.

**Theorem 1.** Let $`\pi_t \gt 0`$ be the harmonic mean of the $`\pi_{S,U}`$ on level $`t`$, or less, and put $`\Lambda_t = \rho^2N_t\pi_t`$. If the key keeps $`\rho`$, then for each certificate with $`A \ge 0`$ the mean of $`\mathrm{Var}(x_{S,i})`$ over all pairs is at least

```math
\rho^2\Big(A^2 - \sum_tg_t^2/\Lambda_t\Big).
```

The certificate with $`\mathbf{u}_j`$ along $`P_j\mathbf{a}`$ has $`A^2 = \mathcal{F}(T, N)`$.<sup>[Lean](../../lean/LowerBounds/Looks/Statement.lean)</sup>

*Proof.* Put $`\rho = 1`$, and give each pair $`(S, U)`$ a noise $`\eta_{S,U}`$ of its own. Let $`\phi_U`$ be the part of $`s`$ that is orthogonal to the view and the looks of $`U`$, over its squared norm. Then $`\langle s, \phi_U\rangle = 1`$ and $`\lVert\phi_U\rVert \le 1`$. Split it into $`\psi_U`$ among the secrets and $`\xi_U`$ among the noises, and put $`\epsilon_{S,U} = \langle\mathsf{d}_S, \psi_U\rangle`$. Since $`\phi_U`$ is orthogonal to $`\mathsf{d}_S + \eta_{S,U}`$, we have $`\langle\eta_{S,U}, \xi_U\rangle = -\epsilon_{S,U}`$. Bessel's inequality gives $`\lVert\psi_U\rVert^2 \le 1 - \sum_S\pi_{S,U}\epsilon_{S,U}^2`$.

The products $`p_{S,i}(U) = \langle x_{S,i}, \psi_U\rangle`$ vanish for $`i \in U`$ and sum to $`1 - \epsilon_{S,U}`$ over $`S \setminus U`$. Average over all permutations of the parties, as in Theorem B1, with the Gram matrix of the $`\psi_U`$. The mean of $`p`$ is $`\mathbf{v} = \sum_t(1 - e_t)\mathbf{b}_t`$, where $`e_t`$ is the mean of $`\epsilon_{S,U}`$ on level $`t`$. By the Cauchy-Schwarz inequality on each level the mean matrix has a trace of at most $`n_U(1 - u^2)`$, for $`u^2 = \sum_t\Lambda_te_t^2 \lt 1`$. So the mean variance is at least $`(\sum_j\sqrt{d_j/n_U}\lVert P_j\mathbf{v}\rVert)^2/(1 - u^2)`$, and the sum is at least $`\langle\mathbf{y}, \mathbf{v}\rangle = A - \sum_tg_te_t`$.

Put $`\gamma^2 = \sum_tg_t^2/\Lambda_t`$, and let $`\gamma \le A`$, since else nothing is claimed. The Cauchy-Schwarz inequality gives $`\sum_tg_te_t \le \gamma u`$. Last, $`(A - \gamma u)^2 - (A^2 - \gamma^2)(1 - u^2) = (\gamma - Au)^2 \ge 0`$. $`\square`$

On a key of section 2 of G let $`n_{z,j}`$ count the copies at the place $`(z, j)`$ in one rest of $`T`$ signers. The places are those of G: $`j = 1`$, and $`j \ge 2`$ only for $`z \le \min(h, 3)`$. Let $`\mathbf{c}_{z,j}`$ have the entries $`t\kappa_z\binom{t-1}{j-1}\binom{m-t}{z-j}`$, and put $`\mathsf{G}_z = \sum_j\mathbf{c}_{z,j}\mathbf{c}_{z,j}^\top/n_{z,j}\binom{m}{z}\omega_z`$.

**Theorem 2.** Take any variances $`\alpha_z`$ and real weights $`\gamma_{z,j}`$ with $`\sum_z\binom{m}{z}\omega_z/\alpha_z + \sum_t\Lambda_te_t^2 \le 1`$, for $`e_t = 1 - t\,p(t)`$. Then the bound of Theorem 1 holds for the variance of a rest, with any vector $`\mathbf{g}`$ that has $`A \ge 0`$ and $`\mathbf{g}^\top\mathsf{G}_z\mathbf{g} \le 1`$ for all $`z`$.<sup>[Lean](../../lean/LowerBounds/Looks/Statement.lean)</sup>

*Proof.* Put $`W_z^2 = \binom{m}{z}\omega_z\sum_jn_{z,j}\gamma_{z,j}^2`$. Since $`1 - e_t = \sum\gamma_{z,j}\mathbf{c}_{z,j}(t)`$, the Cauchy-Schwarz inequality gives $`A - \sum_tg_te_t \le \sum_zW_z`$. The variance over $`\rho^2`$ is $`\sum_z\alpha_zW_z^2/\binom{m}{z}\omega_z \ge (\sum_zW_z)^2/(1 - u^2)`$. End as above. $`\square`$

This premise follows from the budget (2′) of SC, with $`\Lambda_t = N_t/t\,r_S`$ for the count $`r_S`$ of SC. For a proof whose budget covers every release an attacker can see, the releases on a level enter through their total alone, however they are distributed over its sets.

| $`r_S`$ | no count | 1.4 | 23 | 360 | 1,440 |
|-|-|-|-|-|-|
| 13 of 19: all sharings | 2.046 | 1.866 | 1.189 | 0.547 | 0.255 |
| groups of 2; 3; 7 | 3.866; 2.937; 2.238 | 3.190; 2.480; 2.038 | 1.611; 1.305; 1.288 | 0.598 | 0.307 |
| 17 of 25: all sharings | 2.210 | 2.066 | 1.511 | 0.955 | 0.710 |
| groups of 2; 3; 9 | 4.864; 3.595; 2.397 | 4.189; 3.141; 2.241 | 2.526; 1.960; 1.635 | 1.302; 1.034; 1.032 | 0.822; 0.761; 0.761 |

**Table 2.** Lower values of the factor, rounded down, if each set has the count $`r_S = \sigma^2/n\tau\rho^2`$. Each comes from a certificate that is tested in rationals, and a choice of misses meets it within 0.1% in the program of its proof.<sup>[Lean](../../lean/LowerBounds/Looks/Statement.lean) for the lower values; [computed](../../code/calc/variants/memory_rules.py)</sup> Table 1 of SC keeps a hundredth of the budget aside and lies about 1 to 2% above these values, so within this class, at these sizes and counts, that search can be improved by no more than this. Other sharings on groups go up to 1.2% lower with no count (Table 1 of G), and under looks only Theorem 1 binds them.

## 2. What a rule in memory gives away

Take [the model of the file on copies](copies.md#1-worlds-that-do-not-hear-each-other) with its demands (N1), (N2) and (N4). A *rule in memory* adds two demands. No process reads the clock or counts its empty inputs, and each process of a party starts from one store, which is fixed with the key. J's count of pool starts enters only hashes beside fresh bytes, so it moves no distribution, and Lemma 3 holds with it. A *run* of $`S`$ has new processes for its members, which it may start again as often as it likes, and an honest coordinator, and nobody else speaks. The set has the *lone right* $`(n, a)`$ if a run gives $`n`$ releases within $`a`$ attempts of each member, but for a chance $`\delta`$.

**Lemma 3.** Let a list of runs be given, each of a set with its lone right. For each coalition $`U`$, an attacker that follows the protocol sees all their releases, but for $`\delta`$ times their number. It spends the starts, $`a`$ attempts and the approvals of a lone run at each honest member of each run.<sup>proof</sup>

*Proof.* Give each run a world. The coalition copies the states of its members by (N2), and (N4) gives new processes of the honest ones. No process reads the clock or a later write, so each world starts as a lone run does. Lemma 1 there gives each world its lone distribution. $`\square`$

**Corollary 4 (a lone right).** Let each set of $`T`$ have the lone right $`(n, Dn)`$ for all $`n \ge n_0`$. Put $`r = \sigma^2D/mQ_p\tau\rho^2`$, and let $`Q_p \ge \max(101, n_0 + 1)\,D\,tN_t`$ for all $`t`$. Then, but for $`\delta`$ times the number of runs, and on looks at the mean precision, Theorems 1 and 2 hold with $`\Lambda_t \ge 1/(1.01\,mrt^2)`$. So the factor is at least $`A^2 - 1.01\,mr\sum_tt^2g_t^2`$, and $`\lvert e_t\rvert/t \le (1.01\,mr)^{1/2}`$. This takes $`\binom{N-1}{T-1}`$ runs at each party for Theorem 1, and $`m(m + 1)/2`$ for Theorem 2.<sup>proof</sup>

*Proof.* Run each set of level $`t`$ once, for $`n_t = \lfloor Q_p/DtN_t\rfloor`$ releases. An honest party lies in $`tN_t/m`$ of these sets, so it spends $`Q_p/m`$ attempts on a level at most. For Theorem 2 lay the honest parties on a circle, take the $`m`$ windows of $`t`$ neighbours, and give each window the share $`1/m`$ of the releases of its level. $`\square`$

Consider ML-DSA-65 at 17 of 25 with the widths $`(5.14, 1.70)`$ and $`D = 119`$, 3% above the mean, for runs of at least 67,000 releases (29,000 at the $`D`$ of groups of three). Here $`r`$ is below $`6.1 \cdot 10^{-7}`$, and hence a miss $`e_t/t`$ is below 0.0024, compared with 0.6 for the counted rows at $`t = 1`$. The factor drops from 2.210 by less than $`10^{-5}`$, and by less than $`6 \cdot 10^{-5}`$ on groups of nine. With $`D = 270`$, the value for groups of three, the drop is less than $`6 \cdot 10^{-4}`$ on such groups and less than $`10^{-2}`$ on any larger groups.<sup>[computed](../../code/calc/variants/memory_rules_prices.py) on an estimated row</sup> A rule fixing a ratio of releases to attempts changes $`D`$ and nothing else. To reach $`r_S = 23`$ on the nine lone sets, such a rule must demand $`2^{30}`$ attempts per release.

**Corollary 5 (turns).** Take any rule, with marks or with none. If an honest schedule gives each set of $`T`$ its turn of $`n`$ releases, both theorems hold, on looks at the mean precision, at $`r_S = \sigma^2/n\tau\rho^2`$. If the key gives each party $`Q_p/D`$ releases in this way, then $`n = Q_p/D\binom{N-1}{T-1}`$.<sup>proof</sup>

*Proof.* A curious coalition that holds the coordinator sees each release of the schedule. $`\square`$

| Rule | attempts of a party | factors: first part; second | kB sent; received (rounds) |
|-|-|-|-|
| none, replicated pieces | $`2^{44}`$ | 2.40 | 548; 728 (6.9) |
| releases spread evenly over sets (a lower value; no rule of section 4 is shown to meet it) | $`2^{44}`$ | 2.12; 2.24 | 460; 700 (6.9) |
| attempts too | $`2^{44}`$ | 2.14; 2.26 | 410; 661 (6.7) |
| none, and attempts spread, on triples | $`2^{44}`$ | 3.63, and 2.68; 2.94 | 1,400; 1,113 (7.8), and 678; 755 (6.7) |
| the same at the values of Theorem 1 | $`2^{44}`$ | 2.21, and 1.97; 2.07 | 464; 719 (7.2), and 355; 630 (6.5) |

**Table 3.** The joined form at 17 of 25 on ML-DSA-65, at the widths $`(5.14, 1.70)`$, per party and later signature, one block at a time. [The checked row](../glaze-sized.md) binds blocks side by side, so only the ratios carry over. Rows with a rule use groups of nine unless stated otherwise, and copies for sets of any size. The figures are counts of a model, and no proof of security covers this class. They omit the ledger, lanes and slots, so they are low.<sup>[estimated](../../code/calc/variants/memory_rules_prices.py); the control on row 213 returns 2,250; 1,440 for [2,297; 1,385](../glaze-joined-quantum.md)</sup> With attempts spread too, the level of the test covers $`2^{44.6}`$ attempts over all sets in place of $`2^{47.2}`$. On groups of three, even turns halve the bytes, which remain above the first row. At the widths $`(7.2, 1.475)`$ the first three rows send 683, 552 and 491 kB.

## 3. The attack on counted rows with no marks

Assume the records of [the counted form](../glaze-counted.md) are dropped, or are held in memory while processes are started at will. The coalition runs sets at every level, treats every choice of its members identically, and averages $`c^\ast\bar{\mathbf{z}}`$ over the releases that share the same honest signers. The result is up to $`2^m - 1`$ noisy linear forms in the hidden copies. The best linear estimate built from them requires none of the offsets that the proof hands to the adversary. In [a toy](../../code/calc/variants/memory_rules_toy.py) at 3 of 5 with pair keys, scalar copies and ideal normal looks, the rounded estimate matches the key (32 integer coefficients) after 3,000 turns of all sets. This holds both with no marks and with marks in memory and starts at will. With marks on disk it does not. The toy executes the attack itself but does not reproduce any figure of Table 4. With a deviation of $`1/12`$, rounding recovers the polynomials of $`\mathbf{s}_2`$ outside the centred row, except with probability $`10^{-5}`$. These, together with $`\mathbf{t}`$, determine $`\mathbf{s}_1`$.

| Row | format; $`T`$ of $`N`$; $`h`$; form | the deviation is $`\rho/2`$ | it is $`1/12`$ | lives of all marks for this | left by lone sets alone |
|-|-|-|-|-|-|
| 171 | 65; 17 of 25; 3; early | $`2^{24.2}`$ | $`2^{34.2}`$ | $`2^{12.2}`$ | 0.45 |
| 173 | 65; 17 of 25; 3; late | $`2^{24.5}`$ | $`2^{35.4}`$ | $`2^{13.6}`$ | 0.38 |
| 174 | 65; 17 of 25; 2; early | $`2^{24.0}`$ | $`2^{34.6}`$ | $`2^{12.4}`$ | 0.43 |
| 176 | 65; 13 of 19; 2; early | $`2^{22.6}`$ | $`2^{32.1}`$ | $`2^{11.2}`$ | 0.40 |
| 181 | 87; 17 of 25; 3; early | $`2^{24.8}`$ | $`2^{31.4}`$ | $`2^{8.7}`$ | 0.48 |
| 182 | 87; 17 of 25; 3; late | $`2^{24.9}`$ | $`2^{32.1}`$ | $`2^{9.6}`$ | 0.45 |
| 185 | 87; 13 of 19; 2; early | $`2^{22.7}`$ | $`2^{29.8}`$ | $`2^{9.2}`$ | 0.38 |

**Table 4.** Attempts of each honest party needed for the second part of the key, at the best split over levels that a search found. The fifth column gives each set one pool for each life, and the last gives the share of $`\rho`$ that remains after $`2^{44}`$ attempts on sets with one honest signer.<sup>sketch; [estimated](../../code/calc/variants/memory_rules.py), on normal looks</sup> The attack therefore needs sets of several levels: on [the toy](../../code/calc/variants/memory_rules_toy.py) the three sets with one honest signer do not yield the key in 30,000 turns.

## 4. Where the bound stops

Corollary 4 needs a lone right at a small $`D`$, starts at will and no clock. The rules below give up one of these. All are sketches on the steps of the counted form, with its ledger and lanes and with no mark on disk. J's count of pool starts stays, or fresh bytes are the only guard against a repeated pool. A *blank* pool is tossed and takes no later step. So no block of it completes, and the game pays $`Z`$ only for pools that no honest member holds as blank. $`Q_p`$ and the terms that read tossed attempts still count it. Only the credits and the coin take blank pools.

- *Records in memory.* A process allots each set one pool over its lifetime. In [Lemma B1 (a)](../glaze-counted.md#4-the-rules), hold an honest member fixed; that member's processes each record the set once. We conjecture that [Theorem B there](../glaze-counted.md#5-counts-conditions-on-a-row-and-the-theorem) holds in the early form at $`n_{\rm P} = k`$ if a party's Loads, counted over all hosts, total at most $`k`$, no request triggers a Load, and no process is forked or restored. Dropping the last condition makes the statement false, because a copied pool answers twice. Until the next start a lone set stays spent, and the factor grows with $`k`$. Across the class of the counted form, with copies for sets of at most three parties, no choice of weights stays within the budget under $`r_S = 70`$.<sup>[computed](../../code/calc/variants/memory_rules_doors.py)</sup> In the model, $`r_S`$ lies in the range 81 to 91 at 16 starts, and it drops below 70.6, the smallest count that such copies allow, at 20 starts on groups of nine and at 24 on triples.<sup>[estimated](../../code/calc/variants/memory_rules_starts.py)</sup> At these numbers of starts and any larger ones, no row of this class exists. In that regime the rule must have copies for larger sets, a class to which no proof of security applies. Storing a count of these starts on disk would enforce $`k`$, and that count is again a record.
- *A clock, set by set,* takes the place of the bound on starts. A process makes a pool for a set only a span $`\Delta`$ after its start, after its last pool for this set and after a first date, and not past an end date. The distance of the two dates is the life. A fork or a restored image keeps its start time and forgets later pools, so both rules by a clock bar them as a duty, and run on one host. With one process at a time, and one clock for span and end that never goes back, a set has at most $`k = \text{life}/\Delta`$ pools, so the conjecture above applies at this $`k`$. A start then costs a wait of $`\Delta`$, which is 68, 4.3, 2.3 or 1.1 days at $`k`$ = 16, 256, 487 or 1,024 over three years. This is [an allowance by a clock](../rime-capped.md#1-the-protocol) for each set.
- *A credit for each set.* A process counts the attempts that it has opened since its start. It answers on $`S`$ only while its releases there, times $`D\binom{N-1}{T-1}`$, stay under this count. Sums over all processes give each set the even share, which saves 16%. This bounds the number of releases only. The coordinator picks the challenges and the pools, so (2′) is met only with the credit on tosses, which counts each pool as $`A_{\rm p}`$ attempts. So the credit on releases alone is open. Under it the first release after a start waits for $`2^{26}`$ attempts of blank pools, and a lone set pays this for each release. The credit on tosses spreads the attempts too, and a lone set pays the same in the mean. But its first release waits for one pool for each set, $`2^{32.5}`$ to $`2^{35}`$ attempts for pools of 8,190 to 49,112 attempts. From there on, if all sets take turns, it spreads releases and attempts as the row of Table 3 with attempts spread too.
- *A set named by a coin.* A list names $`L' \ge L \gt T`$ parties as live. For pools of $`A_{\rm p}`$ attempts each pays $`A_{\rm p}T/L'`$ from the attempts that it has opened, commits to a fresh secret and opens it. A hash of all secrets names $`T`$ of the list, and only this set gets a pool. A start costs one blank pool, and later draws cost more, since a credit has no drift. A listed party that does not open burns the price at all others. The coalition lists itself and $`L - T + 1`$ honest parties, so a lone set comes with chance $`1/\binom{L}{T}`$. This is the even share only at $`L = N`$, and only in the mean. On [the toy](../../code/calc/variants/memory_rules_toy.py) at 3 of 5 with lists of four, under all rules, the lone set has 0.33 of the pools of its honest member, where the even share is a sixth. Entries of other members are not signed, and the bound reads the own secret alone.
- *A schedule by a clock.* A public list names the sets that may make a pool in each period, and each set comes once in a *term*. This keeps the whole gain, and the key ends with the term. To serve with any $`f`$ parties down, the parties that the listed sets leave out must cover all sets of $`f`$, which takes 4, 13 and 54 listed sets or more for $`f`$ = 1, 2 and 3 ([Schönheim's bound](../../references.md#schonheim64), as [the tables of coverings](../../references.md#ljcr) apply it). Honest use takes one of them, and the coalition takes all.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take a description | version, rule | formed | a byte of its own and rows under numbers of their own; cd holds the rule |
| | first date, end, list of periods | tested | new fields of the description, so did holds them; (G0) asks that the dates lie at most $`k\Delta`$ apart, that the periods rise and lie in the term, and that no set stands twice |
| start, Load | the word to start | trusted | the host; no request starts a process, a process loads a key once, and the host makes no fork or image of a running process |
| | $`D`$, $`L`$, $`A_{\rm p}`$, $`\Delta`$, $`k`$ | formed | from the code, by the row; cd holds them |
| | credit, used counts, drawn sets, marks, times of pools | formed | zero or empty; no store, request or other process gives them; a drop of the key keeps them; each is kept under the name of (N1), and no step reads one of another name |
| | mutex, time of the start | trusted | rules by a clock: one mutex for each name; the mutex is taken at the start or never, the time is read under it, and a process with no mutex makes no pool |
| request | count of pool starts, 64 bytes | as the base | |
| toss | $`S`$ | picked | it rises, has $`T`$ members and holds the party; sid is new; the credit rises once, by the attempts of the own task, in one act with the first secret |
| | whether blank | free | free under the credits and the coin, and refused under the other rules; it stands in the task, so sid names it, and the pool keeps it |
| | clock | trusted | the own machine; never behind an earlier reading of any process of the party |
| | the right to $`S`$, unless blank | formed | marks: $`S`$ has none in this process, under the name that it loaded once; span: as above; credit on tosses: the pools of $`S`$ that are not blank, this one too, times $`A_{\rm p}\binom{N-1}{T-1}`$, stay under the count; coin: a draw of this process named $`S`$ and has not served, and the use spends it; schedule: $`S`$ is listed for this period, which lies in the term and is not that of the start, and $`S`$ has had no pool in it; test and use are one act |
| take a pool, Commit, steps 6 to 9 | sid | picked | a pool that is not blank; at step 9, credit: test and charge in one act, filed under the set of the pool |
| offer | the list of live parties | tested | it rises, lies below $`N`$, holds the party and has $`L`$ members or more; the credit covers the price, which is taken in this act; one draw is open at a time, and a new offer ends it with no credit back |
| | name | picked | one that this process has loaded; show and take read the name of the open draw |
| | 32 fresh bytes | trusted | as in section J7; the secret comes from the hedge on step and list |
| | secret, commitment | formed | a fresh secret; 64 bytes that hash a label of their own, $`g`$, the list, the party and the secret; they name no run, since the own secret enters the hash that names the set |
| show | commitments | tested | one for each member of the kept list, in its order, and no other; the own one stands; they are kept, and the secret shows once |
| take | secrets | tested | one for each member, in order, and no other; each opens its kept commitment; the set is formed from list, commitments and these bytes |
| coordinator | commitments, secrets | free | it holds no secret and forms list and set |

**Table 5.** The inputs of these rules, by [the rule on tables of inputs](../../specs/definitions.md). All other steps are read as in the counted form. Here (N1) is the rule on marks of SC in Table 5, and in section 2 the demand of the file on copies; (G0) is the test on a description in the counted form; and section J7 is section 7 of [the specification of J](../../specs/glaze-joined.md#7-signing). Toss is step 3. The use of the right takes the place of Mark there. It writes the mark, the time or the count, or spends the draw, and sets the flag, in one act with the first secret. Birth, trace, tag and lock of the marks fall away, and so do the tests on marks at start, request and the taking of a pool. The number $`n_{\rm P} = k`$ sizes the row, and no test of a pool reads it. A refusal changes nothing, but take ends the draw, whether it passes or not.

In the absence of an end date, these rules give a key of $`2^{44}`$ attempts a gain only where honest hosts rarely start processes and most sets take turns. Where processes start at will, none of them does. The credit on tosses needs $`2^{32.5}`$ to $`2^{35}`$ attempts per start and $`2^{26}`$ per release of a lone set. The credit on releases is open. The coin grants a lone set the even share only if all $`N`$ parties are listed, and even then only on average. The schedule has an end date. It does better than $`N - f`$ signers only where they serve a key with no end date, and under the same clock it loses to them.<sup>[estimated](../../code/calc/variants/memory_rules_doors.py)</sup> Records in memory and spans by a clock depend on the conjecture above, and the amount they retain shrinks as $`k`$ grows. For a key with no end date the worthwhile option is [more signers than the threshold](../../ideas/test-hidden/glaze-more-signers.md), because every additional signer removes the level with the fewest honest parties.

*Records on failed tests.* A credit cannot stand for the records of [the lasting engine key](coin-stores.md#4-checks-on-punctured-seeds-need-a-mark) either. By Proposition 6 there, 16 refusals in the life of a store leave $`2^{-79}`$ and 1,024 leave $`2^{-27}`$. If a refusal costs $`D'`$ attempts and a start brings no credit, $`Q_p/D'`$ refusals show. So 16 take $`D' = 2^{40}`$, which a process must earn before its first test.<sup>proof</sup>

## 5. What dropped rules give away

[A toy](../../code/calc/variants/memory_rules_toy.py) applies the attacks of Table 6 to the marks and to these rules at 3 of 5, in 52 runs on 43 rules. Every attack succeeds once the rule of its row is removed, and fails when all rules are in place. The toy uses pair keys with $`t\,p(t)`$ = 0.67, 1 and 1, two cheaters and a coordinator who lies.<sup>[measured, on a toy](../../code/calc/variants/memory_rules_toy.py)</sup> Pool, test and signing are modelled as ideal. A pool provides one look and uses up one charge.

| What showed | Rules, each dropped alone |
|-|-|
| the key, by the rounded estimate | marks on disk (in memory, with starts at will); the test of the mark |
| more pools than starts | the host starts; a process loads a key once; test and mark are one act |
| the lone set passed its share | zero at the start; credit under its name (the toy runs no second key, and adds what a pool under another name would earn); test, charge and filing of the credit; the rise is formed and comes once; the size of the list; a draw is earned; no credit comes back; a set was drawn; a draw serves once; take ends it; the set is formed; one commitment and one secret for each member; secrets open; a secret shows once; the own commitment |
| the same, in scored attempts | a blank pool takes no step; its flag is kept; the credit on tosses; a pool counts as $`A_{\rm p}`$ (in pools) |
| more pools than term or spans allow | each test of the two rules by a clock; their numbers from the code; the first date and the end; dates $`k`$ spans apart; no set twice; one process; the mutex at the start; a clock that never goes back |
| more attempts than the marks allow | blank pools only where they earn |
| a step that should not run | the test on $`S`$ |

**Table 6.** What each listed rule gives away when it alone is dropped. Each attack in the table fails under all rules. The averaging of section 3 is not among them: under all rules of the credit it still recovered the key after 3,000 turns of all sets, since the credit bounds a set's share and a share grows with the attempts. The attack on commitments lists several commitments for one cheater, and take finds a commitment among the kept ones. The toy has no play against three further rules of Table 5, so they are untested: that the list lies below $`N`$, that the task holds the flag, and that a drop keeps the marks.

## 6. Limits

- [Lean](../../lean/LowerBounds/Looks/Main.lean) contains Theorems 1 and 2 (for a rest before its rounding), the lower values of Table 2, [keys on groups](../../lean/LowerBounds/Looks/Witness/Tight.lean) within 0.001 of their cells as a witness, and the step from the printed $`r`$ to $`10^{-5}`$. Lean takes the looks as given, so Lemma 3 and the corollaries have paper proofs, which rely on Lemma 1 on copies; that lemma is in Lean.
- The prices in Table 3 are estimates scaled from a single run of the key check. None of their rows is checked or linked to a theorem.
- It is not shown that any sharing attains Theorem 1 under looks. A key keeping less than $`\rho`$ is not thereby broken.
- Weights are real numbers, the same at every coefficient, and releases are modelled as normal looks. The model excludes ring weights, tests that are nonlinear in a rest, and nonces with a jointly secret part.
- Because Theorem 1 bounds the mean over all pairs $`(S, i)`$, it says nothing about a key serving a short list of sets. It needs looks on all sets of a level. When there are fewer runs than sets, Theorem 2 is the only one that applies.

*Credit.* The model and the averaging come from Theorem B1, and the worlds come from the file on copies. The attack in which a coalition joins each honest signer in turn is due to [Kelsey, Lang and Lucks](../../references.md#kll22). The certificates use standard convex duality. The credit in memory is taken from [earned responses](../../ideas/test-split/rime-earned.md). Treating releases as normal hints follows [Kim et al.](../../references.md#klss23). The estimate of section 3 is least squares on integer samples, the method used by [Bootle et al.](../../references.md#bootle18).
