# Proofs that keep the level, on shared keys

This file proves versions of two lower bounds on proofs that are key-free or use hints about the key, Theorem 1 and Lemma 5 of [the file on a joint term](reject-term.md), for a key whose sharing does not change. There, both were stated for a freshly split key. Read that file and [the file on caps](reject-capped.md) before this one. If the passes must come from a simulation that does not hold the key, the file on a joint term limits how often a test can pass. In an actual group the signers each hold a fixed part of one long-term key, and a coalition of $`T - 1`$ parties sees a fixed subspace of it.

Section 1 gives a version of Theorem 1 of the file on a joint term for local tests at any $`T`$ of $`N`$. A signer's *rest* affects the bound through $`\kappa_{jb}`$, the ratio of the rest's length to its distance from the coalition's view. The ratio is at least 1, and making it larger can only reduce the rate. Corollary 2 narrows this to rests whose lengths agree on each block.

- In case (i) the coalitions' distances, like the lengths, agree on each block. The squared ratio is then at least $`\mathcal{F}(T, N)`$. As an example, take equal pieces at 17 of 25 and $`2^{24}`$ responses, at the reference widths and with hard pairs supplied by a rule that chooses widths. A search finds that a pass needs at least about 240 attempts.
- In case (ii) there is a hard pair common to all coalitions. Its bound, about 23 attempts in that setting, is weaker.

Section 2 proves Lemma 3, the analogue of Lemma 5 of the same file for testers that keep shares across attempts. One of its conditions is that the sharing in each attempt be blind at a degree no lower than the number of corrupt testers. In both settings of Table 1, with 17 testers of whom 8 are corrupt, a pass then needs at least 17,000 attempts from $`2^{40}`$ passes on.

The bounds restrict a proof technique and do not attack any scheme. They bear on designs in which signers test their own pieces, Rime being one. The two earlier files set the notation, with one exception: here $`N`$ counts parties. The scope of a letter introduced in a section is that section.

## 1. Any $`T`$ of $`N`$ beside a term

Take [the model beside a term](reject-term.md#1-the-model), with its data $`\mathsf{pub}`$, pieces, term and scaling, and these changes.

- *Key.* Each block $`b`$ has a hidden matrix $`\mathbf{U}_b`$ of $`d_b`$ rows, with independent standard normal entries that are independent of all else. A real vector $`\mathsf{k}`$ names the value $`\mathbf{U}_b\mathsf{k}`$, whose coefficients have the deviation $`\lVert\mathsf{k}\rVert`$. The key is $`\mathbf{U}_b\mathsf{k}_b`$ on block $`b`$. As in [Theorem B1](../rime-variants.md#91-the-shortest-linear-sharing), each coalition $`J`$ of $`T - 1`$ parties has a view, a subspace $`P_{Jb}`$ at a distance $`\rho_{Jb} \gt 0`$ from $`\mathsf{k}_b`$. In each set $`\mathcal{S}`$ of $`T`$, each signer $`j`$ has a *rest* $`\mathsf{r}_{jb}`$ that lies in all $`P_{Jb}`$ with $`j \in J`$, and $`\mathsf{k}_b - \sum_j\mathsf{r}_{jb}`$ lies in the intersection $`P^\cap_b`$ of all views. Let $`\mathsf{a}`$ be $`\mathbf{U}_b`$ on $`P^\cap_b`$, for both blocks.
- *Tests are local.* Fix $`\mathcal{S}`$ and number it from 1 to $`T`$. Signer $`j`$ keeps its piece by a rule on the data, $`\mathbf{U}`$, this piece and coins of its own, with chance $`p_j(\mathbf{U}, \mathsf{pub})`$. Attempts are independent given $`\mathbf{U}`$, and $`p = \mathbb{E}\prod_jp_j`$. A pass shows $`j`$'s piece plus $`\mathbf{C}u_j`$ plus the term, where $`u_j`$ has the blocks $`\mathbf{U}_b\mathsf{r}_{jb}`$.
- *Plays.* In a play of $`j`$ all other signers are corrupt, and keep together by a coin whose chance $`M`$ reads only the data. A simulated attempt passes with chance $`Mp^\ast_j`$, for one function $`p^\ast_j`$ of the data. The *chain play* of $`j`$ has $`M = \prod_{i \gt j}p^\ast_i`$, and its *product play* has $`M = \prod_{i \ne j}p^\ast_i`$. Both views hold $`\mathbf{U}`$. The condition *Error* holds in these plays with $`\mathbf{U}`$ for $`u`$ and one $`\delta`$. Each play has an order $`a`$ and a bound $`\Lambda`$ of its own, and product plays have $`a \ge T`$.
- *Target.* In the chain play of $`j`$ a simulated pass is normal with covariance $`I + \Theta`$ and centre $`\mathbf{B}u_j + \mu^0`$, where $`\mathbf{B}`$ and $`\mu^0`$ read only the data and $`\mathsf{a}`$.
- *Budget.* Put $`\rho_{jb} = \rho_{\mathcal{S} \setminus j, b}`$. At each value of the data and of $`\mathsf{a}`$, and for a hard pair $`\rho^0_b \le \rho_{jb}`$, the columns of block $`b`$ in $`(I + \Theta)^{-1/2}\mathbf{B}`$ have squared entries that sum to at most $`d_b\big((\rho^0_b)^{-2} - \rho_{jb}^{-2}\big)/Q`$.

A vector that reads only the data and $`\mathsf{a}`$ may be taken off what a pass shows, in both views, and into $`\mu^0`$. So we project $`\mathsf{k}_b`$ and all rests off $`P^\cap_b`$, which keeps each rest in its views and changes no $`\rho_{Jb}`$. Lengths are read after this step. A share whose target is centred on estimates fits in this way, with all estimates put into every view. Put $`\kappa_{jb} = \lVert\mathsf{r}_{jb}\rVert/\rho_{jb}`$. Since $`\mathsf{k}_b - \mathsf{r}_{jb}`$ lies in the view of $`\mathcal{S} \setminus j`$, so does $`\mathsf{r}_{jb} - \rho_{jb}\phi_b`$, for the unit vector $`\phi_b`$ along the part of $`\mathsf{k}_b`$ off this view. Hence $`\kappa_{jb} \ge 1`$, and $`u_j`$ is a value that the coalition holds plus a hidden part of deviations $`\rho_{jb}`$. An exact split of this part implies the budget, as in section 1 of that file. A proof that loses at most 8 bits at level 204 has $`a \gt 25`$, since $`\Lambda \ge \ln(1 - \delta)`$.

Pick $`\rho'_b \in [\rho^0_b, \rho_{jb}]`$, and read $`E_b`$, $`D_b`$ and $`\mathsf{G}_b`$ as for a Gaussian key part of deviations $`\rho_{jb}`$. Let $`\varrho_j`$ be the factor of [Theorem 1 beside a term](reject-term.md#2-the-bound) with $`\kappa_{jb}^2\mathsf{G}_b`$ for $`\mathsf{G}_b`$, at the order, $`\epsilon`$ and $`\eta = \eta_j`$ of the chain play of $`j`$. Let $`\bar\epsilon`$ and $`\bar\eta`$ be the largest $`\epsilon`$ and $`\eta`$ of the product plays.

**Theorem 1.**<sup>proof</sup> $`p \le \prod_j(1 + \bar\epsilon)(1 + \bar\eta)\min\big(1, \varrho_j/(1 + \eta_j)\big) + T(\beta_0 + 2\delta)`$ for any certificates.

*Proof.* Put $`\mathsf{g}_j = \mathbb{E}\prod_{i \ge j}p^\ast_i`$ and $`\mathsf{g}_{T+1} = 1`$. Set aside the keys outside the sets $`G`$ of the chain plays, a mass of at most $`T\delta`$. Where some $`p^\ast_i`$ is 0, take the largest such index $`j`$. Its chain play has $`M \gt 0`$ and no simulated pass at these data, so the density on $`G`$ forces $`p_j = 0`$. Hence no other key passes where $`\prod_ip^\ast_i = 0`$, and we may let $`\mathsf{g}_1 \gt 0`$.

*The chain.* The chain play of $`j`$ has the simulated rate $`\mathsf{g}_j`$. The proof of Theorem 1 beside a term runs with $`\mathbf{U}`$ for $`u`$ in the views and $`u_j`$ for $`u`$ in the shift and the centre. Its first three steps give $`1 - (\beta_0 + \delta)(1 + \ell + \ell\epsilon) \le \mathbb{E}[Mk(\min(\nu, \bar\nu))]/((1 - \eta_j)\mathsf{g}_j)`$. Here $`M`$ reads only the data, and $`\nu`$ reads the data, $`\mathsf{a}`$ and $`u_j`$. In the step *Lengths* fix the data and $`\mathsf{a}`$. The vector $`u_j`$ is independent of both and has the deviations $`\kappa_{jb}\rho_{jb}`$, so it has a normal summand of deviations $`\kappa_{jb}\rho'_b`$. This scales $`D_b`$ and all singular values of block $`b`$ by $`\kappa_{jb}`$. So $`\mathsf{g}_j \le \varrho_j\mathsf{g}_{j+1}/(1 + \eta_j)`$, and $`\mathsf{g}_j \le \mathsf{g}_{j+1}`$ since $`p^\ast_j \le 1`$.

*The product.* All product plays have the simulated rate $`\mathsf{g}_1`$, and on a simulated pass the data have the density $`\prod_ip^\ast_i/\mathsf{g}_1`$ and are independent of $`\mathbf{U}`$. Let $`\mathbb{E}^\ast`$ be the mean over this pair, and $`p'_j(\mathbf{U})`$ the real rate in the play of $`j`$. On $`G`$ the data of a real pass have the density $`X_j = p_j\mathsf{g}_1/(p^\ast_jp'_j)`$ against those of a simulated one. Put $`X_j = 1`$ outside $`G`$. It is the mean over $`Z`$ of the density $`X`$ of that proof, so $`\mathbb{E}^\ast X_j^a \le (1 + \bar\epsilon)^a`$. By the step *Pass rates*, $`p'_j \le (1 + \bar\eta)\mathsf{g}_1`$ on $`G`$ but for a mass $`\beta_0`$. So the keys outside a mass $`T(\beta_0 + 2\delta)`$ add at most $`(1 + \bar\eta)^T\mathsf{g}_1\mathbb{E}^\ast\prod_jX_j`$ to $`p`$. Hölder's inequality with the exponent $`T \le a`$ bounds the last mean by $`(1 + \bar\epsilon)^T`$. $`\square`$

The simulated rate of each chain play and each product play is at least $`\mathsf{g}_1`$. Under the premises, the proof ends by showing $`\mathsf{g}_1 \ge (p - T(\beta_0 + 2\delta))/((1 + \bar\epsilon)(1 + \bar\eta))^T`$. So these plays pass about as often as honest play, or more often.

**Corollary 2.**<sup>proof</sup> Let all rests have one length on each block. (i) If the $`\rho_{Jb}`$ are equal on each block, then $`\kappa_{jb}^2 \ge \mathcal{F}(T, N)`$. (ii) If one hard pair serves all coalitions, Theorem 1 also holds with the numbers of a log-concave key and $`\kappa_{jb} = \lVert\mathsf{r}_{jb}\rVert/\min_J\rho_{Jb}`$, and again $`\kappa_{jb}^2 \ge \mathcal{F}(T, N)`$. If both blocks take one sharing up to scale, lengths that are equal within each set give both claims at some set.

*Proof.* Theorem B1 on one coefficient of block $`b`$ bounds the mean of $`\lVert\mathsf{r}_{jb}\rVert^2`$ over all pairs $`(\mathcal{S}, j)`$ from below by $`\mathcal{F}`$ times the squared mean of $`\rho_{Jb}`$. For (ii), $`u_j`$ has deviations of at least $`\kappa_{jb}\rho^0_b`$, and the budget is at most $`d_b/((\rho^0_b)^2Q)`$. For the last claim, some set reaches the mean, and it is the same set on both blocks. $`\square`$

With equal pieces, the rows for 14 of 20, 13 of 25 and 17 of 25 in [Table 2 beside a term](reject-term.md#6-counts-and-bytes) are Theorem 1 at $`\kappa_{jb}^2 = \mathcal{F}`$, up to factors that change them by less than 0.3%. A larger $`\kappa_{jb}`$ lowers $`\varrho_j`$, so they hold in case (i).

Each row uses the loss, the shares of the term and the hard pair found by a search. The search does not range over all of these choices, and rows *by the rule* take their pairs from [a rule for choosing widths](reject-capped.md#4-counts). For the bound beside a term, the least value over the seven losses of that search lies at most 2% below a cell of that table up to the line of $`2^{44}`$ attempts. At $`2^{64}`$ the gap is under 6%, and there nearby shares and losses can give less.<sup>[computed](../../code/calc/bounds/level-sharings.py)</sup>

By this search, in case (i) and with equal pieces, a pass beside a term takes at least about 240, 1,750 and 220,000 attempts at 17 of 25, by the rule and at the reference widths, for $`2^{24}`$, $`2^{30}`$ and $`2^{64}`$ responses. In case (ii) it takes at least about 23, 1,200 and 220,000.<sup>[computed](../../code/calc/bounds/level-sharings.py)</sup>

The same argument gives the form in several scores, because $`\kappa_{jb}`$ scales all lengths on a block alike.

Theorem 1 does not cover the following:

- sharings whose weights are not real numbers, or vary from coefficient to coefficient within a block;
- orders below $`T`$;
- a centre that reads other values of the coalition's view;
- hints about what the other sets miss, which [shorten the parts](memory-rules.md#1-looks-and-the-shortest-sharing).

The error is taken given all of $`\mathbf{U}`$. It is open whether unequal rests, or unequal $`\rho_{Jb}`$, can lower the counts of case (i) at every set. With no term, and for plain tests on one score, [Theorem 2 on signer sets](reject-sets.md#2-any-signer-set) also bounds unequal rests, at lower counts than equal ones.

[The bound for several honest testers](reject-term.md#5-several-honest-testers-under-masks) stays a bound for independent parts, because its direction avoids the forms of the other honest testers, which leaves only the distance of a rest from the span of theirs.

## 2. Tests on long-term shares

Take [section 8 beside a term](reject-term.md#8-tests-on-shares-at-a-stated-loss-of-bits), for a Gaussian or a log-concave key $`u`$ of distribution $`\pi`$, with these changes. All values $`\mathcal{L}`$ that testers keep across attempts, such as shares of the key, are drawn once with $`u`$. Put $`\hat{u} = (u, \mathcal{L})`$. The data and the nonces are independent of $`\hat{u}`$, and attempts are independent and alike given $`\hat{u}`$. The sharing of one attempt, with these values, is blind at a degree no smaller than the number of corrupt testers. So the part $`\mathsf{c}`$ of $`\mathcal{L}`$ that the coalition of a play holds is independent of $`u`$. Both views hold $`(u, \mathsf{c})`$, with its real distribution, and simulated attempts are independent and alike given $`(u, \mathsf{c})`$.

- *Error.* For a set $`G`$ of values $`\hat{u}`$ of mass at least $`1 - \delta`$, the real view on $`G`$ has a density $`X`$ against the simulated one with $`\mathbb{E}^\ast X^a \le e^\Lambda`$, at an order $`a \ge 2`$.
- *Split.* As in the file on caps, with $`\mathsf{c}`$ in the simulated view.

In each play let $`a_0`$ be a whole number with $`2 \le a_0 \le \min(a, Q)`$, and $`\Lambda_0 = a_0\Lambda/a`$, or $`a_0L\ln 2`$ at $`a = \infty`$. Let $`\eta \lt 1`$ meet $`(1 - 1/a_0)Q\eta^2/2(1 + \eta)^2 \ge \Lambda_0/a_0 + \ln(2/\beta_0)`$ in all plays. Put $`\mathsf{s} = \beta_0 + \delta`$ and $`g_0 = (p_0 - \mathsf{s})/(1 + \eta)`$, and let $`\mathsf{s} \lt g_0`$. Let $`\tilde\alpha^-(\gamma)`$ and $`\tilde\alpha^+(\gamma)`$ be the least and the largest $`\alpha`$, over all plays, with $`\alpha^{a_0}\gamma^{1 - a_0} + (1 - \alpha)^{a_0}(1 - \gamma)^{1 - a_0} \le (e^{\Lambda_0}/g_0)^{1/Q} + \mathsf{s}/g_0`$.

**Lemma 3.**<sup>proof</sup> Under these conditions in every play, with one hard pair for all plays, Lemma 5 beside a term holds with

```math
\mathsf{A} = \frac{(1 - \eta)(1 - \mathsf{s}/p_0)}{1 + \eta}\cdot\frac{\tilde\alpha^-(\gamma) - \mathsf{s}/g_0}{\bar\Phi(K + x)}, \qquad \mathsf{B} = \Big(\frac{(1 + \eta)\tilde\alpha^+(\gamma')}{(1 - \eta)(1 - \mathsf{s}/g_0)} + \frac{\mathsf{s}}{p_0}\Big)\Big/\bar\Phi(\varkappa K' - x' + 10^{-100}).
```

*Proof.* Fix a play. Let $`p'(\hat{u})`$ be the real chance of a pass, $`f_{\hat{u}}`$ the density of a pass, and $`p_\mathcal{H} = \mathbb{E}p'(\hat{u}) \ge p_0`$. Lyapunov's inequality gives $`\mathbb{E}^\ast X^{a_0} \le e^{\Lambda_0}`$.

*The simulated side.* Given $`\mathsf{c}`$, the key has the distribution $`\pi`$ and the split holds. So Lemma 1 of the file on caps holds at almost every $`\mathsf{c}`$: the simulated rate is a function $`g(\mathsf{c})`$, and the simulated passes $`f^\ast`$ give the sets $`Y \ge K`$ and $`-Y \ge K'`$ masses of at least $`\gamma`$ and at most $`\gamma'`$. Put $`\bar{g} = \mathbb{E}g`$. Where $`g = 0`$ the density forces $`p' = 0`$ on $`G`$, so these values add to no rate or mass below, and we leave them out of all moments.

*Pass rates.* Let $`G_+`$ hold the $`\hat{u} \in G`$ with $`p'(\hat{u}) \gt p_+ = (1 + \eta)g(\mathsf{c})`$. Let $`\Xi`$ be the likelihood ratio of the $`Q`$ counts of refusals at the rate $`p_+`$ against $`g`$, so $`\mathbb{E}^\ast\Xi \le 1`$. Where $`p_+ \ge 1`$, $`G_+`$ is empty and we put $`\Xi = 1`$. With $`a_0' = a_0/(a_0 - 1)`$, Hölder's inequality bounds the real mean of $`\Xi^{1/a_0'}`$ on $`G`$ by $`e^{\Lambda_0/a_0}`$. The mean of $`\ln\Xi`$ given $`\hat{u}`$ grows with $`p'`$, so on $`G_+`$ it is at least $`Q\,\mathrm{kl}(p_+ \Vert g)/p_+ \ge Q\eta^2/2(1 + \eta)^2`$. By Jensen's inequality $`G_+`$ has mass at most $`\beta_0/2`$. The rate $`(1 - \eta)g`$ bounds the other side in the same way (where $`g = 1`$, the density forces $`p' = 1`$ on $`G`$). Let $`G'`$ hold the other $`\hat{u} \in G`$, and let $`\varpi(u, \mathsf{c})`$ be its chance given $`(u, \mathsf{c})`$, so $`\mathbb{E}(1 - \varpi) \le \mathsf{s}`$. Then $`p_\mathcal{H} \le (1 + \eta)\bar{g} + \mathsf{s}`$, which gives $`\bar{g} \ge g_0`$, and $`p_\mathcal{H} \ge (1 - \eta)(\bar{g} - \mathsf{s})`$.

*One round.* Keep only $`G'`$ and drop the counts, which raises no moment. Fix $`(u, \mathsf{c})`$ with $`\varpi \gt 0`$, and draw $`\hat{u}_1, \dots, \hat{u}_{a_0}`$ independently from $`G'`$ given $`(u, \mathsf{c})`$. The moment of order $`a_0`$ is then $`\varpi^{a_0}\mathbb{E}\,\mathsf{m}^Q`$ for $`\mathsf{m} = \mathbb{E}^\ast\prod_if_{\hat{u}_i}/f^\ast \ge 0`$, since the $`Q`$ passes are independent in both views. The mean of $`\mathsf{m}`$ is $`\bar{m} = \mathbb{E}^\ast(\bar{f}/f^\ast)^{a_0}`$, for the mean $`\bar{f}`$ of $`f_{\hat{u}}`$ on $`G'`$. Put $`\tilde\varpi = \varpi^{a_0/Q} \ge \varpi`$, which is 0 where $`\varpi`$ is. Jensen's inequality gives $`\mathbb{E}(\tilde\varpi\bar{m})^Q \le e^{\Lambda_0}`$.

*Weights.* Let $`\hat\pi`$ weigh $`(u, \mathsf{c})`$ by $`g(\mathsf{c})/\bar{g} \le 1/g_0`$. Then $`\mathbb{E}_{\hat\pi}\tilde\varpi\bar{m} \le (e^{\Lambda_0}/g_0)^{1/Q}`$. The density $`f^\circ = \tilde\varpi\bar{f} + (1 - \tilde\varpi)f^\ast`$ has a moment of at most $`\tilde\varpi\bar{m} + 1 - \tilde\varpi`$, by convexity, and $`\mathbb{E}_{\hat\pi}(1 - \tilde\varpi) \le \mathsf{s}/g_0`$. Under $`\hat\pi f^\ast`$ the two sets keep their bounds $`\gamma`$ and $`\gamma'`$. Pass to the indicator of a set, as in the step *Joining*: $`\hat\pi f^\circ`$ gives the first set a mass of at least $`\tilde\alpha^-(\gamma)`$ and the second at most $`\tilde\alpha^+(\gamma')`$.

*The real masses.* Let $`\bar\alpha`$ and $`\alpha^\circ`$ be the masses of a set under $`\bar{f}`$ and $`f^\circ`$ at $`(u, \mathsf{c})`$. Then $`\alpha^\circ - (1 - \varpi) \le \varpi\bar\alpha \le \alpha^\circ`$. So a real attempt passes in the first set with chance at least $`(1 - \eta)\bar{g}(\tilde\alpha^-(\gamma) - \mathsf{s}/g_0)`$, and in the second with chance at most $`\mathsf{s} + (1 + \eta)\bar{g}\tilde\alpha^+(\gamma')`$. Divide by the untested chances of the sets, as in Lemma 5, and insert the two bounds on $`p_\mathcal{H}`$. $`\square`$

| Testers, corrupt | reference, 2 bits: $`2^{40}`$ | $`2^{64}`$ | 136,000 and 30,000, by the rule: $`2^{40}`$ | $`2^{64}`$ |
|-|-|-|-|-|
| 7, 3 | 5.8; 4.5 | 8.6; 7.3 | 5.2; 4.1 | 7.7; 6.5 |
| 13, 6 | 800; 510 | 1,500; 1,100 | 680; 440 | 1,300; 960 |
| 17, 8 | 33,000; 20,000 | 63,000; 48,000 | 28,000; 17,000 | 52,000; 39,000 |
| 25, 8 | 11; 8.8 | 18; 15 | 10; 8.1 | 16; 12 |

**Table 1.** Least attempts for one pass on long-term shares, at $`Q`$ passes and a degree equal to the number of corrupt testers, for key-free proofs and for any exact split, on the grid of losses and pairs of Table 4 beside a term, rounded down, with $`\delta = 2^{-20}/Q`$, $`\beta_0 = 2^{-26}/Q`$ and $`p_0`$ just under the rate of the cell.<sup>[computed](../../code/calc/bounds/level-sharings.py)</sup> Before rounding, no cell lies more than 1% under its value there. Five lie above it, only since that table takes $`p_0 = 2^{-16}`$.

A proof for more than $`2^{40}`$ passes is in particular a proof for $`2^{40}`$, because its first $`2^{40}`$ passes satisfy both conditions at a smaller $`\delta`$. From $`2^{40}`$ passes on, and in both settings of the table:

- with 25 testers of whom 8 are corrupt, a pass needs at least 8 attempts;
- 17 testers with 8 corrupt need at least 17,000.

Testers that change what they keep between attempts fall outside Lemma 3.
