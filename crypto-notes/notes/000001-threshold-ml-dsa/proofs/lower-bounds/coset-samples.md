# Two coset samples: what a reduction cannot do

We ask whether the game of two coset samples (2CS), defined in section 1, reduces to a standard lattice problem, and we name classes of reductions that cannot exist.

In 2CS the adversary is given fresh Gaussian answers under challenges it picks. If two answers agree in state, target and factor and differ only in the challenge, one minus the other is a short preimage of a multiple of $`\mathbf{t}`$ (Lemma 1, section 3). From it we sketch a result about a reduction that is efficient, classical and black-box, reduces to MLWE, MSIS or SelfTargetMSIS, and keeps the $`\mathbf{A}`$ given in its instance. If such a reduction also either copies $`\mathbf{t}`$ from its instance or samples the key and holds it, then it either solves the problem it reduces to without calling on the adversary, or yields an efficient algorithm for MSIS with one more column or for MLWE, again without the adversary. The sketch does not cover reductions that construct $`\mathbf{t}`$ without holding the matching key. The results are limited to the game as stated, with its free challenges, and are silent on proofs of the protocol that avoid the game.

Section 5 assesses the algebraic one-more approach of Zhu and Tessaro at the verifier of ML-DSA-65. An ML-DSA key generated in the usual way lies outside the budget of that theorem. A signer with two nonces stays within it only when three tokens or fewer are opened in both runs of a fork under factors of their own. Section 5 borrows its notation from Zhu's thesis. Section 6 looks at two other published routes, ambiguity of the key and one-more-ISIS.

[Why the game of two coset samples resists a reduction](../../ideas/walls/coset-bound.md), [the lower bounds](../../ideas/walls/walls.md) and [the proofs of lower bounds](README.md) build on Lemma 1 and the sketch after it.

## 1. The problem

The one-round signer with a smooth second nonce ([two nonces](../../ideas/test-hidden/two-nonces.md)) leans on the game defined next, *two coset samples* (2CS).

- **Set-up.** The challenger draws $`\mathbf{A}`$ and a FIPS 204 key. It publishes $`\mathbf{t} = \bar{\mathbf{A}}\mathbf{s}`$, with $`\bar{\mathbf{A}} = [\mathbf{A} \mid \mathbf{I}]`$.
- **New** issues an identifier and the uniform targets $`(\mathbf{w}^{(0)}, \mathbf{w}^{(1)})`$ attached to it.
- **List** answers with uniform ternary factors $`d`$ of weight $`U`$.
- **Open(id, <i>d</i>, <i>c</i>)** is called on a listed $`d`$ and any challenge $`c`$. It can be called at most twice per identifier, with a different $`d`$ each time. Its answer is a fresh sample of the discrete Gaussian $`D_{\Sigma_d}`$ on the coset $`\lbrace \bar{\mathbf{e}} : \bar{\mathbf{A}}\bar{\mathbf{e}} = \mathbf{w}^{(0)} + d\mathbf{w}^{(1)} + c\mathbf{t} \rbrace`$. The covariance $`\Sigma_d = \Sigma_g + \Sigma_1 dd^\ast`$ combines two diagonal covariances, given as deviations on the parts that face $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$: $`\Sigma_g = (10{,}058; 1{,}196)`$, the $`\sigma_r`$ of [Moulin's signing specification](../../specs/moulin-signing.md) (Table 2, small set), and $`\Sigma_1 = (12{,}000; 826)`$ at $`U = 31`$, a choice of widths at which [a count](../../code/calc/variants/two_nonces_widths.py) finds the second nonce hidden behind its commitment.
- **The win.** The adversary wins with a short preimage of $`c'\mathbf{t}`$, for a nonzero difference $`c'`$ of two challenges. Short means within the bounds of ML-DSA-65's forking proof: $`\lVert \mathbf{x}_1 \rVert_\infty \lt 2(\gamma_1 - \beta)`$ and $`\lVert \mathbf{x}_2 \rVert_\infty \le 1{,}448{,}962`$.

In the selective form the adversary announces its openings before it has seen the targets. That form reduces to MLWE and MSIS.<sup>[sketch](../../ideas/walls/coset-bound.md#the-game)</sup> We know no reduction for the adaptive form.

We want to know whether the adaptive form admits a reduction from a standard problem, or from a published one-more problem with a published reduction. Failing one, we ask which kinds of reduction can be ruled out.

## 2. The idea: rewinding the simulator

Lattice one-more games come in two kinds.

- In the *algebraic* kind, the oracle's answer is an exact linear combination of the secrets behind the targets, such as $`\mathbf{r}_0 + d\mathbf{r}_1 + c\mathbf{s}`$. Examples are the algebraic one-more MLWE of [Espitau, Katsumata and Takemure, 2024](https://eprint.iacr.org/2024/496) and the algebraic one-more MISIS of [Zhu and Tessaro, 2025](https://eprint.iacr.org/2025/436).
- In the *sampling* kind, which covers 2CS and one-more-ISIS, the answer is a fresh Gaussian preimage.

A reduction itself answers the queries to the oracle. If it can answer a query under two different challenges starting from one state, it can be rewound, and the two answers differ by a short preimage of a multiple of $`\mathbf{t}`$. Meta-reductions for one-more problems are built on this observation ([Pass, 2011](https://dblp1.uni-trier.de/rec/conf/stoc/Pass11.html); [Zhang, Zhang, Chen, Guo and Zhang, 2014](https://www.iacr.org/archive/asiacrypt2014/88730230/88730230.pdf); [Drijvers et al., 2019](https://eprint.iacr.org/2018/417), section 3.1). Without rewinding, [Bresson, Monnerat and Vergnaud, 2008](../../references.md#bmv08) reach a related separation by blinding their own instances.

Theorem 1 of [two votes](two-votes.md) proves the step for key-free simulators, and [Theorem 14 on the loss on tokens](reductions.md#the-guess-of-the-answered-request) makes use of it. We now apply it to 2CS.

## 3. Lemma 1: two answers from one state

> **Lemma 1.** Let $`\mathcal{S}`$ answer Open on one identifier and one listed $`d`$, from a state fixed before the query, on at least a fraction $`\varepsilon`$ of challenges, with vectors on the right cosets whose norms stay within $`B_1`$ on the part facing $`\mathbf{s}_1`$ and $`B_2`$ on the part facing $`\mathbf{s}_2`$. Rewinding $`\mathcal{S}`$ on about $`2/\varepsilon`$ challenges gives two answers, for $`c`$ and $`c''`$, and $`\mathbf{x} = \bar{\mathbf{e}} - \bar{\mathbf{e}}''`$ satisfies $`\bar{\mathbf{A}}\mathbf{x} = (c - c'')\mathbf{t}`$ with norms at most $`2B_1`$ and $`2B_2`$. Then either $`\mathbf{x} - (c - c'')\mathbf{s}`$ is a nonzero short vector of the kernel of $`\bar{\mathbf{A}}`$ (its norm grows by at most $`2\tau\eta = 392`$), or $`\mathbf{x} = (c - c'')\mathbf{s}`$ over the integers and $`\mathbf{s} = \mathbf{x}/(c - c'')`$ in $`\mathbb{Q}[X]/(X^{256} + 1)`$. If $`\mathcal{S}`$ answers every challenge, take $`c''`$ equal to $`c`$ with one sign flipped, at position $`a`$; then $`c - c'' = \pm 2X^a`$, and $`\pm X^{-a}\mathbf{x}`$ is a short preimage of $`2\mathbf{t}`$ with the same norms.

*Proof.* Both answers lie on cosets with the same $`\mathbf{w}^{(0)}`$, $`\mathbf{w}^{(1)}`$ and $`d`$, so their difference is a preimage of $`(c - c'')\mathbf{t}`$. Each rewound branch asks one legal query. Multiplication by the unit $`\pm X^{-a}`$ permutes coefficients and keeps every norm. The two cases need only $`\mathbf{t} = \bar{\mathbf{A}}\mathbf{s}`$ with $`\lVert\mathbf{s}\rVert_\infty \le \eta`$. $`\square`$

The difference is a win whenever $`B_1 \lt \gamma_1 - \beta`$ and $`B_2 \le 724{,}481`$, which is 7.8 and 152 deviations of one answer at $`U = 31`$, $`\Sigma_1 = (12{,}000; 826)`$.<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup>

**What this rules out** (sketch). Let $`\mathcal{R}`$ be an efficient, classical black-box reduction to MLWE, MSIS or SelfTargetMSIS that keeps its instance's $`\mathbf{A}`$. Let $`\mathcal{A}^\ast`$ be the following adversary:

- it asks New and List;
- it opens under a challenge drawn afresh from its view;
- it stops if the answer is off the coset or too long, and otherwise searches for a win.

*Case 1: $`\mathbf{t}`$ comes with the instance* (MLWE, SelfTargetMSIS, MSIS for $`[\mathbf{A} \mid \mathbf{I} \mid \mathbf{t}]`$). If $`\mathcal{R}`$ seldom gives a valid answer, $`\mathcal{A}^\ast`$ seldom searches, and $`\mathcal{R}`$ solves its problem alone. If not, one fork at an opening gives a short kernel vector of $`[\mathbf{A} \mid \mathbf{I} \mid \mathbf{t}]`$ by Lemma 1. For a uniform $`\mathbf{t}`$ this is MSIS with one more column at twice the answers' norms, and a true $`\mathbf{t}`$ adds one MLWE term. No win is fed back and no rewinding nests. This is the argument of Theorem 1 on [two votes](two-votes.md).

*Case 2: $`\mathcal{R}`$ makes $`\mathbf{t}`$ itself* (MSIS for $`[\mathbf{A} \mid \mathbf{I}]`$). That vector may then be no news. Let $`\mathcal{A}^\ast`$ output $`2\mathbf{s}`$ for the one FIPS 204 key behind $`\mathbf{t}`$; this is a win, since 2 is a difference of two challenges. There are two sub-cases.

- If $`\mathcal{R}`$ draws the key and keeps it, its own $`\mathbf{s}`$ stands in for the search, as for [the further terms of reductions that leave the hash alone](reductions.md#shown-signatures). Then $`\mathcal{R}`$ solves its problem alone.
- If it does not hold $`\mathbf{s}`$, rewinding gives $`\mathbf{s}`$ when the difference is $`(c - c'')\mathbf{s}`$ (nested rewinding is not treated). The other case is open.

A chain that first swaps $`\mathbf{t}`$ by MLWE meets case 1 at that step.

**Limits of the result.** Lemma 1 calls for two challenges under one $`(\mathrm{id}, d)`$. The game allows them, as $`c`$ is free. A form in which the lists pair any challenge with any factor also allows them. Against such a form, $`\mathcal{A}^\ast`$ first requests many identifiers and then draws all its challenges together under one factor, since a reduction can guess one opening from a list.

This freedom plays no part in the forking argument for [the signer](../../ideas/test-hidden/two-nonces.md#the-assumption), which fixes $`c`$ from the oracle values that also fix $`d`$ and declares void any run that keeps $`d`$ but changes $`c`$.

Suppose instead that each listed $`d`$ carries its own $`c`$. Then the rewinding cannot pose two queries. For few answers, the shortest combination that we know uses three factors, with coefficients $`(d_2 - d_3, d_3 - d_1, d_1 - d_2)`$. It gives a preimage of a multiple of $`\mathbf{t}`$ at about 3.5 times the win's bound on the first part, reading each answer at four deviations: $`4 \cdot 67{,}566 \cdot \sqrt{6 \cdot 31} / 1{,}048{,}184`$.<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup> Case 1 needs no win, so in that game it rests on MSIS at that size, which we have not priced. There $`\mathcal{A}^\ast`$ asks for many identifiers first and draws all its factors in one step, where the run forks three ways, since a reduction can guess one opening from a list.

For a key-free simulator whose answers pass with chance above $`1 - 1/n`$, [Theorem 2 on the size of tokens](../token-size.md#3-digits-that-cancel) turns a signed relation among the factors of $`n`$ openings into MSIS with one more column at $`n`$ times the bound of one answer. Here $`d`$ has 164 to 257 bits, at weights 31 and 60. At $`U = 31`$ a list of about $`2^{61}`$ factors is expected to hold four with $`d_1 - d_2 + d_3 - d_4 = 0`$, a relation that needs only signs.<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup>

## 4. A simulator that holds the key

A black-box reduction must work for any adversary at all, including one that inspects the answers it receives and stops if they seem wrong.

> **Remark 2** (heuristic). Let $`\mathcal{R}`$ hold $`\mathbf{s}`$, and put $`\mathbf{b} = \bar{\mathbf{e}} - c\mathbf{s}`$. Exact combinations of stored secrets fail a test on one pair of answers (below). A pair that passes shows no lattice vector, since $`\mathbf{b}_1 - \mathbf{b}_2`$ lies on the coset of $`(d_1 - d_2)\mathbf{w}^{(1)}`$, and the selective simulator gives such pairs with no trapdoor. Three answers from one state give $`(d_2 - d_3)\mathbf{b}_1 + (d_3 - d_1)\mathbf{b}_2 + (d_1 - d_2)\mathbf{b}_3`$ in the kernel lattice $`\Lambda^\perp(\bar{\mathbf{A}})`$, of rank 11 over $`R`$. It is zero for all triples only if $`\mathbf{b}`$ is affine in $`d`$, which is the exact case. Else it solves MSIS at about 3.5 times the win's bound on the first part, at four deviations,<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup> a size that we have not priced.

*Exact combinations are told apart.* Suppose $`\mathcal{R}`$ answers with $`\mathbf{r}_0 + d\mathbf{r}_1 + c\mathbf{s}`$ for stored $`\mathbf{r}_0, \mathbf{r}_1`$. Then $`\bar{\mathbf{e}}_1 - \bar{\mathbf{e}}_2 = (d_1 - d_2)\mathbf{r}_1 + (c_1 - c_2)\mathbf{s}`$, whose covariance is $`\Sigma_1 (d_1 - d_2)(d_1 - d_2)^\ast`$. At the roots of $`X^{256} + 1`$ where $`d_1 - d_2`$ is small, this is far below the game's covariance, which is at least $`2\Sigma_g`$ everywhere.

The adversary knows $`d_1`$ and $`d_2`$ but not the centre $`(c_1 - c_2)\mathbf{s}`$. In the embedding that centre is about 400, against a fresh deviation of at least $`2.2 \cdot 10^5`$ on the first part.<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup> So the adversary tests the size of the difference at those roots.

Over 100,000 pairs of factors at $`U = 31`$, in a continuous model with the centre set to zero, the Bhattacharyya bound on the error of a test on the difference of one pair is $`2^{-230}`$ in the median, under $`2^{-116}`$ for all but one pair in 1,000, and $`2^{-77}`$ at the worst pair.<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup>

*Planting is not enough.* Zhu and Tessaro plant one short kernel vector $`\Delta`$ under MLWE. They write $`\bar{\mathbf{A}} = [\mathbf{D}\mathbf{a} + \mathbf{e} \mid \mathbf{D} \mid \mathbf{I}]`$, so that $`\Delta = (1, -\mathbf{a}, -\mathbf{e})`$, and their reduction never learns $`\Delta`$ (Zhu's thesis, section 11.1.2). That gives ambiguity along one direction, which serves exact answers and not fresh ones.

Planting more directions uses up columns of $`\mathbf{A}`$ and leaves MLWE of smaller rank. It therefore leaves rung 2 (ML-DSA-65's lattice problems) before it reaches the 11 directions that a fresh sample needs.

*A full trapdoor.* A basis that samples at the game's width solves MSIS for $`\bar{\mathbf{A}}`$. But it bounds the largest Gram-Schmidt norm and not the smallest. Babai's step needs the smallest above about 274, twice the key's norm of 137, so we do not show that such a basis gives $`\mathbf{s}`$.

## 5. The algebraic route at ML-DSA-65's widths

Zhu and Tessaro reduce algebraic one-more MISIS to MSIS and MLWE (Zhu's thesis, Theorem 12.3.1). The adversary must name a vector $`\mathbf{u}`$ orthogonal to its queries and not to its win, and the theorem needs its weighted norm $`\beta_u = \lVert (u_i/\sigma_i)_i \rVert_2`$, where each $`\sigma_i`$ is the Gaussian parameter of a secret, to satisfy $`\beta_u \beta_{\rm lwe}\sqrt{mn}\eta_\varepsilon \le 1`$, with MLWE for the planted matrix $`\mathbf{D}`$ of section 4, which has $`k = 6`$ rows and $`m - k - 1 = 4`$ columns, at width $`\beta_{\rm lwe}`$ (rung 3). Here $`n = 256`$ is the ring degree, which the thesis writes $`N`$, and $`\eta_\varepsilon`$ is the smoothing parameter. At ML-DSA-65's shape $`\sqrt{mn} = 53.1`$, and with $`\beta_{\rm lwe} = 1`$ and the thesis's bound for $`\eta_\varepsilon`$ at $`\varepsilon = 1/2`$ (Lemma 11.2.3) the budget is $`\beta_u \le 0.025`$.

A *token* is a party's first message, which holds its nonce commitments ahead of the request, as in [one round after the message](../../ideas/test-split/one-round.md). A token query asks one honest party for one token, which opens at most once in each run.

**ML-DSA-65's own key fails first.** The theorem needs exact answers and a Gaussian key. 2CS samples its answers, and the proof's shift of the key along $`\Delta`$ leaves FIPS 204's box: a key uniform on $`[-4, 4]`$ stays in it under a shift with $`w`$ nonzero coefficients with chance at most $`(8/9)^w`$. Read as a Gaussian, the key has parameter 6.47, and its entry alone contributes 0.155 to $`\beta_u`$. That is 6.2 times the budget (5.4 for the best $`\varepsilon`$).<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup> The entry of $`\mathbf{u}`$ at the key is not zero, so its norm is 1 or more. By this budget the key then needs a parameter of 40 or more, a deviation of 16 (over 14 at each $`\varepsilon \lt 1`$, by the same bound for $`\eta_\varepsilon`$).<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup> The thesis's public key is $`2\bar{\mathbf{A}}\mathbf{s}'`$. The rule of Theorem 13.2.1 for signed monomials gives $`\mathbf{s}'`$ the parameter $`2\beta_{\rm lwe}\sqrt{mn} = 106`$, so the verifier's key $`2\mathbf{s}'`$ has deviation 85.<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup> With many nonces under signed monomials, that rule [leaves no room](../room-for-two-rounds.md#3-zhu-and-tessaros-rule) at this verifier.

**Two nonces meet it for very few tokens.** A forking proof opens a token from before the fork in both runs. For a token with nonces $`\mathbf{r}_0, \mathbf{r}_1`$ and queries $`(1, d_i, c_i)`$, orthogonality needs $`u_0 + d_1 u_1 = -c_1 u_{\rm key}`$ and $`u_0 + d_2 u_1 = -c_2 u_{\rm key}`$ with $`u_{\rm key} \ne 0`$, so $`(d_1 - d_2) u_1 = (c_2 - c_1) u_{\rm key}`$. If $`u_1`$ and $`u_{\rm key}`$ meet the budget at widths that this verifier allows, both sides lie far below $`q/2`$ and the equation holds in $`R`$, not only modulo $`q`$. Then the ideal generated by $`u_{\rm key}`$ must be divisible by that of $`(d_1 - d_2)`$ after their common factor is removed, and that factor is always divisible by the prime ideal $`(1 - X)`$, since both $`d_1 - d_2`$ and $`c_2 - c_1`$ have even coefficient sums. The norm of what is left puts a lower bound on $`\lVert u_{\rm key} \rVert_2`$: the $`256`$th root of the norm of $`d_1 - d_2`$ has median 5.9 at $`U = 31`$, the weight of all figures below, and one factor $`1 - X`$ lowers it by only $`2^{1/256}`$. If the verifier's key has parameter 106, this gives $`5.9/106 = 0.056`$, above the whole budget.

The bound is void once the parameter passes about 236, and a short vector then exists: $`u_{\rm key} = d_1 - d_2`$, $`u_1 = c_2 - c_1`$, $`u_0 = c_1d_2 - c_2d_1`$, of norms about 7.9, 9.9 and 55. It meets the budget from a parameter of about 320 (deviation 128; a median, and under about 360 over 2,000 draws, with nonces of deviations 17,278 and 826 on the part facing $`\mathbf{s}_2`$), where $`c\mathbf{s}`$ has deviation about 900, far inside the verifier's bounds.<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup>

The obstacle is the number $`j`$ of tokens that are issued before the fork and opened in both runs under factors of their own. Then $`u_{\rm key}`$ lies in all $`j`$ ideals, so for typical factors its norm is at least about $`5.9^j`$, and the key's parameter at least about 236, 1,390, 8,100 and 48,000 for $`j = 1`$ to 4. At $`j = 4`$ the term $`c\mathbf{s}`$ has deviation over 130,000. That is past 104,818, a fifth of $`\gamma_1 - \beta`$, which we take as the cap on a response's deviation, and far past [the 20,000 or so](../../code/calc/variants/two_nonces_widths.py) that the hints leave on the part facing $`\mathbf{s}_2`$. With the product of the differences as $`u_{\rm key}`$, $`j = 2`$ fits that cap for one signer and takes 1.3 times the budget under a cap of 20,000, and $`j = 3`$ takes 2.3 times the budget.<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup> So this route serves at most three such tokens, and preprocessing leaves many open.

## 6. Two other published routes

**Key ambiguity.** [Chairattana-Apirom, Tessaro and Zhu, 2024](https://eprint.iacr.org/2024/467) reduce a two-round threshold signer whose first round does not depend on the message to MSIS alone, and use no one-more game. Their key is wide enough that its public key is shared by many short keys, and a Rényi argument conceals which one signs. Zhu's thesis quotes their width rule in section 13.1.2. Instantiated with ML-DSA-65's shape and modulus and $`\kappa = 128`$, the rule has key coefficients ranging up to about 6,400. With its secret-sharing factor $`B_{\rm ss}`$ fixed at its minimum of 1, the nonces it prescribes at the first token have width $`2^{35}`$.<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup> The bounds in ML-DSA-65 are $`\eta = 4`$ for key coefficients and $`\gamma_1 - \beta`$, just under $`2^{19}`$, for a response. Accordingly, signatures made under this rule do not pass ML-DSA-65's verifier.

**One-more-ISIS.** [Agrawal, Kirshanova, Stehlé and Yadav, 2022](https://eprint.iacr.org/2021/1565) base round-optimal blind signatures on this sampling game, which they put forward as an assumption, giving no reduction from a well-studied problem (section 5.6 of the first ePrint version, 4.5 of the final one). 2CS departs from it in three respects. The win of one-more-ISIS demands preimages of the listed syndromes themselves, where 2CS asks for one of $`c'\mathbf{t}`$; $`\mathbf{t}`$ is an MLWE sample, not a uniform syndrome; and $`\Sigma_d`$ is not spherical.

## 7. What this rules in and out

If MLWE and MSIS with one more column are hard, Lemma 1 and the sketch after it rule out reductions with the properties listed next. Such a reduction is efficient, classical and black-box, and it reduces to MLWE, MSIS or SelfTargetMSIS either 2CS itself or a form of 2CS in which the lists pair any challenge with any factor (section 3). It keeps the $`\mathbf{A}`$ given in its instance and either copies $`\mathbf{t}`$ from that instance or samples the key and holds it. None of this applies to quantum reductions, since the rewinding copies a state.

Priced out, for a signer with exact answers in place of 2CS, are two forms of the algebraic route: a stock key, and two nonces for more than three tokens opened in both runs under factors of their own.<sup>[computed](../../code/calc/bounds/coset-samples.py)</sup>

The lower bound on the width of the key goes up about sixfold with each token opened in both runs under its own factor (section 5).

Left open:
- games that bind each challenge to its factor, as the forking argument for the signer does, where three answers give MSIS at a size that we have not priced;
- whether a simulator that passes every efficient test needs a full trapdoor for $`\bar{\mathbf{A}}`$ (Remark 2);
- reductions to a problem with a preimage oracle, or that make $`\mathbf{A}`$, or that make $`\mathbf{t}`$ and do not hold its key, or that are not black-box, or that run in exponential time, as [Albrecht, Lai and Postlethwaite, 2026](https://eprint.iacr.org/2026/187) report for hinted ISIS;
- proofs of the protocol that do not pass through 2CS. In a fork the scheme's adversary sees one answer per token in each run, and only the forker sees both, so the pair test of section 4 is not open to that adversary; a direct reduction needs a simulation that is faithful in each run on its own, and these results say nothing about it;
- a proof that does not fork, with one opening per token, which needs a self-target one-more game, a new assumption.

## 8. Computation

Figures marked computed come from [coset-samples.py](../../code/calc/bounds/coset-samples.py), with its controls. The theorem's $`\sigma`$ is a Gaussian parameter, $`\sqrt{2\pi}`$ times a deviation, and every figure here uses it so.

## 9. Sources

- Zhu and Tessaro, [The Algebraic One-More MISIS Problem and Applications to Threshold Signatures](https://eprint.iacr.org/2025/436), CRYPTO 2025, cited from Chenzhi Zhu's thesis (University of Washington, 2025): the algebraic game (Figure 12.1), the reduction and its condition (Theorem 12.3.1), the smoothing bound (Lemma 11.2.3), the planting of one kernel vector (section 11.1.2), the theorem for the re-proved scheme of Espitau, Katsumata and Takemure (Theorem 13.2.1), and the token opened in both runs (section 13.2.4, Case 3).
- Chairattana-Apirom, Tessaro and Zhu, [Partially Non-Interactive Two-Round Lattice-Based Threshold Signatures](https://eprint.iacr.org/2024/467), ASIACRYPT 2024: the rule for its widths, as Zhu's thesis quotes it (section 13.1.2).
- Espitau, Katsumata and Takemure, [Two-Round Threshold Signature from Algebraic One-More Learning with Errors](https://eprint.iacr.org/2024/496), CRYPTO 2024: the algebraic one-more MLWE game.
- Agrawal, Kirshanova, Stehlé and Yadav, [Practical, Round-Optimal Lattice-Based Blind Signatures](https://eprint.iacr.org/2021/1565), CCS 2022: one-more-ISIS (section 5 of the first ePrint version; section 4.1 of the final one).
- Albrecht, Lai and Postlethwaite, [Hardness of hinted ISIS from the space-time hardness of lattice problems](https://eprint.iacr.org/2026/187).
- Meta-reductions: Bresson, Monnerat and Vergnaud, CT-RSA 2008; Pass, STOC 2011; Zhang, Zhang, Chen, Guo and Zhang, ASIACRYPT 2014; Drijvers et al., IEEE S&P 2019.
