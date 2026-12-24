# Round errors of the aggregate's two proofs

Two proofs underlie the two-layer aggregate: an inner proof about a table of signatures, and an outer proof whose circuit checks inner proofs and folds their deferred claims into one. This file bounds the error of every round of both. In all twelve pinned outer systems, each round of the outer proof errs with probability at most $`2^{-142}`$, even though its challenges are drawn from a field of only $`2^{128}`$ elements. For the inner proof, at its three pinned sizes, every round errs with probability at most $`2^{-218}`$, and every round of the fold of claims with probability at most $`2^{-251.47}`$. [The outer proof and shared tools](../specs/aggregate-proof-system.md) and [the inner proof](../specs/aggregate-inner-proof.md) specify the protocols, and section 2 translates our symbols into the names used in those listings.

## Results and scope

A gap of 14 bits separates the challenge field from the target. The outer proof closes it, with some margin, through three features: most rounds come with a small proof of work, each fold of the proximity test draws an affine function rather than a scalar, and five samples at uniform points of the field come before each fold. Section 3 proves the fold's bound using the Johnson bound and nothing more: it invokes no proximity conjecture and cites no theorem on correlated agreement.

- **Theorem 1.** At every one of the twelve pinned outer systems, the outer IOP has round-by-round knowledge error $`2^{-142}`$, and its extractor is a deterministic list decoder.<sup>Lean</sup>
- **Theorem 2.** The fold of the inner proofs' deferred claims has round-by-round soundness error at most $`2^{-251.47}`$.<sup>Lean</sup>
- **Theorem 3.** At each of the three pinned inner-proof sizes, every round of the inner IOP leaves doom with probability at most $`2^{-218}`$ while no listed table of signatures is good.<sup>Lean</sup>

All three theorems are stated for the form with the module digest. Sections 11 to 13 deal with the other forms. This file contains complete proofs of sections 2 to 4 and 6 and of Theorem 2. Section 5 proves the steps that come before the opening, and the proof of Lemma 10 sits in a separate file. Section 9 states Theorem 3 together with the reason for each round's bound, and the complete proof is in Lean. The three theorems speak of interactive oracle proofs: the oracles are complete words and the challenges are uniform. [The aggregate's proof](aggregate.md) contains the step to hash calls (Merkle commitments, Fiat-Shamir, quantum queries) and the aggregate's security theorem. In that proof the outer hash is a random oracle. The outer circuit evaluates the inner hash, so the inner hash is not a random oracle, so Theorems 2 and 3 back up the assumption on the inner game, and they prove no step of the main theorem.

## 1. The model

In a public-coin IOP the prover sends a message, the verifier draws a challenge, and so on; at the end the verifier refuses or accepts. We use round-by-round knowledge soundness, which [Chiesa, Manohar and Spooner, 2019](https://eprint.iacr.org/2019/834) introduced through state functions, in the form of [Block, Garreta, Katz, Thaler, Tiwari and Zając, 2023](https://eprint.iacr.org/2023/1071), Definition 3.13.

**Definition 1.** An IOP for a relation has *round-by-round knowledge error* $`\kappa`$ with an extractor $`\mathsf{Ext}`$ if some set of partial transcripts, called *doomed*, satisfies four conditions:
1. the empty transcript is doomed;
2. a doomed full transcript is refused;
3. a prover message keeps a transcript doomed;
4. if $`\mathsf{Ext}`$, run on a doomed prefix, returns no witness, the next challenge leaves doom with chance at most $`\kappa`$.

Block and others ask that $`\mathsf{Ext}`$ run in polynomial time. We state its cost as a concrete count instead. *Round-by-round soundness*, the earlier notion of [Canetti and others, 2019](https://doi.org/10.1145/3313276.3316380) (Definition 3.12 of Block and others), drops the extractor, asks condition 1 only of a statement outside the relation, and asks condition 4 of every doomed prefix.

*Grinding.* In most rounds the prover first sends a nonce, and the verifier draws a test word beside the challenge. The verifier refuses unless the test word passes a threshold that a uniform word meets with chance $`\mathsf{pass}`$. Refusal is doom, and the test word is independent of the challenge. So such a round leaves doom with chance at most $`\mathsf{pass}`$ times the chance over its challenge alone. A grinding value $`g + 64e'`$ has $`\mathsf{pass} = \mathsf{thr}_{e'} / 2^{g+8}`$, with $`\mathsf{thr} = (256, 234, 215, 197, 181, 165, 152, 139)`$, so grinding comes in eighths of a bit. A round that errs with $`\mathit{deg}/Q`$ before grinding, where $`Q = 2^{128}`$, grinds $`\lceil \log_2 \mathit{deg} \rceil + 14`$ bits, which brings it to $`2^{-142}`$ or below; a fold takes $`\mathit{deg} = 4`$, and a row round on a high coordinate takes 3. The batching round and the query rounds have pinned grinding values, and the first samples of a level grind nothing. A round's *line* is its error after its grinding. All bits in this file are rounded down, and sums of lines are rounded up.

## 2. Codes, points and lists

The fields are $`\mathbb{K} = \mathrm{GF}(2)[X]/(X^{64}+X^4+X^3+X+1)`$, $`\mathbb{E}_2 = \mathbb{K}[U]/(U^2+XU+1)`$ and $`\mathbb{E}_4 = \mathbb{K}[V]/(V^4+V^3+(X+1)V+1)`$, with $`2^{64}`$, $`2^{128}`$ and $`2^{256}`$ elements. Committed words lie in $`\mathbb{K}`$, and challenges of the outer proof lie in $`\mathbb{E}_2`$. The code's variable is $`Z`$.

*The basis.* Let $`\mathsf{cb}_0 = 1`$, and let $`\mathsf{cb}_i`$ be Cantor's basis of $`\mathbb{K}`$ over $`\mathrm{GF}(2)`$, with $`\mathsf{cb}_i^2 + \mathsf{cb}_i = \mathsf{cb}_{i-1}`$ for $`i \ge 1`$. Let $`\pi_x \in \mathbb{K}`$ be the sum of $`\mathsf{cb}_i`$ over the set bits $`i`$ of $`x`$. Put $`\mathsf{sp}_0(Z) = Z`$, $`\mathsf{sp}_{i+1} = \mathsf{sp}_i^2 + \mathsf{sp}_i`$ and $`\mathsf{bas}_\jmath = \prod_{i \in \mathrm{bits}(\jmath)} \mathsf{sp}_i`$, a polynomial of degree $`\jmath`$. Each $`\mathsf{sp}_i`$ is additive, so $`\mathsf{sp}_i(\pi_x) = \pi_{x \gg i}`$. The map $`x \mapsto \pi_x`$ is one to one, by induction on $`x \gg 1`$. So $`\mathsf{Enc}(a)(x) = \sum_\jmath a_\jmath \mathsf{bas}_\jmath(\pi_x)`$ evaluates a polynomial of degree below $`2^\nu`$ at distinct points: it is a Reed-Solomon codeword ([Lin, Chung and Han, 2014](https://arxiv.org/abs/1404.3458)).

*Lists.* A *word* $`g`$ has columns $`g_\iota`$ on rows $`x \lt M`$. A *tuple* $`F`$ has one polynomial $`F_\iota`$ over $`\mathbb{E}_2`$ for each column. $`\mathsf{List}(g, a)`$ is the set of tuples of degree at most $`D`$ that agree with $`g`$ in all columns on at least $`a`$ rows. The *table* of a tuple lists the first $`2^\nu`$ coefficients of each column in the basis $`\mathsf{bas}`$, column after column.

**Lemma 1 (list bound).** If $`a \le M`$ and $`a^2 \gt MD`$, then $`\lvert \mathsf{List}(g, a) \rvert \le \lfloor M(a - D)/(a^2 - MD) \rfloor`$ for any number of columns.<sup>Lean</sup>

*Proof.* The hypotheses give $`a \gt D`$, since $`aD \le MD \lt a^2`$. Take $`L`$ tuples and shrink each agreement set to $`a`$ rows. Two distinct tuples differ in some column, so they share at most $`D`$ rows. If row $`x`$ lies in $`\mathsf{ct}_x`$ sets, then $`\sum_x \mathsf{ct}_x = La`$ and $`\sum_x \mathsf{ct}_x^2 \le La + L(L-1)D`$. Cauchy-Schwarz gives $`(La)^2 \le M \sum_x \mathsf{ct}_x^2`$, so $`L(a^2 - MD) \le M(a - D)`$. $`\square`$

This is the Johnson bound for set systems (MacWilliams and Sloane, chapter 17, Theorem 3, as [Chiesa, Weissenberg, Yogev and Zheng, 2026](https://arxiv.org/abs/2611.15128) state it in their Lemma 3.2). A level with agreement $`A`$ has $`L = \lfloor M(A - 1 - D)/((A-1)^2 - MD) \rfloor`$. Each list below has a threshold of $`A - 1`$ or more, so it lies in the list at $`A - 1`$, and $`L`$ bounds them all.

**Lemma 2 (lists over the words' field).** If $`(A-1)^2 \gt MD`$ and $`A \le M`$, then $`A - 1 \gt D`$. So a tuple that agrees with a $`\mathbb{K}`$-valued word on $`A - 1`$ rows has coefficients in $`\mathbb{K}`$, and a column that is zero in the word is zero in the tuple.<sup>proof</sup>

*Proof.* If $`A - 1 \le D`$, then $`(A-1)^2 \le (A-1)D \le MD`$, against the hypothesis. A polynomial of degree at most $`D`$ is fixed by its values at $`D + 1`$ points of $`\mathbb{K}`$, where interpolation stays in $`\mathbb{K}`$. $`\square`$

*Names.* Table 0 maps the symbols of this file to the names in the outer proof's listings. Section 9 names the inner proof's rounds in words.

**Table 0. Symbols and the listings' names**

| Here | Listing | Meaning |
|-|-|-|
| $`\pi_x`$ | `cm(x)` | the point of row $`x`$ |
| $`e`$, $`\nu`$, $`\mathit{qu}`$ | `k_i`, `n_i`, `t_i` | a level's folds, variables left and queries |
| $`M`$, $`D`$, $`A`$, $`L`$ | $`M_i`$, $`D_i`$, $`A_i`$, $`L_i`$ | code length, degree bound, agreement, list bound |
| $`J`$ | `2^c` | the pairs of columns that a fold joins |
| $`(u, u')`$ | `(r, beta)` | a fold's two coins |
| $`(\zeta_s, \varphi_s)`$, $`B_{0,s}`$, $`B_{1,s}`$ | `(z_s, y_s)`, `b1_s`, `b2_s` | a sample and the halves' values there |
| $`\Phi_0, \Phi_2, \Psi_0, \Psi_1`$ | `c0, c2, e0, e1` | a fold's message |
| $`y_s`$, $`y'_h`$ | `eta_s` or `ga_s`, `gb_h` | the coins of merged samples, and of queries |
| $`\Gamma`$, $`w`$ | `claim`, `g` | the running claim, and the multiplier of a merged sample |
| $`\mathsf{sp}_i`$, $`\mathsf{pr}_\upsilon`$ | `s_i`, `lam_rho` | the code's subspace polynomials, and the map from $`\mathbb{E}_4`$ to $`\mathbb{E}_2`$ |
| $`\mathsf{R}_0`$ to $`\mathsf{R}_3`$ | `M_0` to `M_3` | the circuit's matrices |
| $`o_\jmath`$ | `o_j` | the coefficients above a level's table |
| $`\nu_W`$, $`\nu_f`$ | `mu`, `fv` | coordinates of the witness table, and of the halves of the hash units |
| $`I`$, $`y`$ | `J`, `gamma` | claims in the fold of claims, and its coin |

## 3. One affine fold with five samples

Fix a level with code length $`M = 2^{\nu + \mathrm{rate}}`$, degree bound $`D = 2^\nu - 1 + e`$ (the level folds $`e`$ times and ends with $`\nu`$ variables), agreement $`A`$ and list bound $`L`$. Fix round $`j`$ of the level, which folds $`J`$ pairs of columns. The word is $`g = (g_0, g_1)`$, with halves $`g_{0,\iota}`$ and $`g_{1,\iota}`$ for $`\iota \lt J`$. Its list is $`\mathsf{List}_{j-1} = \mathsf{List}(g, a)`$ with $`a = A - 2 + j`$, and the folded word's list is $`\mathsf{List}_j`$, at threshold $`a + 1`$.

*The fold.* The verifier draws $`(u, u')`$ and refuses $`u = 1`$. Row $`x`$ of the folded word is $`(1 + u) g_{0,\iota}(x) + (u + u' \pi_x) g_{1,\iota}(x)`$. Put $`\alpha = \alpha_0 + \alpha_1 Z`$ with $`\alpha_0 = u/(1+u)`$ and $`\alpha_1 = u'/(1+u)`$. This map is one to one on pairs with $`u \ne 1`$, and the folded word is $`(1+u)(g_0 + \alpha g_1)`$, where $`\alpha`$ acts at row $`x`$ as $`\alpha(\pi_x)`$. The coin is a variant of the combiner $`g_0 + \alpha g_1`$ of [Chiesa, Weissenberg, Yogev and Zheng, 2026](https://arxiv.org/abs/2611.15128), after the polynomial challenges of [Frigo and shelat, 2026](https://eprint.iacr.org/2026/2481).

*Samples before the fold.* After $`g`$ is fixed and before the fold, the verifier draws five uniform points $`(\zeta_s, \varphi_s) \in \mathbb{E}_2^2`$ and refuses equal $`\zeta_s`$. For a tuple $`F`$ of $`J`$ columns, set $`\langle F \rangle_s = \sum_\iota \varphi_s^\iota F_\iota(\zeta_s)`$. The prover sends $`B_{0,s}`$ and $`B_{1,s}`$, its claimed values of $`\langle G_0 \rangle_s`$ and $`\langle G_1 \rangle_s`$. After folding, the verifier holds $`V_s = (1+u) B_{0,s} + (u + u'\zeta_s) B_{1,s}`$. Repeating samples before a fold is an idea of [Bloemen and Garreta, 2026](https://eprint.iacr.org/2026/2930). They pair it with an affine fold and bound that fold's error by $`2/\lvert \mathbb{F} \rvert`$ (their Theorem 5.3). The notions of pretender and consistency used below are their Definitions 5.1 and 5.2. Their section 4 uses a scalar coin to fold interleaved words with a running claim. This section takes the affine argument to such words. It also separates near tuples from far ones, so that the claim is charged to just one tuple. See also [Frolov, Thaler, Yogev and Zheng, 2026](https://eprint.iacr.org/2026/3053).

*Terms.* A *pretender* is a pair $`(\alpha, F)`$ with $`F \in \mathsf{List}(g_0 + \alpha g_1, a + 1)`$ and $`F \ne G_0 + \alpha G_1`$ for every $`(G_0, G_1) \in \mathsf{List}_{j-1}`$. By Lemma 1 there are at most $`Q^2 L`$ pretenders. It is *consistent* with the values if $`\langle F \rangle_s = B_{0,s} + \alpha(\zeta_s) B_{1,s}`$ for all $`s`$. A tuple $`(G_0, G_1)`$ of $`\mathsf{List}_{j-1}`$ *meets* sample $`s`$ if $`\langle G_0 \rangle_s = B_{0,s}`$ and $`\langle G_1 \rangle_s = B_{1,s}`$. It is *near* if it meets at least four of the five samples, and *far* otherwise. Put $`K_{\mathrm{line}} = \max(Q, \binom{M}{2})`$, which is $`Q`$ at every pinned level, $`\Omega = 3Q/2`$, $`\varrho = (D + J)/Q`$, and

```math
\varepsilon_{\mathrm{few}} = \frac{(Q^2 L)^3 \varrho^5}{\Omega (\Omega-1)(\Omega-K_{\mathrm{line}})}, \qquad \varepsilon_{\mathrm{near}} = \binom{L}{2}\binom{5}{2}\varrho^3, \qquad \varepsilon_{\mathrm{pts}} = \varepsilon_{\mathrm{few}} + \varepsilon_{\mathrm{near}}.
```

A draw of points is *good* if no values give $`\Omega`$ or more values of $`\alpha`$ a consistent pretender, and no values make two tuples near.

**Lemma 3 (line).** Let the $`\pi_x`$ be distinct, and let $`(\alpha_1, F_1)`$ and $`(\alpha_2, F_2)`$ be pretenders with $`\alpha_1 \ne \alpha_2`$. At most $`K_{\mathrm{line}}`$ pretenders $`(\alpha, F)`$ satisfy $`(\alpha_2 + \alpha_1)(F + F_1) = (\alpha + \alpha_1)(F_2 + F_1)`$ in every column.<sup>Lean</sup>

*Proof.* Put $`\bar\alpha = \alpha_2 + \alpha_1`$, a non-zero polynomial, and $`\Xi_\iota = F_{2,\iota} + F_{1,\iota}`$. Each $`\alpha`$ has at most one such $`F`$. The $`\epsilon \in \mathbb{E}_2 + \mathbb{E}_2 Z`$ for which $`\bar\alpha`$ divides each $`\epsilon \Xi_\iota`$ with a quotient of degree at most $`D`$ form a subspace, and each pretender on the line gives one $`\epsilon = \alpha + \alpha_1`$ in it. If the subspace is proper, it has at most $`Q`$ elements. Otherwise $`G^\ast_1 = \Xi/\bar\alpha`$ and $`Z G^\ast_1`$ have degree at most $`D`$, and so does $`G^\ast_0 = F_1 + \alpha_1 G^\ast_1`$. Each pretender on the line is then $`G^\ast_0 + \alpha G^\ast_1`$. The pair $`(G^\ast_0, G^\ast_1)`$ agrees with $`g`$ on at most $`a - 1`$ rows, since otherwise it would lie in $`\mathsf{List}_{j-1}`$ and $`F_1 = G^\ast_0 + \alpha_1 G^\ast_1`$ would be no pretender. Such a pretender agrees with $`g_0 + \alpha g_1`$ on $`a + 1`$ rows, so on two rows outside that set. At such a row some $`(g_1 + G^\ast_1)_\iota`$ is not zero, so the row fixes $`\alpha(\pi_x)`$. Two rows at distinct points fix $`\alpha`$, so the line holds at most $`\binom{M}{2}`$ pretenders. $`\square`$

This is the line lemma in the proof of Theorem 5.3 of Bloemen and Garreta, which treats the affine fold, joined with the step of Lemma 4.4 of Chiesa and others that bounds a line by $`\max(Q, \binom{M}{2})`$. The step to tuples is the packing in the proof of Theorem 5.2 of Chiesa and others.

**Lemma 4 (few).** Let the $`\pi_x`$ be distinct, let $`L`$ bound every list $`\mathsf{List}(g_0 + \alpha g_1, a + 1)`$, and let $`\Omega \gt K_{\mathrm{line}}`$. The draw of points fails the first clause of *good* with chance at most $`\varepsilon_{\mathrm{few}}`$.<sup>Lean</sup>

*Proof.* Take an ordered triple of pretenders with $`\alpha_1 \ne \alpha_2`$ and the third off the line of the first two. Then $`\Upsilon(\zeta, \varphi) = \sum_\iota \varphi^\iota \big((\alpha_2 + \alpha_1)(F_3 + F_1)_\iota + (\alpha_3 + \alpha_1)(F_2 + F_1)_\iota\big)(\zeta)`$ is a non-zero polynomial of total degree at most $`D + J`$, so it vanishes at five independent samples with chance at most $`\varrho^5`$. If all three are consistent with some values, then at each sample $`\Upsilon = 2 (\alpha_2 + \alpha_1)(\alpha_3 + \alpha_1)(\zeta_s) B_{1,s} = 0`$. If $`\Omega`$ values of $`\alpha`$ have consistent pretenders, pick one for each. By Lemma 3 they give at least $`\Omega(\Omega-1)(\Omega-K_{\mathrm{line}})`$ such triples. There are at most $`(Q^2 L)^3`$ triples, and Markov's inequality on the number that vanish at all samples ends the proof. $`\square`$

This is the count in the proof of Theorem 5.3 of Bloemen and Garreta, carried to tuples of columns and to samples $`(\zeta, \varphi)`$. The method goes back to the proof of Theorem 4.1 of [DEEP-FRI (Ben-Sasson, Goldberg, Kopparty and Saraf, 2019)](https://arxiv.org/abs/1903.12243).

**Lemma 5 (near).** If $`L`$ bounds $`\mathsf{List}_{j-1}`$, the draw fails the second clause of *good* with chance at most $`\varepsilon_{\mathrm{near}}`$.<sup>Lean</sup>

*Proof.* Two near tuples meet at least three common samples, where both halves' sums agree. For two distinct tuples one of the two differences $`\sum_\iota \varphi^\iota (G_{i,\iota} + G'_{i,\iota})(\zeta)`$ is a non-zero polynomial of total degree below $`D + J`$. Take a union over the $`\binom{L}{2}`$ pairs of tuples and the $`\binom{5}{2}`$ pairs of missed samples. $`\square`$

The step varies the out-of-domain lemmas of [STIR (Arnon, Chiesa, Fenzi and Yogev, 2024)](https://eprint.iacr.org/2024/390), Lemma 4.5, and [WHIR (Arnon, Chiesa, Fenzi and Yogev, 2024)](https://eprint.iacr.org/2024/1586), Lemma 4.24, which draw several samples and ask that each pair differ at one of them.

**Lemma 6 (far).** Let the $`\zeta_s`$ be distinct. For a far tuple $`(G_0, G_1)`$, at most one pair $`(u, u')`$ with $`u \ne 1`$ makes $`\langle (1+u)G_0 + (u + u'Z) G_1 \rangle_s = V_s`$ for all $`s`$.<sup>Lean</sup>

*Proof.* At a missed sample let $`\mathit{gap}_i = \langle G_i \rangle_s + B_{i,s}`$, not both zero. The new gap is $`(1+u) \mathit{gap}_0 + (u + u'\zeta_s) \mathit{gap}_1 = (1+u)(\mathit{gap}_0 + \alpha(\zeta_s) \mathit{gap}_1)`$. It is zero only if $`\mathit{gap}_1 \ne 0`$ and $`\alpha(\zeta_s) = \mathit{gap}_0/\mathit{gap}_1`$. A far tuple misses at least two samples, at distinct points. Two values of the affine function $`\alpha`$ at distinct points fix $`\alpha`$, and so the pair. $`\square`$

This is the step of equation (4.11) of Chiesa and others, taken at a sample in place of a row.

*Weights and claims.* A *weight* $`\Lambda`$ is an $`\mathbb{E}_2`$-linear form $`\Lambda_\iota`$ on polynomials for each column, and $`\Lambda(F) = \sum_\iota \Lambda_\iota(F_\iota)`$. A fold takes $`\Lambda_{0,\iota}`$ and $`\Lambda_{1,\iota}`$ to $`(1+u)\Lambda_{0,\iota} + u \Lambda_{1,\iota}`$. The running claim $`\Gamma`$ says that the committed table has value $`\Gamma`$ under the running weight. The prover sends $`(\Phi_0, \Phi_2, \Psi_0, \Psi_1)`$, and the new claim is $`\Gamma' = \Phi(u) + u' \Psi(u)`$, with $`\Phi(u) = \Phi_0 + u(\Gamma + \Phi_2 + u \Phi_2)`$ and $`\Psi(u) = \Psi_0 + u(\Psi_0 + \Psi_1)`$. A tuple *meets* the running claim if its value under the running weight is $`\Gamma`$.

**Lemma 7 (one tuple).** Let $`(G_0, G_1)`$ miss the running claim, and fix the prover's message. At most $`2Q`$ pairs $`(u, u')`$ make its fold meet the new claim.<sup>Lean</sup>

*Proof.* Under the folded weight the fold has value $`\Phi^\ast(u) + u' \Psi^\ast(u)`$, with $`\Phi^\ast(u) = \sum_\iota ((1+u)\Lambda_{0,\iota} + u\Lambda_{1,\iota})((1+u)G_{0,\iota} + u G_{1,\iota})`$ of degree 2 and $`\Psi^\ast(u) = \sum_\iota ((1+u)\Lambda_{0,\iota} + u\Lambda_{1,\iota})(Z G_{1,\iota})`$ of degree 1. Now $`\Phi^\ast(0) + \Phi^\ast(1) = \Lambda(G) \ne \Gamma = \Phi(0) + \Phi(1)`$, so $`\Phi + \Phi^\ast \ne 0`$. The fold meets the new claim exactly when $`(\Phi + \Phi^\ast)(u) + u'(\Psi + \Psi^\ast)(u) = 0`$. If $`\Psi + \Psi^\ast`$ is zero, at most two values of $`u`$ serve, each with any $`u'`$. Otherwise each $`u`$ off the one root of $`\Psi + \Psi^\ast`$ leaves one $`u'`$, and that root leaves at most $`Q`$. So at most $`2Q`$ pairs serve. $`\square`$

The step joins two results: the linear claims of Chiesa and others, Theorem 5.1, (5.3) to (5.6), which have one weight for both halves, and the sumcheck folding of WHIR, Theorem 5.2, whose coin is a scalar.

**Theorem 8 (fold).** Let the $`\pi_x`$ be distinct, let $`L`$ bound the lists, let the points be good and distinct, and let the near tuple, if any, miss the running claim. Fix the prover's message. Then at most $`2Q + \Omega + L`$ pairs $`(u, u')`$ with $`u \ne 1`$ let a tuple of $`\mathsf{List}_j`$ meet both the new claim and every $`V_s`$.<sup>Lean</sup>

*Proof.* Let $`F`$ be such a tuple. Then $`F/(1+u) \in \mathsf{List}(g_0 + \alpha g_1, a + 1)`$. If $`(\alpha, F/(1+u))`$ is a pretender, it is consistent, since $`\langle F \rangle_s = V_s = (1+u)(B_{0,s} + \alpha(\zeta_s) B_{1,s})`$, and good points leave fewer than $`\Omega`$ such $`\alpha`$. Otherwise $`F`$ is the fold of a tuple of $`\mathsf{List}_{j-1}`$. Far tuples give at most one pair each (Lemma 6), so at most $`L`$. The near tuple gives at most $`2Q`$ (Lemma 7). $`\square`$

A fold, taken together with the next draw of points in the same round, thus errs with probability $`(2Q + \Omega + L)/Q^2 + \varepsilon_{\mathrm{pts}}`$. Charging the claim's $`2Q`$ pairs to every tuple of the list instead gives $`(\Omega + 2QL)/Q^2`$. After 16 bits of grinding, that is 126.87 to 134.82 bits, as opposed to 142.19 for the fold.<sup>[computed](../code/calc/aggregate/round-errors.py)</sup> Splitting near from far tuples is therefore worth 7.37 to 15.31 bits.

## 4. The running weight

The weight of a level has two parts. One is the weight that the level starts with, folded so far. It reads only the first $`2^\nu`$ coefficients of each column, that is, the table of a tuple. The other part has one entry $`(w, \zeta, \varphi)`$ for each merged sample. An entry puts $`w \varphi^\iota \mathsf{bas}_\jmath(\zeta)`$ on coefficient $`\jmath \le D`$ of column $`\iota`$, so that it gives a tuple the value $`w \langle F \rangle`$ at $`(\zeta, \varphi)`$.

- *Merge.* After fold $`j \lt e`$ the prover sends the next halves, and the verifier draws five coins $`y_s`$ after a nonce of 14 bits. The claim gains $`\sum_s y_s V_s`$, and the entries $`(y_s, \zeta_s, \varphi_s)`$ are added to the weight.
- *Fold.* A fold that pairs column $`\iota`$ with $`\iota + J`$ takes an entry's weights $`w \varphi^\iota \mathsf{bas}_\jmath(\zeta)`$ and $`w \varphi^{\iota+J} \mathsf{bas}_\jmath(\zeta)`$ to $`w(1 + u + u\varphi^J)\varphi^\iota \mathsf{bas}_\jmath(\zeta)`$. So the verifier multiplies $`w`$ by $`1 + u + u\varphi^J`$.
- *Overflow.* After the level's last fold one polynomial of degree at most $`2^\nu - 1 + e`$ is left. It is $`\mathsf{Enc}(W') + \mathsf{Over}`$, where $`W'`$ is the table of $`2^\nu`$ coefficients that the next level commits, and $`\mathsf{Over} = \mathsf{sp}_\nu \sum_{\jmath \lt e} o_\jmath \mathsf{bas}_\jmath`$ holds the $`e`$ coefficients above, which the prover sends. This uses $`e \le 2^\nu`$, so that $`\mathsf{bas}_{2^\nu + \jmath} = \mathsf{sp}_\nu \mathsf{bas}_\jmath`$. Adding $`w \mathsf{Over}(\zeta)`$ for each entry moves the claim onto $`W'`$ alone.
- *The end.* The later rounds fold each entry's weight on $`W'`$ as any other weight. At the final point $`\mathsf{pt}`$ it is $`w \prod_{i \lt \nu} (1 + \mathsf{pt}_i + \mathsf{pt}_i \mathsf{sp}_i(\zeta))`$, which the verifier computes.

**Lemma 9 (weights).** A merge adds to each tuple's gap (its value plus the claim) its gaps at the samples, times the coins. The verifier's factor folds each entry as the fold folds weights. The overflow step keeps the gap of $`\mathsf{Enc}(W') + \mathsf{Over}`$ as the gap of $`W'`$. The last weight that the verifier computes is the true weight of the last claim.<sup>Lean</sup>

*Proof.* Each item is the computation above. The last holds because every part of the weight is affine in each coordinate, and a sumcheck round folds an affine function $`\chi`$ by $`(1+u)\chi(0) + u \chi(1) = \chi(u)`$. $`\square`$

## 5. The steps before the opening

The outer relation asks of a table $`W \in \mathbb{K}^{2^{\nu_W}}`$, zero from position $`\mathit{top}`$ on, that:
1. each plain row $`x`$ has $`(\mathsf{R}_0 W)_x (\mathsf{R}_1 W)_x = (\mathsf{R}_2 W)_x`$;
2. each group of 16 rows has $`\sum (\mathsf{R}_0 W)_x (\mathsf{R}_1 W)_x = \sum (\mathsf{R}_2 W)_x`$;
3. each linear row has $`(\mathsf{R}_3 W)_x = 0`$;
4. the statement's region holds the statement;
5. each hash unit holds one call of the 12-round permutation with its state after six rounds, and each AND slot holds its ANDs.

The matrices $`\mathsf{R}_i`$ have entries in $`\mathbb{E}_4`$, and $`m`$ is the number of row coordinates. The verifier's steps 3 to 6 ([specification, section 7](../specs/aggregate-proof-system.md)) reduce items 5, 1 to 3 and 4, in that order, to one linear claim on $`W`$ that the opening checks.

Step 3 ends with a point $`\mathsf{rp}`$ and 64 *slices* $`\mathsf{sl}_z`$. Slice $`z`$ is true if it is the multilinear extension, at $`\mathsf{rp}`$, of the table of bit $`z`$ of each word of $`W`$.

**Lemma 10 (Keccak layers).** If $`W`$ breaks item 5, then step 3 hands on false slices or refuses, unless a round leaves doom. The top point errs with $`(13 + \nu_f)/Q`$, where $`\nu_f`$ (15 or 17) counts the coordinates of the units and one for their two halves. Every other round errs with its degree over $`Q`$: 2 or 3 for a sumcheck round, 5 for a layer's close, 2 for a column round of the linear check.<sup>proof</sup>

[A separate file](aggregate-rounds-layers.md) holds its proof.

**Lemma 11 (switch).** True slices $`\mathsf{sl}_z`$ give $`\sum_z X^z \mathrm{Fr}^i(\mathsf{sl}_z) = \tilde W(\mathrm{Fr}^i(\mathsf{rp}))`$ for each $`i \lt 64`$, where $`\mathrm{Fr}`$ squares. False slices leave a non-zero multilinear gap in the six coordinates of the switch's coin, so the ring switch errs with $`6/Q`$.<sup>Lean</sup>

*Proof.* Squaring fixes bits and commutes with $`\mathrm{eq}`$. For gaps $`\mathit{gap}_z`$ the $`i`$-th sum moves by $`(\sum_z \mathit{gap}_z Y^z)^{2^i}`$ at $`Y = X^{2^{-i}}`$, the $`i`$-th conjugate of $`X`$ backwards. That polynomial has degree at most 63, and the 64 conjugates of $`X`$ in $`\mathbb{K}`$ differ, so one sum moves. $`\square`$

The ring switch is that of [Diamond and Posen, 2024](https://eprint.iacr.org/2024/504), in the simpler form that [Flock (Bünz, Rothblum and Wang, 2026)](https://eprint.iacr.org/2026/1329) describes.

**Lemma 12 (rows).** Write $`\mathsf{pr}_\upsilon = \mathsf{pr}^0 + \upsilon \mathsf{pr}^1`$, where $`\mathsf{pr}^0`$ and $`\mathsf{pr}^1`$ give the two coordinates of an element of $`\mathbb{E}_4`$ over $`\mathbb{E}_2`$; the map is $`\mathbb{E}_2`$-linear.
- (a) If $`W`$ breaks item 1 or 2, the batched rows $`\sum_x w(x) \mathsf{pr}_\upsilon((\mathsf{R}_0 W)_x (\mathsf{R}_1 W)_x + (\mathsf{R}_2 W)_x)`$ form a non-zero polynomial over $`\mathbb{E}_2`$ of total degree at most $`m + 1`$ in the row point and $`\upsilon`$. Here $`w(x)`$ is $`\mathrm{eq}`$ of the row point and $`x`$, with the low four coordinates left out on the rows of a group.
- (b) Each true round polynomial has coefficients in $`\mathbb{E}_2`$ and degree at most 2 on the high coordinates and 3 on the low five.
- (c) A non-zero multilinear $`(\mathsf{R}_3 W)^\sim`$ becomes zero at one more coordinate for at most one value.
- (d) False values of $`(\mathsf{R}_j W)^\sim`$ at the row point leave a non-zero gap of total degree at most 3 in the selector and the map's coin.

The switch's coin, the row point and $`\upsilon`$ come in one draw, so Lemma 11 and part (a) give that round $`(m + 7)/Q`$. With the one value that (c) adds for the linear rows, the row rounds err with $`3/Q`$ and $`4/Q`$.<sup>Lean</sup>

*Proof.* Each sum in (a) is multilinear in the row point. At Boolean points its values are the errors of single rows or groups, so it is non-zero over $`\mathbb{E}_4`$. Writing each coefficient by its two coordinates over $`\mathbb{E}_2`$ gives $`Y_0 + \upsilon Y_1`$ with $`Y_0`$ or $`Y_1`$ non-zero, a non-zero polynomial in the row point and $`\upsilon`$. On a high coordinate the round is sent without the weight's factor for that coordinate, so it is a product of two multilinear factors, of degree 2. On the low five the weight stays inside, which gives degree 3. The coefficients lie in $`\mathbb{E}_2`$ because $`\mathsf{pr}_\upsilon`$ is $`\mathbb{E}_2`$-linear. Parts (c) and (d) count roots in the same way. $`\square`$

**Lemma 13 (batching).** One draw gives the selector, the map's coin, a point of $`\mathit{sl}`$ coordinates for the statement (which has at most $`2^{\mathit{sl}}`$ words), and two coins $`m_1`$ and $`m_2`$. After it the near tuple's table has the gap $`\mathit{gap}_1 + m_1 \mathit{gap}_2 + m_2 \mathit{gap}_3`$, from switch, rows and statement. $`\mathit{gap}_1`$ and the gaps inside $`\mathit{gap}_2`$ and $`\mathit{gap}_3`$ are fixed before the draw, and one of the three is non-zero. $`\mathit{gap}_2`$ is multilinear in the selector and the map's coin, and $`\mathit{gap}_3`$ is multilinear in the point. So the gap is a non-zero polynomial that is affine in each of the $`\mathit{sl} + 5`$ coordinates of the draw, and this round errs with at most $`(\mathit{sl} + 5)/Q`$.<sup>Lean</sup>

*Proof.* The coins $`m_1`$ and $`m_2`$ keep the three parts apart, so the gap is non-zero as a polynomial, and a non-zero polynomial vanishes at a uniform point with chance at most its total degree over $`Q`$. $`\square`$

## 6. Theorem 1 and its proof

**Conditions.** At each level $`i`$ of a system the conditions are $`(A_i - 1)^2 \gt M_i D_i`$, $`A_i + e_i \le M_i`$, $`1 \le e_i \le 2^{\nu_i}`$, $`\nu_i + \mathrm{rate}_i \le 27`$, and grinding values with at most 56 whole bits and fewer than eight eighths. The hash units of a system must lie in banks of $`2^{\mathit{lu}}`$ that fit the table, with $`\mathit{lu} \ge 4`$ and $`\mathit{lu} + 6 \le \nu_W \le 29`$. $`2^{\mathit{sl}}`$ must divide $`\mathit{top}`$, and the first level's columns end at $`\mathit{top}`$. These appear in Lean as [`Lv.Ok`](../lean/Aggregate/Outer/Statement/Opening.lean), [`Fits`](../lean/Aggregate/Outer/Statement/Keccak.lean), [`Ok`](../lean/Aggregate/Outer/Statement/Constraints.lean) and [`Commits`](../lean/Aggregate/Outer/Statement/Verifier.lean). The same definitions also require every list size to reach the list bound and keep the statement, the tables and the banks inside their ranges, and Lean checks them for each pinned system. Each line of Table 1 must be at most $`\kappa = 2^{-142}`$. Every one of these holds for the twelve pinned systems.<sup>Lean: [levels](../lean/Aggregate/Outer/Proof/Systems/Top.lean#L23 "Aggregate.Iop.Mod.Systems.levels_all"), [layouts](../lean/Aggregate/Outer/Proof/Systems/Top.lean#L25 "Aggregate.Iop.Mod.Systems.pins_ok")</sup>

Let $`\mathsf{Ext}`$ decode the first commitment at agreement $`A_0 - 1`$, test the table of each tuple of the list, and return a witness if one is there.

**Theorem 1.** For each of the twelve pinned systems, and for any matrices and any statement of at most $`2^{\mathit{sl}}`$ words, the outer IOP has round-by-round knowledge error $`\kappa`$ with $`\mathsf{Ext}`$. $`\mathsf{Ext}`$ succeeds on an honest first commitment.<sup>Lean</sup>

The list $`\mathcal{L}_0`$ of the first commitment holds tuples over $`\mathbb{K}`$ that are zero in the uncommitted columns (Lemma 2). A prefix is *doomed* in these cases.
- It ends before the first challenge after the first commitment.
- A test in it failed.
- $`\mathcal{L}_0`$ holds no witness, and one of four states holds.
  - (W) Up to the batching round, the points are good. For the values sent, or for any values before they are sent, the near tuple of $`\mathcal{L}_0`$, if any, has a false pending claim: a broken item that no round has reduced yet, a false running claim of step 3 or 5 while that step runs, a false slice before the switch's coin or a false switched sum after it, linear rows that stay non-zero at the row coordinates drawn so far, a false row value or a wrong statement region.
  - (F) Before a fold's draw, the points are good, and the near tuple, if any, misses the running claim.
  - (M) After a fold's draw, the next points, if drawn, are good, and each tuple of the new list misses the running claim or some $`V_s`$.
  - (E) After the last level's queries, the sent last table, folded so far, misses the claim, or a queried row does not fold to $`\mathsf{Enc}(W') + \mathsf{Over}`$ at that row.

*Proof.* A prover message changes a claim only by terms of that message, so it keeps each state. At the first challenge after the first commitment, $`\mathsf{Ext}`$ finds a witness if $`\mathcal{L}_0`$ holds one. Otherwise each round leaves doom with these chances.

- *First points.* They follow the level's Merkle root, so the word is fixed, and they are good except with $`\varepsilon_{\mathrm{pts}}`$ (Lemmas 4 and 5). Good points leave at most one near tuple, for any values.
- *Steps 3 to 6* run for the near tuple's table alone, by Lemmas 10 to 13, with the degrees of Table 1. Every other tuple already misses a sample.
- *A fold* takes (F) to (M) except with $`(2Q + \Omega + L)/Q^2 + \varepsilon_{\mathrm{pts}}`$ (Theorem 8, with the next points).
- *A merge.* The halves fix the near tuple of the new points before the coins. By (M) it misses the claim or some $`V_s`$, so its new gap is a non-zero affine form in the coins, which costs $`1/Q`$.
- *Queries and their coins.* The overflow and the next table are fixed before the round. Let $`W'`$ be the table of the next level's near tuple and $`F = \mathsf{Enc}(W') + \mathsf{Over}`$. If $`F`$ lies in the current list, it misses the claim or some $`V_s`$, and the gap is again a non-zero affine form in the coins. Otherwise $`F`$ agrees with the folded word on at most $`A + e - 2`$ rows, so all queries land there with chance at most $`((A + e - 2)/M)^{\mathit{qu}}`$; else some queried value is false and has a coin $`y'_h`$ of its own. At the last level the sent last table takes $`W'`$'s place. At that level alone the verifier rebuilds each queried row's first element so that the row folds to $`\mathsf{Enc}(W') + \mathsf{Over}`$ there. This needs the first element's coefficient, the product of $`1 + u`$ over the level's folds, which is not zero because each $`u \ne 1`$. The level's Merkle commitment must then hold the rebuilt row.
- *The end.* The final rounds are sumcheck rounds of degree 2. By Lemma 9 the verifier's weight is true, so a false claim fails the last test.

An honest first commitment puts its own table in $`\mathcal{L}_0`$. $`\square`$

The decoder, run here to depth $`D_0 + 1`$ on every path, is Guruswami and Sudan's list decoder (IEEE Transactions on Information Theory 45(6), 1999) with Koetter's interpolation and Roth and Ruckenstein's root search (both in McEliece's IPN Progress Report 42-153, 2003). It returns every tuple of the list and needs no randomness.<sup>[Lean](../lean/Aggregate/Outer/Main.lean#L46 "Aggregate.Outer.decoder")</sup> At 64 columns a written routine (`Aggregate.Decoder.written` with `Aggregate.Outer.rounds`) makes at most $`2^{79.81}`$ field products,<sup>[Lean](../lean/Aggregate/Decoder/Main.lean)</sup> which at $`2^{15}`$ gates for each product is $`2^{94.81}`$ gates. The routine multiplies in $`\mathbb{K}`$, and a schoolbook product there needs $`64^2 + 63^2 \lt 2^{13}`$ gates before reduction. Such a product at 128 bits, with $`128^2 + 127^2`$ gates, also stays within that price, and a Karatsuba product at 256 bits takes $`2^{15.1}`$, both counted before reduction.<sup>estimated; [computed](../code/calc/aggregate/reduction-costs.py)</sup> A root search that halts at the first root of each path drops tuples from the list.

## 7. The pinned parameters

Table 1 lists each kind of round of an outer proof, with the least line over the twelve systems, rounded down.

**Table 1. The rounds of an outer proof, in bits after grinding**<sup>[computed](../code/calc/aggregate/round-errors.py)</sup>

| Round | Error before grinding | Grinding bits | Least line |
|-|-|-|-|
| first points of a level | $`\varepsilon_{\mathrm{pts}}`$ | none | 151.55 |
| top point of the Keccak layers | $`28/Q`$ or $`30/Q`$ | 19 | 142.09 |
| sumcheck rounds of degree 2 (layers, linear check, final rounds) | $`2/Q`$ | 15 | 142.00 |
| sumcheck rounds of degree 3 (layers) | $`3/Q`$ | 16 | 142.41 |
| a layer's close | $`5/Q`$ | 17 | 142.67 |
| ring switch and row point | $`(m + 7)/Q`$ | 19 | 142.19 |
| row rounds, high and low coordinates | $`3/Q`$, $`4/Q`$ | 16 | 142.41, 142.00 |
| batching | $`(\mathit{sl} + 5)/Q`$ | 17.75 to 18 | 142.05 |
| a fold, with the next points | $`(2Q + \Omega + L)/Q^2 + \varepsilon_{\mathrm{pts}}`$ | 16 | 142.19 |
| a merge | $`1/Q`$ | 14 | 142.00 |
| queries and their coins | $`((A+e-2)/M)^{\mathit{qu}} + 1/Q`$ | 18.75 to 27.75 | 142.00 |

A check has 219 rounds with one inner proof or 241 with four. Their lines sum to at most $`195.28\kappa`$ or $`215.02\kappa`$, rounded up.

Table 2 lists the 17 distinct levels of the twelve systems. Systems are named by their system byte, the first byte of an aggregate. $`A`$ is an analysis parameter: the largest at which the query round keeps 142.001 bits. The first level's queries and grinding also keep the decoder's count under $`2^{95}`$ gates.

**Table 2. Levels of the outer proofs**<sup>[computed](../code/calc/aggregate/round-errors.py)</sup>

| Variables left | Folds | Rate | Queries | Query grinding | $`A`$ | $`L`$ | First points | Fold | Query line | Systems |
|-|-|-|-|-|-|-|-|-|-|-|
| 16 | 6 | $`2^{-9}`$ | 26 | 26.37 | 1,538,342 | 295 | 151.55 | 142.19 | 142.001 | 20, 28, 52 |
| 16 | 6 | $`2^{-8}`$ | 30 | 23.12 | 1,076,211 | 289 | 151.64 | 142.19 | 142.001 | 22, 30, 54 |
| 14 | 6 | $`2^{-11}`$ | 21 | 27.75 | 772,707 | 538 | 158.93 | 142.19 | 142.001 | 16, 24 |
| 14 | 6 | $`2^{-11}`$ | 22 | 22.37 | 774,219 | 513 | 159.14 | 142.19 | 142.001 | 48 |
| 14 | 6 | $`2^{-9}`$ | 27 | 21.37 | 379,079 | 489 | 159.35 | 142.19 | 142.001 | 50 |
| 14 | 6 | $`2^{-8}`$ | 30 | 22.63 | 265,977 | 522 | 159.06 | 142.19 | 142.001 | 18, 26 |
| 12 | 4 | $`2^{-13}`$ | 18 | 25.12 | 372,557 | 9,825 | 156.36 | 142.19 | 142.001 | 20, 52 |
| 12 | 4 | $`2^{-12}`$ | 20 | 22.12 | 263,266 | 8,072 | 157.21 | 142.19 | 142.001 | 28 |
| 12 | 4 | $`2^{-10}`$ | 24 | 22.12 | 131,538 | 4,880 | 159.39 | 142.19 | 142.001 | 22, 30, 54 |
| 9 | 5 | $`2^{-16}`$ | 15 | 22.12 | 131,818 | 71,481 | 162.51 | 142.19 | 142.001 | 48 |
| 9 | 5 | $`2^{-15}`$ | 16 | 22.12 | 93,175 | 63,839 | 163.00 | 142.19 | 142.001 | 16, 24 |
| 9 | 5 | $`2^{-14}`$ | 17 | 23.12 | 65,870 | 53,729 | 163.75 | 142.19 | 142.001 | 50 |
| 9 | 5 | $`2^{-13}`$ | 19 | 18.75 | 46,671 | 13,999 | 169.57 | 142.19 | 142.001 | 18, 26 |
| 8 | 4 | $`2^{-16}`$ | 15 | 22.25 | 66,283 | 23,074 | 172.38 | 142.19 | 142.001 | 28, 52 |
| 8 | 4 | $`2^{-15}`$ | 16 | 22.25 | 46,835 | 18,807 | 173.26 | 142.19 | 142.001 | 20 |
| 8 | 4 | $`2^{-14}`$ | 17 | 23.25 | 33,099 | 15,048 | 174.23 | 142.19 | 142.001 | 22, 54 |
| 8 | 4 | $`2^{-13}`$ | 19 | 18.75 | 23,335 | 36,850 | 170.35 | 142.19 | 142.001 | 30 |

Working in exact fractions, the [script](../code/calc/aggregate/round-errors.py) recomputes all figures of both tables from the pinned parameters. Each system misses $`2^{-142}`$ after any one of the following changes:

- one query fewer at any level;
- an eighth of a bit less of query grinding;
- a drop from five samples to four (39.5 to 54.2 bits at the first points);
- 15 bits of grinding for a fold, or 13 for a merge.

At every agreement where the first points and the folds still meet the target, one query fewer fails. An eighth of a bit less of query grinding at each level after the first fails there as well. Consider a scalar fold at the same lengths and agreement, with 16 bits of grinding. By the count of bad challenges that the inner proof uses, it reaches 82.86 to 97.72 bits.<sup>[computed](../code/calc/aggregate/round-errors.py)</sup>

## 8. The fold of claims

Each inner proof leaves five deferred evaluation claims on fixed tables and a sixth on the table of its messages. The outer circuit folds the $`I = 6`$ or $`24`$ claims $`(\mathsf{pt}_i, \mathsf{val}_i)`$, $`0 \le i \lt I`$, into one, under the inner hash, and the final verifier checks that one. Deferring checks into one claim that is decided once is the idea of accumulation schemes ([Bünz, Chiesa, Mishra and Spooner, 2020](https://eprint.iacr.org/2020/499)), which formalize an approach of [Bowe, Grigg and Hopwood, 2019](https://eprint.iacr.org/2019/1021). The table $`\mathsf{Tab}`$ is multilinear over $`\mathbb{E}_4`$. Every claim's point holds the same Boolean constants on the same set of coordinates. The fold absorbs all claims, draws $`y`$, and runs one sumcheck round on each free coordinate for $`\sum_i y^i \mathrm{eq}(\mathsf{pt}_i, \cdot) \mathsf{Tab}(\cdot)`$, ending with one claim.

**Theorem 2.** If the tables are fixed before $`y`$ and some claim is false, the fold leaves doom with chance at most $`(I - 1)/2^{256}`$ at $`y`$ and $`2/2^{256}`$ a round. That is $`2^{-253.67}`$ and $`2^{-251.47}`$ at $`I = 6`$ and 24, and $`2^{-255}`$ a round. A list of true claims folds to a true claim.<sup>Lean</sup>

*Proof.* Two distinct lists of values agree on $`\sum_{i \lt I} y^i \mathsf{val}_i`$ for at most $`I - 1`$ values of $`y`$. The constant coordinates need no round: at a point that holds them, $`\mathsf{Tab}`$ is the table on that subcube, and $`\mathrm{eq}`$ of a Boolean constant with itself is 1. Each round is a sumcheck round of a quadratic, and the last test is exact. $`\square`$

The sixth claim is true if and only if its value is the messages' table at its point, and it leaves the other five unchanged. This holds because the messages' table has a place of its own among the system's sixteen tables, where the fixed tables hold a single entry, in a column above the columns of the messages' table. Lean takes this placement as a premise ([`KeyOk`](../lean/Aggregate/Outer/Statement/MessageClaim.lean)), which [follows](../lean/Aggregate/Circuit/Proof/Fidelity/ModTie.lean#L50 "Aggregate.Iop.Mod.Fidelity.End.stack_sound") from one of the tests on the pinned lists (section 10).<sup>Lean</sup> That the tables are fixed before $`y`$ rests on the hashes of the message lists, which the fold absorbs first. The compiled argument is in [the aggregate's proof](aggregate.md).

## 9. The inner proof

The inner proof is specified in [its own file](../specs/aggregate-inner-proof.md). It has three sizes, with $`2^{\nu_s} = 256`$, 1,024 or 4,096 slots. A table of slots is *good* for a list of keys, a bitmap and a list of messages if two things hold. Each slot $`j`$ from 64 to 63 plus the bitmap's weight satisfies the slot circuit on row $`j`$ of the messages, and its ring equations hold against the key of the $`(j - 64)`$-th set index. And the 107 digest sums over these slots modulo $`q`$ and modulo $`q' = 8{,}257{,}537`$ equal the values in the 64 spare slots, whose high bit planes equal the digest words that the statement shows.

**Theorem 3.** Let an honest registration build the commitment to the list of keys, and let the list of messages have the bitmap's weight. Fix the word of the slots' commitment. Let no table of its list be good. Then the prefix that ends with that commitment is doomed, and a prover message keeps doom. Each round of the inner IOP leaves doom with chance at most $`2^{-218}`$, and a doomed end is refused or leaves a false claim.<sup>Lean</sup>

*The doomed set.* Each of the three commitments has a list at its group's agreement, of at most $`L_0`$, $`L_1`$ and $`L_1`$ tables, and a listed table of the second group restricts to listed tables of the second and third commitments. A prefix is doomed if a test whose inputs it fixes fails, or if two things hold. Each sample drawn so far, the outside samples among them, gives distinct values to distinct tables of its list. And for every choice of one listed table from each word that stands (the first commitment; the first two; the two groups; in the opening the folded words and levels), some pending claim is false, the samples among them. So from the batching weights to the point of the digest words, and in each query round, only the choice that meets the samples needs a charge, apart from the draws of samples and the coin that merges a query round's claims. Table 3 charges the twists and the other rounds for all pairs.

The native verifier evaluates the six claims that leave, so a doomed end is refused there. An honest table is in its list, so decoding the slots' commitment extracts it. That an honest prover passes, but for a bad draw of coins or a search for a nonce that ends with none, is [a premise on the provers](aggregate-callers.md#5-progress), of which Lean has only a control (section 10). With no hint, the list's first message alone fixes the common challenge of the spare slots. If SampleInBall exceeds its cap there, a prover can [set a hint bit](../specs/moraine-two-layer.md#10-proving) in them. With SHAKE read as uniform, this case has chance below $`2^{-140}`$ for each first message fixed apart from SHAKE.<sup>[computed](../code/calc/aggregate/spec-numbers.py)</sup>

Table 3 gives the rounds, each with the reason for its line. $`\varepsilon_0 \lt 2^{-206.987}`$ and $`\varepsilon_1 \lt 2^{-206.795}`$ are the largest masses of one challenge in $`\mathbb{F}_{q}[\mathrm{x}]/(\mathrm{x}^9-2)`$ and in $`\mathbb{F}_{q'}[\mathrm{x}]/(\mathrm{x}^9-2)`$, where a challenge takes a uniform 46-bit integer for each coordinate; $`\mathrm{x}^9 - 2`$ is irreducible modulo both primes. The lists of the two groups hold at most $`L_0 = 40`$ and $`L_1 = 37`$ tables with 256 or 1,024 slots, and 25 and 30 with 4,096. Where the table gives one figure, it is the least of the three sizes.

**Table 3. The rounds of an inner proof, in bits, with 256, 1,024 and 4,096 slots**<sup>[computed](../code/calc/aggregate/round-errors.py)</sup>

| Round | Why it errs so little | Bits |
|-|-|-|
| samples of the three commitments | two listed tables differ by a non-zero multilinear polynomial, which vanishes at a point of independent coordinates for few draws; charged for all pairs of each list | 240.79, 240.71, 241.60 |
| batching weights and slot point | a false digest row leaves a non-zero polynomial of degree at most 113 modulo $`q`$, or one with at most 107 roots modulo $`q'`$; a false ring row leaves one of total degree at most 18; 18 bits of grinding | 218.05 |
| ring point | the numerator less $`(X^{256}+1)`$ times the quotient has degree at most 511; 21 bits | 218.79 |
| slot rounds; key-side weights | degrees 3 and 17; 13 and 16 bits | 218.40; 218.89 |
| queries to the key list | $`((2^{\nu_s + 6} - 1)/2^{22})^{\mathit{qu}} + \mathit{qu} \varepsilon_1`$: the key list is an exact codeword, so a wrong fold agrees on at most $`2^{\nu_s + 6} - 1`$ of the $`2^{22}`$ positions; 25, 34 or 50 queries in strata, with 19, 17 or 19 bits | 218.70, 218.44, 218.46 |
| rounds over the key list | degree 2; 13 bits | 218.79 |
| exponent bases | two sides of a row below $`2^{59}`$ (or $`2^{60} + 2^{42}`$) that differ pass with chance about that width over $`2^{256}`$; a false count of slots passes the test on the bitmap's weight for at most $`2 \cdot 2^{\nu_s}`$ values of its challenge; 22 or 23 bits | 218.99 |
| twists of cells and of the link | degrees $`2^{22}`$ and $`2^{23}`$, charged for all pairs of listed tables | 222.46 at least |
| point of the digest words | a table on 15 variables, at a point whose coordinates are the powers $`y, y^2, y^4, \ldots`$ of one challenge | 241.00 |
| other rounds | degree at most 127, charged for all pairs | 238.47 at least |
| batching of claims; ring switch | 9 claims; distinct monomials of degree below $`2^{32} + 2^{31}`$, charged for the larger list | 247.50 at least; 218.09 at least |
| folds and the entry of the second group | fewer than $`8M(\varpi + 1/2)^3/(3\varrho_d)`$ exceptional challenges with $`\varrho_d = (2^\nu - 1)/M`$, list parameter $`\varpi \ge 3`$, $`\nu \ge 3`$, rate at most $`1/2`$ and agreement between $`(1 + 1/(2\varpi))\sqrt{M(2^\nu - 1)}`$ and $`M`$, plus $`2L`$ for the claim; where the second group enters, $`9 L_1`$ or $`L L_1`$ more | 218.31 at least |
| outside samples | $`L^2 2^{\mathit{tot}-1}/2^{256}`$, where the level's table has $`\mathit{tot}`$ variables | 227.91 at least |
| queries | the largest over the queried sets of $`((a - 1)/M)^{\mathit{qu}}`$, plus $`L'(\mathit{qu}' + 1)/2^{256}`$, with $`a`$ and $`\mathit{qu}`$ a set's agreement and queries, $`L'`$ the next level's list bound (1 at the last level) and $`\mathit{qu}'`$ all queries of the round; 16, 12 and 13 or 14 bits (20, 16 and 16 with 4,096 slots) | 218.10 at least |
| final rounds | degree 2 | 255.00 |

The first term of the fold line matches [Dao, Kominers and Thaler, 2026](https://eprint.iacr.org/2026/2056), Theorem 5.12, equation (68). Their Corollary 7.7 carries it to interleaved words of any width, and Lean proves the same count for any number of columns.<sup>Lean</sup> The term $`2L`$ is the term for the claim in WHIR's Theorem 5.2, counted at the round polynomial's degree 2. The terms for the outside samples and the queries are also that theorem's. The 114 fixed weights of the Boolean zerocheck are independent over $`\mathrm{GF}(2)`$, which fixing those coordinates needs.<sup>Lean</sup> A word that the circuit reads and no row constrains would void the theorem. So the meaning of the slot circuit and the wiring of the arithmetic table are theorems of their own, proved on the pinned tables.<sup>Lean</sup>

## 10. What does Lean cover?

Every statement marked Lean has a proof in Lean 4 with Mathlib that uses no axioms beyond the standard three. The theorems live in [Outer/Main.lean](../lean/Aggregate/Outer/Main.lean) and [Inner/Main.lean](../lean/Aggregate/Inner/Main.lean):

| Here | Theorem |
|-|-|
| Lemmas 1 and 3 to 6, Theorem 8 (Lemma 7 is a step of its proof) | `Aggregate.Outer.foldLemmas` |
| The opening (Lemma 9 is a step of its proof) | `Aggregate.Outer.opening` |
| Lemma 10, as one bound $`2^{-14}/Q`$ on each round after its grinding (the degrees are steps of its proof) | `Aggregate.Outer.keccakLayers` |
| Lemmas 11 to 13 | `Aggregate.Outer.rowChecks` |
| Theorem 1; its decoder | `Aggregate.Outer.verifier`, `rounds`; `decoder` |
| Theorem 2; the claim on messages | `Aggregate.Outer.claimFold`; `messageClaim`, `messageJoins` |
| Theorem 3; Table 3 | `Aggregate.InnerProof.verifier`, `rounds`; `errors`, `ringCheck` |

- **Covered:** the list bound; the lemmas of section 3 and Theorem 8 (Lemma 4 for any number of samples, Lemma 5 for two or more, with rows at distinct points and one bound $`L`$ common to every list); the running weight; the Keccak layers, the ring switch, the rows and the batching; Theorem 1, decoder included, at each of the twelve systems over the pinned fields and points; Theorem 2 with the claim on messages; Theorem 3 at the three pinned sizes, on the pinned tables; and, through exact arithmetic in the kernel, that every line of Tables 1 to 3 meets its target and that the figures of Theorem 2 are right to the digit.
- **Outside:**
  - The decoder's cost is the number of products in a written routine. It ignores that routine's sums, memory and tests.
  - [A premise on the provers](aggregate-callers.md#5-progress) states that an honest prover passes, unless the draw of coins is bad or a search for a nonce ends with none. Lean holds only a control for it (section 9): on an honest table some prover passes each round with probability above $`2^{-24}`$.<sup>[Lean](../lean/Aggregate/Inner/Statement/Pinned.lean)</sup>
  - [The refinement proof, code to model](../lean/ties/Refine/Aggregate/Main.lean) proves that the Rust verifier runs the outer listing, for the verifier's default build and given the tables in the tree. The verifier's vector kernels have only been tested.
  - [Three tests](aggregate.md#10-what-lean-covers) support the claim that the recorded circuits are in the pinned lists of terms. [A program](../lean/run/aggregate-lists.sh) runs them on the lists, and [a script](../lean/run/aggregate-kernel.sh) passes them to the kernel. The theorems about the circuits, for example [`fidelity`](../lean/Aggregate/Built/Main.lean#L15 "Aggregate.Built.fidelity"), have those tests as a premise ([premises on lists](../lean/BOUNDS.md#premises-that-a-program-tests)).
  - The slot circuit reads at most 264 bytes for SampleInBall, or 136 when the message is longer than 71 bytes, and so does not accept some valid signatures. In the form for unregistered keys, the model's table has 1,008 streams of 8,600 draws, and if any of them runs short the adversary loses ([bound](../lean/BOUNDS.md#s1)).
  - [The aggregate's proof](aggregate.md) deals with hashing, Merkle commitments and quantum queries.

## 11. The flat proof at category 1

[Flat Moraine](../specs/moraine-flat.md) places different rounds before the same opening. A single commitment holds the slots. Ring rounds over an extension of $`\mathbb{F}_q`$, the link in the exponent and the Boolean half reduce the relation to one claim on its bits. Every binary coin is drawn from $`\mathbb{E}_2`$. The link must draw its bases from $`\mathbb{E}_4`$, as two exponents below $`2^{64}`$ can agree on $`2^{64}`$ bases. Lemma 14 lets its rounds take *coins from a subfield*, with messages that are still elements of $`\mathbb{E}_2`$. The coins of a sumcheck may come from a ring over which the values form a module ([Bootle, Chiesa and Sotiraki, 2021](https://eprint.iacr.org/2021/333), section 2.1). A random linear map then shortens the messages. Here $`\mathsf{pr}_\upsilon`$ is the map of Lemma 12.

**Lemma 14 (a layer under a map).** Let $`f_0, \ldots, f_{a-1}`$ be multilinear over $`\mathbb{E}_4`$, let $`p`$ be a point over $`\mathbb{E}_2`$, and let $`\Gamma \in \mathbb{E}_4`$ differ from $`\sum_x \mathrm{eq}(p, x) \prod_j f_j(x)`$. Draw $`\upsilon`$, run the sumcheck on $`\mathsf{pr}_\upsilon(\Gamma)`$ with messages and coins in $`\mathbb{E}_2`$ to a point $`p'`$, read $`v_0, \ldots, v_{a-1} \in \mathbb{E}_4`$, test $`\mathsf{pr}_\upsilon(\prod_j v_j)`$ against the claim, and draw $`y \in \mathbb{E}_2^{\log_2 a}`$. Then the test fails or $`\sum_j \mathrm{eq}(y, j) v_j \ne \sum_j \mathrm{eq}(y, j) f_j(p')`$, unless a round leaves doom. The draw of $`\upsilon`$ errs with $`1/Q`$, a round with $`a/Q`$ and the draw of $`y`$ with $`\log_2 a/Q`$.<sup>proof</sup>

*Proof.* A non-zero gap $`\gamma`$ has $`\mathsf{pr}^0(\gamma) + \upsilon \mathsf{pr}^1(\gamma) = 0`$ for at most one $`\upsilon`$. The map is linear over $`\mathbb{E}_2`$, where all points lie, so it takes each true round polynomial to one over $`\mathbb{E}_2`$ of degree at most $`a`$, with the factor $`\mathrm{eq}`$ left out. True values $`v_j`$ fail the test against a false claim. False ones leave a non-zero multilinear polynomial over $`\mathbb{E}_4`$, which vanishes on a share of at most $`\log_2 a/Q`$ of the points over $`\mathbb{E}_2`$. $`\square`$

Each layer needs a coin that no other layer shares, drawn after the values that it must catch. Suppose two layers use the same map. Then one false $`v_j`$ lets a prover move its gap into the kernel, and the next layer starts from a true claim. [A test of the verifier](../code/aggregate/flat-verify/tests/maps.rs) mounts this attack: [the verifier with one map](../code/experiments/attacks-moraine/variants/flat-maps.out) accepts a false root and leaves a true claim on the leaves.

**Theorem 4** (round-by-round error of the flat proof). At each pinned class the flat IOP has round-by-round knowledge error $`2^{-142}`$ with the extractor of Theorem 1, for the relation that [the specification, section 4](../specs/moraine-flat.md#4-what-the-slots-and-the-object-hold) states on the slots' bits.<sup>[Lean](../lean/Aggregate/Flat/Main.lean)</sup> The argument below takes the rounds of the link and of the Boolean half from Table 3.

*Proof.* Replace state (W) of section 6 by (W'): the points are good, and no tuple is near, or the near tuple's table has a false pending claim (ring equation, digest, link row, product, bit, circuit, $`\mu`$ or slice), or a pending claim on a table that the verifier computes is false. The halves are sent before the first ring draw, so the near tuple is fixed from there on. Pending claims read its table alone. Columns that are not sent are zero in each tuple (Lemma 2). A test whose inputs a prefix fixes counts as a test of that prefix, also if the verifier runs it later. In each round pick one false claim. The round leaves doom only if that claim turns true, with the chance in Table 4. From the ring switch on, the proof is that of Theorem 1, whose conditions the levels meet. $`\square`$

**Table 4. The rounds of a flat proof with $`2^n`$ slots and $`2^r`$ link rows, least bits after grinding**<sup>[computed](../code/calc/aggregate/flat-small.py)</sup>

| Round | Error before grinding | Grinding bits | Least line |
|-|-|-|-|
| points on slots; on coefficients | $`n \varepsilon_F`$; $`8 \varepsilon_F + 4095 \varepsilon_{F'}`$ | 8; 8 | 142.66; 142.99 |
| a ring round; one over the digest's field alone | $`2 \varepsilon_F + 2 \varepsilon_{F'}`$; $`2 \varepsilon_{F'}`$ | 6; none | 142.99; 162.99 |
| bases, row point and first map | $`(2^{64} + 10)/2^{256} + (r + 1)/Q`$ | 18 | 142.99 |
| rounds of the link; ends of layers with the next map | at most $`4/Q`$; $`3/Q`$ | 16 | 142.00; 142.41 |
| point of $`\mu`$; zerocheck point; skip point | $`(n + 4)/Q`$; $`(n + 7)/Q`$; $`127/Q`$ | 18; 19; 21 | 142.19; 142.91; 142.01 |
| other rounds of the Boolean half | at most $`4/Q`$ | 16 | 142.00 |
| ring switch | $`6/Q`$ | 17 | 142.41 |
| first points; folds; merges, queries, last rounds | Table 1 | Table 1, but 16.50 to 24.12 for queries | 147.74; 142.19; 142.00 |

Here $`\varepsilon_F \lt 2^{-137.98}`$ and $`\varepsilon_{F'} \lt 2^{-163.99}`$ are the greatest masses that any one coin carries in the two prime extensions. A false link row and the true one differ by a non-zero integer smaller than $`2^{64}`$ in size, while true rows fit a word: a row sums $`2^{n + 4 - r}`$ parts, each at most $`2^{54}`$ [with no digest](../lean/Aggregate/Flat/Witness/Live.lean) and below $`2^{57}`$ [with one](../lean/Aggregate/Flat/Witness/DigestRing.lean), and the pinned classes have $`r \ge n - 4`$ without a digest and $`r \ge n - 3`$ with one. The 114 fixed weights of the zerocheck involve only the coordinates on 1 and on the field's generator, so they stay independent when $`U`$ is used in place of $`V`$. A check has as few as 286 and as many as 378 rounds, the lines of these rounds add up to $`307\kappa`$ at most, and the decoder's gate count remains below $`2^{95}`$. Lean's proof of the theorem covers all 14 systems, whether or not a digest is used (`Aggregate.Flat.frontSound` and `extracts`, `digestFrontSound` and `digestExtracts`).<sup>[Lean](../lean/Aggregate/Flat/Main.lean)</sup>

## 12. The other forms

These rounds are reused by four forms: [the ring digest and the form near category 3](../specs/two-layer-variants.md), [unregistered keys](../specs/unregistered-keys.md) and [the tree](../specs/moraine-tree.md). The rounds of all their outer and middle proofs, as well as the folds, are proved in Lean.<sup>[Lean](../lean/Aggregate/More/Main.lean)</sup> Lean further proves their inner rounds, inside each form's bound `idealHash` (for the tree, `idealZero`), and their circuits, given tests on the lists ([the table](aggregate.md#10-what-lean-covers)). The numbers below are computed from the pinned parameters.

| Proof | Target | What covers it |
|-|-|-|
| outer proofs of the ring digest (12 systems), unregistered keys (10) and the tree (18) | 142 | the proof of Theorem 1; `Aggregate.More.rounds`, `counts`, `decoder`, `extracts` |
| folds of at most 24 claims | 218 | the proof of Theorem 2; `folds` |
| inner proofs with the ring digest and on one message | 218 | Lean: [`base_sound`](../lean/Aggregate/Inner/Proof/Verifier/All.lean#L11) at the ring's `pinned_tables`, inside `idealHash` of each form; here a guide, the argument of Theorem 3 with the changes below |
| the inner proof for unregistered keys | 218 | Lean: [`Any.pinned_all`](../lean/Aggregate/Unregistered/Proof/Inner/Pinned.lean#L14 "Aggregate.Iop.Inner.Any.pinned_all"), and inside `idealHash` of this form; here a guide, the argument of Theorem 3 with the changes of Table 6 |
| the middle proof; the outer proof near category 3 | 218; 206 | Lean: [`middleRounds`, `highRounds`](../lean/Aggregate/More/Main.lean#L19 "Aggregate.More.highRounds"); here a guide and Table 7 |

**Outer proofs.** The ring digest, unregistered keys and the tree reuse the outer verifier without modification, on other circuits. The argument for Theorem 1 depends only on the layout and the levels. It applies to any system whose layout and levels conform to its conditions, including the further ones that Lean checks, and whose lines are all at most $`\kappa`$.<sup>proof</sup> All 40 systems conform to these conditions: the lowest line is 142.00, a check lasts 200 to 241 rounds, and the lines add up to $`215.02\kappa`$ or less.<sup>[computed](../code/calc/aggregate/other-forms.py)</sup> The levels not found in Table 2 are given in Table 5. With one query fewer, an eighth of a bit less of query grinding or one sample fewer, each system misses $`\kappa`$. No fold of theirs takes more than 24 claims, and Theorem 2 puts them at $`2^{-251.47}`$ or below.

**Table 5. Further levels of outer proofs; each fold keeps 142.19 bits and each query round 142.001**<sup>[computed](../code/calc/aggregate/other-forms.py)</sup>

| Variables left | Folds | Rate | Queries | Query grinding | $`A`$ | $`L`$ | First points | Systems |
|-|-|-|-|-|-|-|-|-|
| 16 | 6 | $`2^{-9}`$ | 27 | 21.88 | 1,536,144 | 307 | 151.37 | 169 |
| 16 | 6 | $`2^{-7}`$ | 34 | 23.88 | 754,850 | 289 | 151.64 | 171 |
| 13 | 6 | $`2^{-13}`$ | 18 | 26.63 | 789,557 | 715 | 162.69 | 209 |
| 13 | 6 | $`2^{-12}`$ | 20 | 23.37 | 549,868 | 665 | 163.00 | 161, 177 |
| 13 | 6 | $`2^{-9}`$ | 27 | 21.12 | 188,325 | 696 | 162.80 | 163, 179, 211 |
| 12 | 6 | $`2^{-13}`$ | 18 | 26.37 | 390,907 | 853 | 166.89 | 157, 173, 205 |
| 12 | 6 | $`2^{-10}`$ | 24 | 22.63 | 133,470 | 884 | 166.74 | 159, 175, 207 |
| 12 | 4 | $`2^{-11}`$ | 22 | 21.12 | 186,053 | 6,623 | 158.07 | 171 |
| 9 | 5 | $`2^{-12}`$ | 20 | 22.12 | 32,905 | 125,137 | 160.09 | 143, 167, 183, 215 |
| 9 | 4 | $`2^{-13}`$ | 19 | 18.75 | 46,672 | 10,686 | 170.86 | 211 |
| 8 | 5 | $`2^{-17}`$ | 14 | 23.25 | 93,825 | 39,845 | 169.78 | 161, 177, 209 |
| 8 | 5 | $`2^{-14}`$ | 18 | 16.50 | 33,041 | 122,478 | 164.92 | 163, 179 |
| 8 | 4 | $`2^{-17}`$ | 14 | 23.12 | 93,260 | 469,738 | 159.34 | 157, 173, 205 |

**The inner proof with the ring digest** is unlike Table 3 in one line that comes close to the target: with its 27 digest rows the batching weights have degree 33, and with 17 bits of grinding the line is at 218.94.<sup>[computed](../code/calc/aggregate/other-forms.py)</sup> On one message the 27 message words are absorbed at the start of the transcript, and the value of the messages is computed by the verifier or by rows of a circuit. Rounds and lines do not change, and the proof ends with five claims.

**The inner proof for unregistered keys.** A table is good here if each used slot stores the words of its record, the matrix that ExpandA outputs for them, and a signature that passes the signature circuit and the ring equations under that matrix, and if the digest sums hold with the pairs of the slots. The argument is Theorem 3's with the changes in Table 6.<sup>[Lean](../lean/Aggregate/Unregistered/Proof/Inner/Pinned.lean#L14 "Aggregate.Iop.Inner.Any.pinned_all")</sup> The lists are capped at $`(L_0, L_1) = (40, 37)`$, $`(31, 37)`$ and $`(19, 30)`$ tables, and their lowest lines are 218.09, 218.20 and 218.16.

**Table 6. Rounds that differ from Table 3, in bits, with 64, 256 and 1,024 slots**<sup>[computed](../code/calc/aggregate/other-forms.py)</sup>

| Round | Why it errs so little | Bits |
|-|-|-|
| batching weights; weights of the pairs | degrees 33 and 10; 17 and 16 bits | 218.94; 219.47 |
| ring point | still degree 511: the matrix enters by its values on the NTT points, and interpolation at the ring point is an identity | 218.79 |
| queries to the table of pairs | an exact codeword, as for the key list; 20, 25 or 34 queries with 19, 19 or 17 bits | 218.76, 218.70, 218.44 |
| exponent bases | a link row on the matrix sums at most $`6 \cdot 1{,}008`$ products below $`2^{46}`$, so both sides stay below $`2^{59}`$; 22 bits | 218.99 |
| twists; other rounds | two more sides of the link, four links and two circuits in the closing rounds add rounds and claims but no degree | 222.46; 238.47 at least |
| points of the digest words and the records | a false public word or copy leaves a non-zero table on $`13 + \nu_s`$ variables, read at the powers of one challenge; charged for all pairs | 226.44, 224.83, 223.84 |
| batching of claims; ring switch | 7 claims; as in Table 3 | 247.87 at least; 218.09, 218.20, 218.50 |
| folds; outside samples; queries | as in Table 3, at this form's codes | 218.31, 218.40, 218.16; 226.91 at least; 218.11, 218.37, 218.99 |

The hash of the list and the slots' commitment come before the point of the records is drawn. The final verifier computes the count of used slots and the records' value at that point straight from the list, which spares this claim a fold. Beyond the rounds, the bound also depends on five facts, none of which this file proves; an error in any one of them would invalidate it:

- The block circuit computes RejNTTPoly, and the signature circuit, which is the slot circuit [in another layout](../specs/unregistered-keys.md#4-slots), keeps its meaning.
- The wirings make the four checks.
- The ten outer circuits run the inner verifier's listing.
- They tie the commitment, the count of slots, the hash of the list, the salt, the point and the value to their statement.
- The constant root is that of the honest table of pairs.

Lean gives proofs of the first two on the pinned circuits and tables (one being `Unregistered.Slot.valid`), and of the next two from distinct system keys and tests on the term lists at the build's salt (`Unregistered.fidelity`). [A script](../lean/run/aggregate-kernel-unregistered.sh) writes modules and hands them to the kernel, which checks these tests on them ([its record](../lean/run/aggregate-kernel-unregistered.last)). Anyone can check the fifth by recomputing the root from the specification: [a second verifier](../code/aggregate/variants-reference) does so in its tests, and [the prover](../code/aggregate/prove/src/api/any_keys.rs) builds the table at set-up and stops unless its root is the pinned one. The [vectors](../code/aggregate/vectors) include some proofs with planted faults, and the tests of the [verifier](../code/aggregate/verify) confirm that it does not accept them. The false provers that generate them are found in [the provers' crate](../code/aggregate/prove/src/api/forge.rs), behind the feature cheat.

**Scalar folds.** Both the tree's middle proof and the outer proof near category 3 fold by one challenge from $`\mathbb{E}_4`$. A prefix is doomed while every codeword in the first commitment's list has a false pending claim, where the relation is the first. On its first level the middle proof draws no sample, and the charge to each round before its opening covers all of that list. Near category 3 a sample is taken first, the condition for doom adds that this sample gives distinct values to distinct codewords of the list, and the only codeword charged is the one that agrees with it. The Keccak layers then work over $`\mathrm{GF}(2^{192})`$, with $`\lceil \log_2 d \rceil + 14`$ bits of grinding preceding any round of degree $`d`$. Both openings use Table 3's argument, and the first level is list-decoded by the extractor. Lean proofs exist for both sets of rounds.<sup>[Lean](../lean/Aggregate/More/Statement/Scalar.lean#L214 "Aggregate.More.MiddleRounds")</sup> With each product costing $`2^{15}`$ gates, the written decoder needs fewer than $`2^{95}`$ gates for the outer proofs of the tree and fewer than $`2^{98}`$ near category 3 ([`Aggregate.High.decoded`](../lean/Aggregate/High/Main.lean)).<sup>[Lean](../lean/Aggregate/Decoder/Main.lean)</sup> Lean has no decoder for the middle proof. Its written decoder, measured in products at 64 columns with multiplicity 3 and degree 31 in $`Y`$, costs $`2^{75.2}`$ gates (below $`2^{76}`$) when a product is $`2^{15}`$ gates, and it also makes at most 33 tests of the relation, whose cost this count leaves out.<sup>[computed](../code/calc/aggregate/middle-decoder.py)</sup>

**Table 7. The two proofs with scalar folds, least bits over their systems**<sup>[computed](../code/calc/aggregate/other-forms.py)</sup>

| Round | Error before grinding, times $`2^{256}`$ | Middle proof | Near category 3 |
|-|-|-|-|
| lists of the two levels | | 33, 131 | up to 752, 1,557 |
| first sample | $`\binom{L_0}{2} 2^{20}`$ | none | 217.89 |
| top point of the layers | $`(2^{24} + 3) L_0`$; or degree 28 over $`2^{192}`$ | 226.95 | 206.00 with the other rounds |
| layers, linear check, rows | at most $`5 L_0`$; or the degree over $`2^{192}`$ | 248.63 | 206.00; rows 254.00 |
| ring switch and row point | $`(2^{32} + 2^{31} + 2^{19}) L_0`$; or $`8 + 2^{19}`$ | 218.37 | 236.99 |
| batching | $`(2^{13} + 6) L_0`$; or $`2^{11} + 8 + L_0`$ | 237.95 | 244.54 |
| folds | as in Table 3 | 219.07 | 206.31 |
| outside sample | $`\binom{L_1}{2} 2^{14}`$ | 228.94 | 221.79 |
| queries | as in Table 3 | 218.09 | 206.00 |

Each of these systems misses its target with one query less at any level.

## 13. The flat forms with scalar folds

The whole and half [flat forms](../specs/moraine-flat.md) at category 3, and the [registered form](../specs/moraine-flat-registered.md) at both categories, fold by one challenge in the same way as the inner proof. This file has no theorem about their 28 systems. Lean proves all of them: the whole form (`Aggregate.Flat3.frontSound`, `extracts`)<sup>[Lean](../lean/Aggregate/Flat3/Main.lean)</sup>, the half form (`Aggregate.Half.sound`, `extracts`)<sup>[Lean](../lean/Aggregate/Half/Main.lean)</sup> and the registered form (`Aggregate.Registered.extracts`)<sup>[Lean](../lean/Aggregate/Registered/Main.lean)</sup>. A guide to these proofs follows in the next paragraph, and the figures are worked out from the pinned parameters.

Before anything is drawn in a prime field, a first sample pins one codeword in the list for the slots' commitment. A prefix is doomed while distinct listed codewords get distinct values from the sample and the table of each has a false pending claim (the sample, a ring equation, the digest, a link row, a product, a bit, the circuit or $`\mu`$), or while some pending claim on a table computed by the verifier is false. This is why the ring rounds are charged for no list. In the registered form, the sums over keys are sent by the prover as well. These are claims on the tree of keys; with the identifier derived honestly, that tree is an exact codeword. The fold of that codeword and the link's rows go into a second commitment, and a sample belonging to this commitment pins it before the tree is queried. A false fold and the true one coincide at fewer than $`2^{n+6}`$ of the $`1{,}023 \cdot 2^{13}`$ points. The two commitments are joined at the first boundary of the opening, where each commitment's queries must catch that commitment's false block. The extractor list-decodes the slots' commitment.<sup>[Lean](../lean/Aggregate/Registered/Main.lean#L10 "Aggregate.Registered.extracts")</sup>

**Table 8. Least bits over the classes of each form, after grinding.**<sup>[computed](../code/calc/aggregate/flat-rounds.py)</sup> $`Q`$ is $`2^{256}`$, or $`2^{192}`$ for the registered form at category 1. $`L_1`$ and $`L_2`$ bound the lists of the two commitments (at most 4,048 and 1,992), and $`\varepsilon_F \lt 2^{-206.98}`$, $`\varepsilon_{F'} \lt 2^{-204.99}`$.

| Round | Error before grinding | Whole, 203 | Half, 203 | Registered, 142 | Registered, 203 |
|-|-|-|-|-|-|
| first sample; second | $`\binom{L_1}{2}(n + \mathit{lj} + 6)/Q`$; $`\binom{L_2}{2}(n + 9)/Q`$ | 232.53 | 228.57 | 169.61; 168.21 | 233.39; 231.17 |
| first draw | $`(n + 8)\varepsilon_F + 4095 \varepsilon_{F'}`$ | 203.99 | 203.99 | 192.99 | 203.99 |
| a ring round; weights of the key rows | $`2\varepsilon_F + 2\varepsilon_{F'}`$; $`\varepsilon_F`$ | 203.67 | 203.67 | 203.67; 206.98 | 203.67; 206.98 |
| queries to the tree of keys | $`\alpha^{\mathit{tq}} + (\mathit{tq} + 1)(\varepsilon_F + \varepsilon_{F'})`$, with $`\alpha`$ the share of agreeing points | | | 142.94 | 203.91 |
| bases and row point | $`(2^{64} + r)/Q`$, or $`2^{\mathit{top}}`$ for $`2^{64}`$ | 203.99 | 203.99 | 142.99 | 203.99 |
| trees and tables; sides, twist, tree of powers | at most $`(n + 6) L_1/Q`$; $`22/Q`$ | 242.50 | 240.43 | 179.04; 187.54 | 242.62; 251.54 |
| Boolean half | $`127 L_1/Q`$ | 239.09 | | 175.64 | 239.63 |
| batching; ring switch | $`2L/Q`$; $`(2^{32} + 2^{31}) L/Q`$ | 245.08; 213.50 | 243.01; 211.43 | 180.56; 148.97 | 244.03; 212.45 |
| folds and the join | as in Table 3, plus $`L_1 L_2/Q`$ at the join | 203.12 | 203.54 | 142.06 | 203.19 |
| outside samples; queries | as in Table 3 | 218.30; 203.08 | 220.37; 203.04 | 153.70; 142.07 | 215.17; 203.03 |

One query fewer or one bit less of grinding leaves all checked cases but one below the target. The exception is the grinding of the opening's last level in the registered form at category 1 with $`n = 14`$, which has a bit to spare.<sup>[computed](../code/calc/aggregate/flat-rounds.py)</sup> If a product costs $`2^{15}`$ gates, the written decoder stays below $`2^{101}`$, $`2^{102}`$ and $`2^{106}`$ gates for the whole, half and registered forms (`decoded` in each folder).<sup>Lean</sup> In the bounds that go through the digest no forger incurs this cost, and the distinguisher for ring-LWE incurs it only where the error is paid once. The bounds via extraction charge it to the forger. The Lean bounds account for two facts outside the rounds: that the meaning of the slot circuit is as stated, and that no sum of a link row or record overflows the width that the verifier reads.
