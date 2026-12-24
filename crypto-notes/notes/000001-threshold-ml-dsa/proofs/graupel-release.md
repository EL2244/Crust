# Graupel with no dealer: counting at the release

This file shows that the forgery bounds proved after [key generation](graupel-keygen.md) continue to hold when a message is treated as signed only once a response is released, however many honest parties there are. The argument takes that proof as its base. The numbers marked computed are outputs of [one script](../code/calc/graupel/release_trapdoor.py).

The result holds in all the models of Table 1: static and adaptive corruption, classical and quantum queries, state reset or cloning, and committees named late. The bounds rise by at most $`\epsilon_{\rm td} = 2^{-344}`$ each, and in the first three rows by a further $`2^{12}\mathsf{MLWE}_6`$.

The value $`v`$ and the accept bit decide whether an attempt is released, and both are computed from secrets under the opening key. A reduction can decide releases once trapdoors have been written into the escrow matrices of [the engine](moulin-unaided-engine.md), for these expose the corrupt side of the key. That does not work for the step in which the trapdoors are written. Some rows of the table have payload 0 under the opening key, and their uniform halves are answers of the oracle $`G`$. Two of these halves are drawn, in that step only, with a statistically hidden trapdoor, by the method of [Micciancio and Peikert, 2012](https://eprint.iacr.org/2011/501) (section 5.2). Knowing the trapdoor, the reduction recovers the opener and decodes the table. The protocol is untouched: it gets no new step, and the parties' inputs are what they were.

References to other proofs are abbreviated: [K] is the proof for key generation, [S] the [signing proof](graupel.md), [E] the proof of the engine and [M] the [proof of unaided Moulin](moulin-unaided.md). Any symbol not defined in this file means what it means in [K]. The degree of $`R_2`$ is $`n = 15360`$ everywhere, and norms are always Euclidean over the coefficients.

## 1. The notion

Let $`(b_z, c_z)`$, $`z \lt 3`$, be the zero rows of [a table](../specs/graupel.md#7-the-table-and-the-dealer), where $`c_z`$ is the half that $`G`$ gives. An *opener* is an $`x \in R_2`$ with coefficients in $`\lbrace -1, 0, 1\rbrace`$ such that each $`b_z + c_zx`$, centred modulo $`Q`$, has norm at most 42,200. These are the ternary ones among the openers of [section 9 of [K]](graupel-keygen.md#9-true-shares).

**The decoder** $`\mathsf{Dec}`$ takes $`x`$, a table, the seed $`\rho`$ of $`\mathbf{A}`$ and a vector $`\mathbf{t}`$, and reads these values in turn. A residue is centred.

1. $`\mathbf{s}_1`$ is $`q/Q`$ times components 0 to 4 of the phase of the signing-key row under $`x`$, rounded, modulo $`q`$. Put $`\mathbf{s}_2 = \mathbf{t} - \mathbf{A}\mathbf{s}_1 \bmod q`$.
2. The first row of to-opening, and row $`4j`$ of lock, have payload 0 modulo $`q_{29}`$. Read the error as the phase under $`x`$ modulo $`q_{29}`$. The phase less this error, over $`q_{29}q_{30}`$, is $`\mathsf{sk}`$ or $`\mathbf{g}_j`$ modulo $`q_0`$.
3. $`\Gamma`$ is $`P^4/Q`$ times the first 128 coefficients of component 0 of the phase of the gamma row under $`\mathsf{sk}`$, rounded, modulo $`P^4`$.
4. $`\mathbf{e}_b`$ is $`\pi`$ times the phase of seed row $`b`$ under $`\mathsf{sk}`$, modulo $`q_0`$, and the seed is $`\mathbf{e}_b \bmod \pi`$.

**Lemma D.** Let $`\mathsf{sk}`$ and the $`\mathbf{g}_j`$ be ternary, and let $`\mathbf{s}`$ lie in $`[-4, 4]`$ and $`\Gamma`$ in $`[-2^{28}, 2^{28}]`$, with $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$. Let each row under $`x`$ or $`\mathsf{sk}`$ have an error of norm at most 42,200 on these values, and each seed row the phase $`\mathbf{e}_b/\pi`$ with norm of $`\mathbf{e}_b`$ at most $`9380 \cdot 284.2`$. Then $`\mathsf{Dec}`$ gives these values.<sup>proof, [computed](../code/calc/graupel/release_trapdoor.py)</sup>

*Proof.* Before the rounding, the error in step 1 is at most $`(42200 + 2)q/Q`$, and in step 3 at most $`(42200 + 2^{27})P^4/Q`$. Both are far below $`1/2`$. Also $`42200 \lt q_{29}/2`$, $`2^{28} \lt P^4/2`$ and $`9380 \cdot 284.2 \lt q_0/2`$. $`\square`$

Fix $`\rho`$, $`\mathbf{t}`$ and a threshold $`T`$. A table is *true under* $`x`$ if $`x`$ is an opener and the values of $`\mathsf{Dec}`$ pass these tests: $`\mathsf{sk}`$ and the $`\mathbf{g}_j`$ have the form that the MPC gives them, $`\mathbf{s}`$ lies in $`[-4, 4]`$ and passes the key test, and on these values and their products each of the 55 groups has a whole error of norm under $`\mathit{bd}\sqrt{T/128}`$ ([Table 5](../specs/graupel-keygen.md#61-lengths-rounds-25-and-26)). It is *true* if it has exactly one opener and is true under it.

Take a session of key generation, that is a value of $`\mathsf{sid}`$, in which an honest party stores. Its *sharings* are the group key of such a store, and each group key that an honest party stores in a resharing whose request names a sharing. An attempt on a sharing reads the $`\rho`$, $`\mathbf{t}`$ and $`T`$ of the first honest store in the session.

Each theorem below says which attempts belong to a key, and when one is *answered*: all its signers have sent R3 on one input, but for corrupt ones. A *sender* is a process that sent R3 on this input while its party was honest. It holds a table, the name of a block, the place of the attempt in it, a challenge $`c`$ and the reported value $`v'`$. It *passes under* $`x`$ if its table is true under $`x`$ and, for $`v`$ and $`b'`$ of [sections 5 and 6 of the specification](../specs/graupel.md#5-the-block-in-the-clear) on the decoded seed, $`\mathbf{s}`$ and $`\Gamma`$, we have $`v' = v`$ and $`b' = 1`$.

An answered attempt of a key is *released* if it lies on a sharing of a session that stored this key, and in the reading of this session the table of each sender has exactly one opener and the sender passes under it. This is the release of [S], on the key that the table holds. A table that is not true releases nothing, so each valid signature under its key is a win. A *win at the release* is the win of the theorem at hand with *released* in place of *answered*, for plain forgery and for case (a) of [strong forgery](graupel-strong.md#1-the-notion).

## 2. The theorems

Put $`\epsilon_{\rm td} = 2^{-344}`$.

**Theorem 1.** Each theorem of Table 1 bounds the win at the release, in its own model and under its own premises, with the term of the last column added to its right side. This includes its strong form, where it has one.<sup>proof, [first row](#5-static-corruption-and-classical-queries) and [the others](#6-the-other-rows)</sup>

**Table 1.** The theorems, as far as they bound forgery under a key from a key generation.

| Model | Theorems | Added term |
|-|-|-|
| static, classical | 1 and 3(a) of [K]; [2(i) on strong forgery](graupel-strong.md#6-with-no-dealer) | $`\epsilon_{\rm td} + 2^{12}\mathsf{MLWE}_6`$ |
| static, quantum queries | [2 of the lift](graupel-quantum.md#2-the-theorems) | $`\epsilon_{\rm td} + 2^{12}\mathsf{MLWE}_6`$ |
| state reset or cloning | [2](resets-graupel.md#6-key-generation) and [3](resets-graupel.md#7-resharing); [2 of their lift](resets-lift-graupel.md#3-a-fixed-corrupt-set) | $`\epsilon_{\rm td} + 2^{12}\mathsf{MLWE}_6`$ |
| the three above, on committees named late | [1(a), (c) and (d)](late-key-generation.md#2-the-theorems) | $`\epsilon_{\rm td}`$ |
| adaptive corruption | [B and C](adaptive-graupel.md#61-model-and-theorems); [2 and 3 for quantum queries](adaptive-quantum-graupel.md#2-the-theorems) | $`\epsilon_{\rm td}`$ |
| the same, with state reset or cloning | [4](resets-lift-graupel.md#5-falls-with-no-dealer) | $`\epsilon_{\rm td}`$ |
| the same, on lists named late or beside other committees | [3](adaptive-late-committees.md#7-graupel); [5.1](second-committees.md#5-graupel) | $`\epsilon_{\rm td}`$ |

No factor or exponent changes, so counting at the release costs no bits on MLWE or SelfTargetMSIS beyond the factor $`F_5`$ already present in these bounds. In each bound, the single term $`2^{12}\mathsf{MLWE}_6`$ outside the factor $`Q_{\rm kg}`$ accounts for reductions that run longer ([section 7](#7-time-and-limits)). [The static bounds beside committees that the adversary holds](second-committees-graupel-static.md#2-the-theorems) extend the first two rows, also with late naming, and [two corollaries](hash-query-cap.md#2-unaided-moulin-and-graupel) extend both theorems beyond $`2^{180}`$ classical hash queries, Theorem 1 only for the theorems of Table 1 that they name.

**Theorem 2** (true tables). In the model of [K], each table that an honest party stores in a key generation is true, at the $`\rho`$, $`\mathbf{t}`$ and $`T`$ that this party holds, for any number of honest parties. This fails with chance at most $`\epsilon_{\rm td} + 2^{12}\mathsf{MLWE}_6 + \mathsf{Chan} + Q_{\rm kg}(\mathsf{Trap} + 2^{-130.7} + F_{\rm eng}(\mathsf{Eng} + \epsilon_{\rm chk}))`$. Under [late naming](late-key-generation.md#1-the-game), with the terms there, the bound is $`\epsilon_{\rm td} + \mathsf{Chan} + \mathsf{Trap} + Q_{\rm kg}(2^{-130.7} + F_{\rm eng}(\mathsf{Eng}'(\bar{T}) + \epsilon_{\rm chk}))`$. The term $`2^{12}\mathsf{MLWE}_6`$ outside the factor $`Q_{\rm kg}`$ is again for the slower reductions.<sup>[proof](#5-static-corruption-and-classical-queries)</sup>

## 3. A trapdoor in the halves

Write $`D_\sigma`$ for the distribution on $`\mathbb{Z}`$ with weights $`e^{-k^2/2\sigma^2}`$, and $`\varrho_s(L) = \sum_{y \in L}e^{-\lVert y\rVert^2/2s^2}`$ for a set $`L \subseteq \mathbb{R}^n`$.

**Lemma 1 (regularity).** Let $`c`$ be uniform in $`R_2/Q`$, and let $`r_0, r_1`$ have independent coefficients from $`D_\sigma`$ with $`\sigma \ge 2^{99}`$. Then $`(c, r_0 + cr_1)`$ lies within $`2^{-43000}`$ of uniform.<sup>proof, [computed](../code/calc/graupel/release_trapdoor.py)</sup>

*Proof.* This is the argument of [Lyubashevsky, Peikert and Regev, 2013](https://eprint.iacr.org/2013/293) (Theorem 7.4), for Gaussians in the basis of the specification. Put $`s = Q/2\pi\sigma`$.

*Fourier.* By Poisson summation the mean of $`e^{2\pi i\langle y, r\rangle/Q}`$ is $`\psi(y) = \varrho_s(y + Q\mathbb{Z}^n)/\varrho_s(Q\mathbb{Z}^n)`$, and $`0 \le \psi(y) \le \varrho_s(y + Q\mathbb{Z}^n)`$. Let $`\hat{y}`$ be the element of the dual ideal $`R_2^\vee`$ with $`\mathrm{Tr}(\hat{y}r) = \langle y, r\rangle`$, and read $`\psi`$ on $`R_2^\vee`$. For fixed $`c`$ each value of $`r_0 + cr_1`$ has chance $`Q^{-n}(1 \pm \varepsilon(c))`$ with $`\varepsilon(c) = \sum_{\hat{y} \ne 0}\psi(\hat{y})\psi(c\hat{y})`$, summed over $`R_2^\vee/QR_2^\vee`$. So the distance is at most the mean of $`\varepsilon`$.

*Ideals.* Let $`I`$ be the ideal with $`IR_2^\vee = \hat{y}R_2 + QR_2^\vee`$, of index $`t^n`$, and let $`L_I \supseteq Q\mathbb{Z}^n`$ be the lattice of coordinates of $`IR_2^\vee`$. Then $`c\hat{y}`$ is uniform on the $`(Q/t)^n`$ classes of $`IR_2^\vee`$. Each prime of $`Q`$ splits completely, so $`I`$ is one of $`2^{6n}`$ ideals, with $`1 \le t \lt Q`$, and

```math
\mathbb{E}\,\varepsilon \le \sum_{I \ne QR_2}(t/Q)^n\,\varrho_s(L_I)\,\bigl(\varrho_s(L_I) - 1\bigr).
```

*Short vectors.* The basis has the Gram matrix $`256\mathbf{I} \otimes (7\mathbf{I} - \mathbf{J}) \otimes (11\mathbf{I} - \mathbf{J})`$ over all embeddings, for $`\mathbf{J}`$ with all entries 1. Its eigenvalues lie in $`[256, 19712]`$, and its determinant is the discriminant $`d^n`$, with $`d = 256 \cdot 7^{5/6} \cdot 11^{9/10}`$. A nonzero element of $`IR_2^\vee`$ has field norm at least $`(t/d)^n`$, so its embeddings have length at least $`\sqrt{n}t/d`$, and its coordinates have at least 16 times this length. Hence nonzero vectors of $`L_I`$ are longer than $`\sqrt{n}t/701`$.

*Sums.* For each lattice $`L`$ and $`\kappa \ge 1`$, $`\varrho_{\kappa s}(L) \le \kappa^n\varrho_s(L)`$, and the vectors longer than $`4s\sqrt{n}`$ weigh at most $`\tau^n\varrho_s(L)`$ with $`\tau = 4e^{-15/2} \lt 2^{-8.82}`$ ([Banaszczyk, 1993](https://doi.org/10.1007/BF01445125), Lemmas 1.4 and 1.5). If $`t \ge 2804s`$, all nonzero vectors are that long, so $`\varrho_s(L_I) \le 2`$ and the term is at most $`4\tau^n`$. Else the same holds at $`s' = t/2804 \lt s`$, so $`\varrho_s(L_I) \le 2(2804s/t)^n`$ and the term is at most $`4((2804s)^2/Q)^n`$. Times $`64^n`$ these are below $`4 \cdot 2^{-2.82n}`$ and $`4 \cdot 2^{-7n}`$. $`\square`$

**Halves with a trapdoor.** Let $`\mathcal{U}`$ be the distribution of $`G`$ under the label $`\texttt{uniform-half}`$. The distribution $`\mathcal{P}`$ changes it at each 32-byte seed, independently, in the six streams of zero row 1.

1. Read $`c_0`$ from the six streams of zero row 0.
2. Draw each coefficient of $`r_0`$ and $`r_1`$ as $`\sum_{i \lt 27}12^id_i`$. The $`d_i`$ come from a table for $`D_{64}`$, built as [that of Gauss](../specs/graupel.md#10-samplers), with masses of 640 bits and a cut at 1,920.
3. Put $`\eta = \lfloor Q/3\rfloor`$ and $`c_1 = \eta\mathbf{1} - r_0 - c_0r_1 \bmod Q`$.
4. For each prime $`q_i`$ take a uniform stream and follow $`\mathsf{Uniform}`$ on it. For value $`k \lt n`$, take the read that it keeps, or the 256th if 255 in a row are dropped, and overwrite its low 28 bits by coefficient $`k`$ of $`c_1 \bmod q_i`$.

So under $`\mathcal{P}`$ the half of zero row 1 is $`c_1`$ at each seed.

**Lemma 2.** $`\mathcal{U}`$ and $`\mathcal{P}`$, as distributions of whole tables, lie within $`2^{-345.09}`$.<sup>proof, [computed](../code/calc/graupel/release_trapdoor.py)</sup>

*Proof.* Fix a seed. A read is dropped with chance under 0.14, so 255 dropped reads in a row occur in its twelve streams with chance under $`2^{-707}`$. Off this event $`c_0`$ is uniform, and the kept values of a uniform stream are uniform given all other bits. So step 4 on a uniform $`c_1`$ gives uniform streams. The table of step 2 has at most $`1 + 2^{-620.76}`$ times the mass of $`D_{64}`$ at each point. By [Lemma 8(b) of [E]](moulin-unaided-engine.md#3-tools), at widths $`\sigma_3 \gt 5.3`$, a coefficient has at most $`1 + 2^{-616}`$ times the mass of $`D_\sigma`$ with $`\sigma = 2^{99.21}`$, so it lies within $`2^{-616}`$ of it. With $`2n`$ coefficients and Lemma 1, one seed costs under $`2^{-601.09}`$, and there are $`2^{256}`$ seeds. $`\square`$

**Lemma 3 (finding the opener).** Under $`\mathcal{P}`$ each table has at most one opener. If $`x`$ is one, each coefficient of $`x`$ is the $`j \in \lbrace -1, 0, 1\rbrace`$ for which $`-\eta j`$ lies nearest, modulo $`Q`$, to that coefficient of $`b_1 + r_1b_0`$.<sup>proof, [computed](../code/calc/graupel/release_trapdoor.py)</sup>

*Proof.* Put $`e_z = b_z + c_zx`$. Then $`b_1 + r_1b_0 = -\eta x + e_1 + r_1e_0 + r_0x`$ modulo $`Q`$. By the eigenvalues above, $`\lVert uw\rVert \le 19712\lVert u\rVert\lVert w\rVert/16 = 1232\lVert u\rVert\lVert w\rVert`$. The cut keeps each coefficient of $`r_0`$ and $`r_1`$ under $`2^{104.3}`$. So the last three terms have norm under $`2^{136.9} \lt \eta/2`$, while $`0`$, $`\eta`$ and $`-\eta`$ lie at least $`\eta`$ apart modulo $`Q`$. $`\square`$

## 4. Candidates

Let a game form a set $`X \subseteq R_2`$ of *candidates*. An answered attempt of a key is $`X`$*-released* if it lies on a sharing of a session that stored this key, and in the reading of this session each sender passes under some $`x \in X`$. Let $`W`$ be the win at the release and $`W_X`$ the win with $`X`$-released in its place. A smaller set gives a larger event: $`W_X \subseteq W_{X'}`$ for $`X' \subseteq X`$. Given $`X`$, the event $`W_X`$ reads messages, honest views, corruptions and the values of oracles at honest calls.

**Lemma 4 (the first step).** Let $`\mathsf{G}`$ be a real game of Table 1, and let $`\mathsf{G}^+`$ write trapdoors into the unseeded escrow matrices of all 128 positions before the first query. Let $`X`$ be formed from the run of $`\mathsf{G}^+`$. Then $`\Pr_{\mathsf{G}}[W] \le 2 \cdot 2^{-345.09} + 2^{12}\mathsf{MLWE}_6 + 2^{-373} + \Pr_{\mathsf{G}^+}[W_X]`$, for classical and for quantum queries.<sup>proof</sup>

*Proof.* Labels of $`G`$ give independent oracles. Take four hops.

1. Replace $`\mathcal{U}`$ by $`\mathcal{P}`$. The event $`W`$ is a function of the run and the tables, so it moves by at most the distance of Lemma 2. This holds for each classical program with any number of reads, and so for [the shadow](quantum-lift.md#2-the-shadow) of a quantum adversary.
2. Write the trapdoors by a hybrid over $`32 \cdot 128`$ rows, as in [Lemma 4 of [M]](moulin-unaided.md#5-commitments-and-reference-strings-games-3-and-4). No code reads one. The reduction plays all honest parties and all oracles, and it draws $`\mathcal{P}`$ itself. So it holds $`r_1`$ at the seed of each sender's table. It finds the opener by Lemma 3, runs $`\mathsf{Dec}`$ and decides $`W`$. It answers a call on a stream of zero row 1 from three values of private random functions: the stream of step 4, the stream of row 0 at this prime, and the bits of step 2. So it is [pointwise](quantum-lift.md#3-pointwise-reductions). It draws trapdoors by the finite sampler of Lemma 10 of [E], and each hop changes $`12 \cdot 1024`$ draws, at $`2^{-400}`$ each. One of fewer than $`2^{16}`$ streams of the reference string meets [its cap](../specs/moulin-unaided-engine.md#7-checks-and-rules) with chance under $`2^{-984}`$. These terms stay under $`2^{-373}`$.
3. Under $`\mathcal{P}`$ an opener in $`X`$ is the only one, so an $`X`$-released attempt is released and $`W \subseteq W_X`$.
4. The event $`W_X`$ reads no $`r_0`$ or $`r_1`$. Return to $`\mathcal{U}`$, by Lemma 2 again. $`\square`$

Taken together, the terms other than adversary advantages amount to less than $`\epsilon_{\rm td}`$.<sup>[computed](../code/calc/graupel/release_trapdoor.py)</sup> The game $`\mathsf{G}^+`$ goes on using the finite sampler until the step in which the target is fixed. The return to exact draws costs less than $`2^{-374}`$ per target. That is absorbed by the slack below $`2^{-294}`$ in the first three rows of Table 1, and by the slack below $`2^{-130.7}`$ in the other rows, where the losses of the engine add up to $`2^{-130.71}`$.

**The candidate of a run.** Take a run of key generation at an honest place $`p`$ and a set $`J`$ of other positions. Read the run by [Definition 1 of [E]](moulin-unaided-engine.md#4-reading-a-run), with $`p`$ for $`i_0`$ and $`J`$ for the corrupt indices. We use its items Whole (with no extracted pieces, and with the first such run of each other honest party), Extracted secrets and Good, which need no ideal channel. Let the run be good when $`p`$ sends its last echo, and let $`p`$ pass the final check while honest. Each coefficient of $`\mathsf{ok}`$ was opened in round 4 as $`\mathsf{t} = \mathsf{ok} - \mathsf{m}`$, for a mask $`\mathsf{m}`$ of the long row, which is a slot of one ciphertext. The *candidate* has the coefficients $`\mathsf{t} + \mathsf{m}^{(p)} + \mathsf{m}^\dagger`$, centred modulo $`P_{\rm m}`$. Here $`\mathsf{t}`$ is the value that $`p`$ holds, $`\mathsf{m}^{(p)}`$ is its share at its pass, and $`\mathsf{m}^\dagger`$ is that slot of $`\mathsf{ph}^\dagger`$. Other runs have no candidate.

- (X1) The candidate takes polynomial time. It reads messages, the trapdoors at $`J`$, the engine's secrets of honest parties outside $`J`$ other than $`p`$, and the share $`\mathsf{m}^{(p)}`$, which $`p`$ keeps for round 23. It reads no key, no fresh string and no opening of a commitment.
- (X2) From Game 2 of [K] on, $`\mathsf{m}^\dagger`$ is the sum of all names of this slot but that of $`p`$, and names exist just when the run is good. So with $`X`$ holding this one candidate, $`W_X`$ is an *event* of [Theorem C of [E]](moulin-unaided-engine.md#1-setting-and-statement). It reads names, an honest output, messages and oracles.
- (X3) Once the shares of $`p`$ are redrawn at the first honest pass, all opened values are true on the shares. So the candidate is the value $`\mathsf{ok}`$ of [Lemma 1 of [K]](graupel-keygen.md#4-the-engine-game-3), which is ternary.

Below, $`X`$ takes only runs under a value of $`\mathsf{sid}`$ on which an honest party stored the public key of the forgery. Each proof fixes its target at its own step. There we drop all candidates but that of the target's run, and all excuses but those of attempts on sharings of the target's session, which only enlarges the event. No excuse that one of these proofs needs is lost. An attempt that its signing games simulate belongs to the key, since the proof excuses it when it is answered. It also lies on a sharing. Its record comes from the target's session, or from a resharing out of such a record, and from Game 1 on a new party stores only after a tag named $`\texttt{dealt}`$ from each honest party of $`S`$, which sends it only after R1 on a record that it stored. The adaptive proofs ask for a stored source outright.

## 5. Static corruption and classical queries

*Proof of Theorem 1, first row.* Let $`X`$ hold the candidates of runs of least honest parties $`i_0`$, each with $`J = C`$ of its committee. Apply Lemma 4, and run the games of [K] from $`\mathsf{G}^+`$ on $`W_X`$.

*Game 1.* Lemmas 1 to 3 of [M] read the session layer alone and hold for each reference string. Their reductions draw the trapdoors, play all honest parties and so hold all that (X1) names. The step on commitments hides their openings, which $`W_X`$ does not read.

*Game 2.* Fix the target by the union bound. Then make the matrices at positions outside $`C`$ uniform again, by at most $`2^{12}`$ hops to $`\mathsf{MLWE}_6`$. Each reduction forms the trapdoors at $`C`$ on the matrix $`\mathsf{U}`$ of its challenge, and the event reads no others. The cap on lengths fails with chance under $`2^{-381}`$ and finite samplers cost under $`2^{-373}`$, as in [Lemma 1 on late naming](late-key-generation.md#3-two-lemmas-on-the-reference-string). So this step costs $`\mathsf{Trap}`$, and it gives Game 2 of [K].

*Game 3.* Theorem C applies by (X2). A store needs tags that $`i_0`$ sends in rounds 30 and 31, after its own pass, and $`\mathcal{F}_{\rm prep}`$ grants a pass only on names. So at each store the candidate exists, and it is $`\mathsf{ok}`$ by (X3).

*Games 4 and 5* add aborts, whose bounds use only that the event needs an honest store. At a store items (i) to (iv) are true and the four facts of Game 5 hold. So each zero row has an error of norm under 42,193 and $`\mathsf{ok}`$ is an opener. The first two facts keep $`\Gamma`$ under $`207.4 \cdot 479661 + 2^{13.5} \lt 2^{28}`$. By Lemma D, $`\mathsf{Dec}`$ gives the values of $`\Xi`$ and $`\Gamma`$, and the table is true under $`\mathsf{ok}`$. All who store hold one digest, and so one table, one $`\rho`$ and one $`\mathbf{t}`$. A new group key keeps the hash of the table from the group key that its request names, each party tests its table on it (C0), and Game 1 aborts at a collision. So each sender on a sharing holds this table. The event is now $`W_{\mathsf{ok}}`$: the win in which an answered attempt of the key on a sharing of the target's session counts if $`v' = v`$ and $`b' = 1`$ at each sender, on the values that $`\mathsf{Dec}`$ gives at $`\mathsf{ok}`$.

*Games 6 to 8.* Lemmas 5 to 7 of [K] compare joint masses with the secrets fixed, so they hold for an event that is a function of $`\mathsf{ok}`$, the table, $`\mathbf{t}`$, messages and oracles.

*Signing.* In $`\mathsf{KG}^\ast`$ the key test and the bound of 11,900 keep $`\Gamma`$ under $`2^{28}`$. While the aborts of step 5 stand, Lemma D shows that $`\mathsf{Dec}`$ gives $`\mathbf{s}`$, the moved $`\Gamma`$ and the moved seed of [section 8 of [S]](graupel.md#8-tampered-key-generation). Drop the excuses on records that the signing games do not simulate. Then $`W_{\mathsf{ok}}`$ lies in forgery at the release in that section's game, once its abort on collisions gives all senders one block, challenge and $`v'`$. The proof of Lemma 0 of [K] runs the games of [S], which bound this event. The proof of Theorem 3(a) of [K] changes only the smudging step. In the strong form the picked points are honest views, and the solver for MSIS starts after $`\mathsf{KG}^\ast`$, as in that proof. $`\blacksquare`$

*Proof of Theorem 2.* Let $`\mathsf{Bad}`$ be the failure. Under $`\mathcal{P}`$ a reduction decides it by Lemma 3 and $`\mathsf{Dec}`$. Let $`\mathsf{Bad}_X`$ say that an honest party stores under a $`\mathsf{sid}`$ for which no run of $`i_0`$ has a candidate under which the table is true. Under $`\mathcal{P}`$ we have $`\mathsf{Bad} \subseteq \mathsf{Bad}_X`$, so the proof of Lemma 4 holds for these events. Run Games 1 to 5 as above, with the session of the failing store as the target. In Game 5 the table is true under $`\mathsf{ok}`$ at each store, so $`\mathsf{Bad}_X`$ implies an abort.

Under late naming $`X`$ takes the candidates of leading runs, each with $`J = C`$, and Game 1 is that of [section 3 there](late-key-generation.md#3-two-lemmas-on-the-reference-string), on this event as above. A store follows tags that $`i_0`$ sends in its one run on this $`\mathsf{sid}`$, which leads, so the cells of Lemma 1 there cover $`\mathsf{Bad}_X`$. The write of that lemma is hop 2 of Lemma 4, which leaves its cap, at $`2^{-294}`$, and the return to exact draws lies in the room under $`2^{-130.7}`$, as in section 4. A cell forms the candidate of its target alone, so it reads trapdoors at $`C`$ alone. Lemma 2 there gives Game 3, and Games 4 and 5 stand as in the proof of Theorem 1 (a) there. $`\square`$

## 6. The other rows

Each proof starts with Lemma 4, taken first, and then follows the games of its theorem. Where these write trapdoors at all positions, Lemma 4 replaces their write and adds only $`\epsilon_{\rm td}`$. In each proof a store follows tags of the target's run on its digest, so Game 5 makes the one table true under $`\mathsf{ok}`$. At the start of the signing games the event passes to forgery at the release, as in section 5, and the signing theorem that the proof calls bounds it. We name $`X`$ and this theorem, and check the steps that restrict what an event may read.

*Static, quantum queries.* Take $`X`$ as in section 5. The event reads draws, messages, trapdoors and classical calls of honest code, so all games stay still. The strings that the lift hides up to $`\mathsf{KG}^\ast`$ are the openings of commitments and the engine's keys for draws. By (X1) the event reads none of them, only values from their streams, which these games hold as data. The hops of Game 2 write the reference string before the first query. Lemma 3 of the lift is Theorem C for such events, and Games 4 to 8 hold against the shadow. Theorem 1 of the lift bounds the release.

*Committees named late.* Lemma 1 of that file then keeps only its cells and the cap, at $`2^{-294}`$, and its Lemma 2 takes events that read trapdoors at $`C`$ alone. Its Lemma 3 carries the signing theorems. In the quantum forms the term $`2^{12}\mathsf{MLWE}_6`$ leaves the root, which lowers the bound, since $`a + (\sqrt{y} + x)^2 \le (\sqrt{a + y} + x)^2`$. Parts (a) and (c) take $`X`$ as in section 5, over leading runs, and part (d) as below.

In the remaining rows $`X`$ holds the candidates of runs, or of histories of processes, each with $`J`$ the set of all other positions.

*State reset or cloning.* Game 1 is as in section 5. A cell names a good party $`g`$, whose processes on the target form one run. Make the matrix at its position uniform, by 32 hops that $`\mathsf{Trap}'`$ covers, or $`\mathsf{Trap}`$ in the quantum form. The proof there applies Theorem C with $`g`$ as the only honest party and all other processes as part of the adversary, which is the reading with this $`J`$. Theorem 1 with Lemma B there, or Theorem 1 of the lift, bounds the release. The quantum form hides the same strings as above.

*Adaptive corruption, part (a) of Theorem B.* Lemma 4 is step (d) of its Game 1. Steps (a) to (c) and (e) hide keys, openings and the bytes behind draws, and by (X1) the event reads only drawn values. The candidate of the cell $`\varrho`$ does not read the trapdoor at $`i_0`$. Game 3 reads the run with this $`J`$. Each hop of the climb runs round 23 for $`h`$ and so holds $`\mathsf{m}^{(h)}`$, and the event reads it only after the pass, where the redraw forms it. The game $`\mathsf{KG}^\circ`$ keeps the aborts of step 5, and Lemma 3 there runs the proof of Theorem A, which covers the release.

*Part (b).* From Game 12 of [S] on, the simulator draws $`v`$ and $`b`$, and the event reads these draws. Read *released* in this way in the seven steps back and in $`\mathsf{D}_m`$, whose batches on the target run the same code. Each reduction of these steps runs the simulator and so decides the event. The step on the rounding of $`\Gamma`$ asks that the event read it through the verdicts alone, which holds. The proof of Lemma 6 there ends in the argument on the unseen accept bit, which bounds forgery at the release by $`\mathsf{core} + 2^{-299}`$. For fixed $`m`$ the events of different cells stay disjoint parts of this win. Resharings (Theorem C) keep the table and change no step above.

*The same, with quantum queries or state reset.* For quantum queries, the uses of Lemma 1 in groups 0 and 2 hide seeds, keys, gate values and openers, none of which the event reads, and the reductions for ML-KEM never read the event. The signing game goes on at the abort on bad keys, and the games of [section 4 there](adaptive-quantum-graupel.md#4-signing) hold for both notions. Under state reset a cell fixes one run of $`h`$. Part 1 of Theorem 4 goes as parts (a) and (b) above and part 2 as the quantum form, on the games of [section 4 there](resets-lift-graupel.md#4-falls-with-a-dealer) with several records, which also hold for both notions. The dummy game is read as in part (b).

*Lists named late, other committees.* The hops of Lemma 4 treat all seeds and positions alike and read no list, so they are free hops in the sense of [condition (H)](second-committees.md#3-three-lemmas). The candidate of a cell reads its one run. Part (3) of Theorem 5.1 maps a game with erasures to one in which an erased place stays honest. In the first game a place is honest up to the first read or control of its machine during its life, which is where the second game corrupts it. So an attempt that is released in the second game is answered in the first, with the same senders, and is released there too. $`\blacksquare`$

## 7. Time and limits

*Running time.* $`\mathcal{P}`$ is drawn only in the reductions of hop 2 in Lemma 4. The first call on a stream of zero row 1 at a new seed is made up of 829,440 draws from the table, on about $`2^{26}`$ bytes,<sup>[computed](../code/calc/graupel/release_trapdoor.py)</sup> and one product in $`R_2/q_i`$. At a rate of four cycles per byte, those bytes cost close to $`2^{28}`$ processor cycles. At its shortest, a call is one Keccak permutation: 24 rounds with some 130 word operations in each, executed three per cycle, for a total of $`2^{10}`$ cycles.<sup>estimated</sup> For every such seed the classical reduction keeps $`r_0`$ and $`r_1`$, which need less than $`2^{19}`$ bytes. In superposition, if every draw is made by scanning the table, a call costs roughly $`2^{40}`$ bit operations,<sup>[computed](../code/calc/graupel/release_trapdoor.py)</sup> and one permutation of the hash about $`2^{17}`$ (24 rounds of 6,400 two-input gates).<sup>estimated</sup> It follows that these reductions may need up to $`2^{18}`$ times the running time of an adversary that aims every one of its calls at such seeds, and up to $`2^{23}`$ times in superposition. Core-SVP hardness is about 325 bits for the instance under the escrow and 181 for ML-DSA-65.<sup>[estimated](../security/margins.md#instances)</sup> The remaining reductions up to $`\mathsf{KG}^\ast`$ form candidates, decode a table and compute blocks in the clear. Doing so adds at most a repetition of the work that the honest parties do.

*Limits.*

- Neither the opener nor the verdict is learned by any party, so none of the parties can maintain this count.
- Theorem 2 is restricted to static corruption and classical queries, and it makes claims about the table and about $`\mathbf{t}`$. That the shares are true still requires $`T`$ honest parties ([Theorem 2 of [K]](graupel-keygen.md#9-true-shares)).

*Formal verification.* The statements in this file are not formalized in Lean. After the real key generation, the Lean development checks the count at the release only [with <i>T</i> or more honest parties](graupel-keygen.md#11-what-does-lean-cover). The trapdoor in the halves, the candidates and the count for any number of honest parties are proved without machine checking.

*Sources.* The trapdoor hidden statistically in two uniform halves uses the construction of [Micciancio and Peikert, 2012](https://eprint.iacr.org/2011/501) (section 5.2). Lemma 1 proves regularity with the argument of [Lyubashevsky, Peikert and Regev, 2013](https://eprint.iacr.org/2013/293) (Theorem 7.4), recast for Gaussians in the basis of the specification. The bounds on Gaussian sums over lattices are Lemmas 1.4 and 1.5 of [Banaszczyk, 1993](https://doi.org/10.1007/BF01445125).
