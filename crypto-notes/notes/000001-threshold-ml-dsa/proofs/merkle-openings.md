# A lower bound on Merkle openings

This page proves a lower bound on how long a hash-based opening is on average, an opening being the part of a proof that certifies one linear claim about committed words. Next it works the bound out for the outer proof of [two-layer Moraine](../ideas/aggregate/moraine-two-layer.md), whose bytes are mostly the opening. It assumes [the account of the outer proof's size](../ideas/aggregate/outer-proof.md#opening-the-commitment) and [the model of round errors](aggregate-rounds.md#1-the-model).

These openings proceed in levels. The prover folds the committed table level by level, commits to the folded table of each level with a Merkle tree, and answers queries with leaves and the sibling digests along their paths. Section 2 states its theorem for a class of these openings: they are compiled with a random oracle, and their honest prover grinds up to $`2^g`$ calls per round on average. When the table is uniform, any opening in the class that is round-by-round sound to $`2^{-\lambda}`$ has honest proofs whose mean length is bounded below by an explicit sum.

The first half of the proof, in section 3, argues that soundness forces the queries to spread out: a prover that could steer all of them into a set with fewer leaves than the message has rows could pass a false claim, and a Johnson-bound analysis lets that prover have larger sets. The second half, in section 4, argues that each query forces bits that survive every coding of the proof, whether digests of siblings that the verifier never opens or symbols that determine the table. With a uniform table sized for the outer circuit and 142 bits per round, the mean length cannot drop below 20.9 kB, and on the Johnson bound it cannot drop below 39.5 kB. [Section 6](#6-figures) holds the built opening of the small [system 24](../specs/aggregate-proof-system.md#10-parameters) up to these bounds. In [Table 1](#6-figures) the first row, at 125.8 bits per round, is conditional on an assumption (A) about a cheating prover, stated with the table.

## 1. The class

Let $`\mathbb{K} \subseteq \mathbb{E}`$ be finite fields. A statement is a committed word, an $`\mathbb{E}`$-linear weight $`\Lambda`$ and a claim $`\Gamma \in \mathbb{E}`$. The honest word encodes a table $`W`$ over $`\mathbb{K}`$, of $`\lvert W \rvert`$ bits, with $`\Lambda(W) = \Gamma`$. An opening is a public-coin IOP of $`R`$ rounds, compiled with a random oracle $`H`$ into a string $`\pi`$.

- **C1, levels.** Level $`i = 0, \ldots, J`$ has a message $`W_i`$ of $`\kappa_i`$ rows and $`c_i \ge 2`$ columns, over $`\mathbb{K}`$ at level 0, where $`W_0 = W`$, and over $`\mathbb{E}`$ later. A linear MDS code over the field of the message encodes each column to the length $`n_i = 2^{D_i} \ge 2\kappa_i`$, and $`\kappa_i`$ is a power of two. Leaf $`x`$ holds the $`c_i`$ symbols at position $`x`$, or an invertible linear image of them that $`x`$ alone fixes.
- **C2, folds.** In a fold round the prover sends a polynomial $`p`$, of a degree bound two or more, with $`p(0) + p(1)`$ equal to the running claim. The verifier draws $`r \in \mathbb{E}`$, and $`p(r)`$ is the new claim. The polynomial $`p^\ast`$ of a message sums to its value under the running weight, and $`p^\ast(r)`$ is the value after the fold. Coins that pass their tests fix $`a, a' \in \mathbb{E}^{c_i}`$: the columns fold to $`W_{i+1} \in \mathbb{E}^{\kappa_i}`$ by $`a`$, and the weight folds by $`a' \ne 0`$. So $`\kappa_i = \kappa_{i+1}c_{i+1}`$. Each fold round has a set of *bad* coins that earlier coins fix. With no bad coin the entries of $`a`$ span $`\mathbb{E}`$ over the field of the message, and the chances of bad coins, each at its worst prefix, sum to at most $`\epsilon_a`$ over the rounds. The honest prover commits the encoding of each true fold and sends $`W_{J+1}`$, the message of level $`J + 1`$.
- **C3, samples and queries.** Once the word of a level is fixed, rounds of *samples* may come: the verifier draws linear forms on the message as folded so far, and the prover sends their values. Later coins add multiples of each form to the weight and of its value to the claim, before the message of the next level is fixed, and neither depends on $`\Lambda`$. Level $`i + 1`$ starts once $`W_{i+1}`$ is committed or sent. After this, and after any samples on $`W_{i+1}`$, one draw gives a non-empty set $`Q_i`$ of leaves. A query *meets* if its leaf, folded by $`a`$, equals the symbol of the codeword of $`W_{i+1}`$. What queries add to the running weight does not depend on $`\Lambda`$, and what they add to the claim is its true value on $`W_{i+1}`$ if they meet.
- **C4, completeness.** A prefix at level $`i`$ that ends with a draw is *clean* if the queries of all levels below $`i`$ are drawn and met, all tests passed, each $`p`$ summed to its claim, each sample was true of the message of its level, the word of the present level encodes a message, and the running claim is true of this message as folded so far. From a clean prefix the honest continuation is accepted whenever the later tests pass.
- **C5, grinding.** The draw of a round, a test with the coins, has a fixed distribution. Compiled, it is the answer of $`H`$ at an input that holds a nonce and the transcript, coins included, or a chaining value of it that the prover has already obtained. $`H`$ is a uniform table on the inputs up to some length. With chance $`1 - \epsilon`$ an honest run *succeeds*: its calls stay in the table, no two chaining values collide, and the proof is accepted. Over its whole run the prover calls at most $`2^g`$ inputs of one round in the mean over all runs, that of its proof among them, and it may pick among them by any rule.
- **C6, trees.** Each level has a binary tree with digests of 256 bits, and a call for a node names tree and node. The verifier holds $`\Lambda`$, $`\Gamma`$ and the first root, reads $`\pi`$ from the left and knows where it ends. On an honest proof it obtains $`W_{J+1}`$, calls $`H`$ for each queried leaf and each node above, and calls under the name of a node only at the true input.
- **S, soundness.** For every weight the IOP has round-by-round soundness error $`2^{-\lambda}`$, where a statement is false if its word encodes $`W`$ and $`\Gamma \ne \Lambda(W)`$. Put $`B = \lambda - g - \log_2(1/(1 - \epsilon))`$, with $`R2^{-B} \le 1/4`$.

Scalar folds by sumcheck with samples outside the domain, as in [Arnon et al., 2024](https://eprint.iacr.org/2024/1586), are one kind of opening in this class, for multilinear weights and rates of at most 1/2, when compiled as C5 and C6 ask. Means and chances of honest runs in the statements below are taken given success.

Let $`p_S`$ be the chance that the draw of C3 passes its test with $`Q_i \subseteq S`$. Put $`s_i = \kappa_i - 1`$. An opening *rests on the Johnson bound* if $`p_S \le 2^{-\lambda}`$ for all sets of $`\lceil \sqrt{(\kappa_i - 1)n_i} \rceil - 1`$ leaves, as an analysis shows that grants a false message any set of this size. Then $`s_i`$ is this number.

## 2. The theorem

At one level let $`m_h`$ count the nodes at height $`h`$ above $`Q`$. Put $`\ell_0 = \lvert W \rvert/\kappa_0 - B`$, $`\ell_i = (c_i - 1)B`$, $`d_i(h) = \min(256, 2^h\ell_i)`$, $`P_0 = \lvert W \rvert - B`$ and $`P_j = (\kappa_{j-1} - 1)B`$. Pick counts $`K_h \le 2K_{h+1}`$ with $`K_D = 1`$ and $`K_0 \le s_i`$, a real $`C_i`$ and $`\mu_i \ge 0`$, and put

```math
\mathsf{cost}_i(Q) = m_0\ell_i + \sum_{h \lt D} (2m_{h+1} - m_h)\, d_i(h), \qquad 2^{-\Psi_i(Q)} = \prod_{h \lt D} \prod_{u \lt m_h} \frac{K_h - u}{2K_{h+1} - u},
```

read as zero if some $`m_h \gt K_h`$. Put $`\beta_i = -\log_2(2^{-B} + 2^{-C_i})`$, $`\sigma_i = \mu_i(C_i - \beta_i)`$ and $`v_i = \mu_i\beta_i + \min_Q(\mathsf{cost}_i(Q) - \mu_i\min(\Psi_i(Q), C_i))`$.

**Theorem.**<sup>proof</sup> For each weight and a uniform table $`W`$, the mean length of the honest $`\pi`$ in bits is at least

```math
\min_{0 \le j \le J + 1} \Big( \sum_{i \lt j} v_i + P_j - \sum_{i \ge j} \sigma_i \Big) - (\log_2 \lvert \mathbb{E} \rvert - B) - \frac{h(\epsilon) + 2^g\epsilon_a\lvert W \rvert}{1 - \epsilon} ,
```

where $`h`$ is the binary entropy. The term for $`j \le J`$ is a run that shows the whole message of level $`j`$, which a prover may choose once it knows all queries. The size of the field enters through the second term alone, which is the claim at its true width.

## 3. What soundness forces

**Lemma 1 (doom).** Each test passes with chance at least $`(1 - \epsilon)2^{-g}`$. Given that the tests pass, a doomed prefix stays doomed through all later rounds except with chance $`1/4`$. A clean prefix is not doomed.

*Proof.* Whether the prover makes a $`u`$-th call of a round is fixed before its answer is drawn. So for each event on draws whose chance is at most $`\xi`$ at each prefix, the calls that meet it number at most $`2^g\xi`$ in the mean over all runs (Wald's identity). In a run that succeeds one call passes the test, so $`1 - \epsilon \le 2^g\mathsf{pass}`$. Given a pass, a round leaves doom with chance at most $`2^{-\lambda}/\mathsf{pass} \le 2^{-B}`$. If a clean prefix were doomed, some honest continuation with passed tests would be doomed, so refused, against C4. $`\square`$

**Lemma 2 (queries).** For each set $`S`$ of $`s_i`$ leaves, $`p_S \le 2^{-\lambda}`$, and the honest $`Q_i`$ lies in $`S`$ with chance at most $`2^{-B}`$.

*Proof.* Let $`\lvert S \rvert = \kappa_i - 1`$, and fix $`\Delta \ne 0`$ in $`\mathbb{E}^{\kappa_i}`$ whose codeword is zero on $`S`$. Take the encoding of any $`W`$, a uniform $`\Lambda`$ and a false $`\Gamma`$. A prover sends polynomials that sum to their claims, answers samples truly and commits true folds up to level $`i`$. Condition on passed tests. The coins are independent of $`\Lambda`$, so by C2 and C3 the weight $`\Lambda'`$ after the folds of level $`i`$ is an onto affine function of $`\Lambda`$, and $`\Lambda'(\Delta) = 0`$ has chance $`1/\lvert \mathbb{E} \rvert \le 1/2`$. Where $`\Lambda'(\Delta) \ne 0`$ the prover goes on with $`W_{i+1} + \theta\Delta`$, for the $`\theta`$ that makes the running claim true, and answers the samples on this message truly. By Lemma 1, for some statement such a prefix is doomed just before the draw of $`Q_i`$. A draw that passes with $`Q_i \subseteq S`$ gives a clean prefix, so it leaves doom. On the Johnson bound the first claim is the definition. The second follows by Wald's identity, over the chance $`1 - \epsilon`$ of success. $`\square`$

**Lemma 3 (width).** $`\log_2 \lvert \mathbb{E} \rvert \ge B`$.

*Proof.* Take the encoding of $`W`$ and $`\Gamma = \Lambda(W) + \delta`$ with $`\delta \ne 0`$, and answer samples truly. By Lemma 1 some prefix before the first fold round is doomed, and its claim is still off by $`\delta`$. Some $`r_0`$ is drawn in this round, with a passed test, with chance at least $`(1 - \epsilon)2^{-g}/\lvert \mathbb{E} \rvert`$. Send $`p^\ast + \delta e`$, where $`e = (X - r_0)/(1 - 2r_0)`$, or $`e = 2(X - r_0)^2`$ if $`2r_0 = 1`$. Then $`e(0) + e(1) = 1`$ and $`e(r_0) = 0`$, so this draw gives a clean prefix, and its chance is at most $`2^{-\lambda}`$. $`\square`$

**Lemma 4 (any distribution of queries).** The mean of $`\min(\Psi_i(Q_i), C_i)`$ is at least $`\beta_i`$.

*Proof.* Going down from the root, keep $`K_h`$ of the $`2K_{h+1}`$ children of kept nodes, uniformly. A fixed $`Q`$ lies in the kept leaves with chance $`2^{-\Psi(Q)}`$. So the mean of $`2^{-\Psi(Q_i)}`$ is the chance that $`Q_i`$ lies in an independent set of at most $`s_i`$ leaves, at most $`2^{-B}`$ by Lemma 2. Apply Jensen's inequality to $`2^{-\min(\Psi, C)} \le 2^{-\Psi} + 2^{-C}`$. $`\square`$

If all nodes above the leaves are kept, $`\Psi`$ is a function of $`m_0`$, and the mean of $`m_0`$ is at least $`\beta/\max_m(\min(\Psi(m), C)/m)`$. For a code of rate $`\rho`$ this is about $`B/\log_2(1/\rho)`$, or twice that on the Johnson bound, where this count is far below $`s`$.

## 4. From queries to bytes

In an honest run a node of tree $`i`$ is in $`A_i`$ if the verifier calls it and each node above it. Let $`T_i`$ be the leaves in $`A_i`$, $`t_i`$ their number, and $`F_i`$ the children of nodes of $`A_i`$ that are not in $`A_i`$. With the coins of the run fixed, the leaves in all $`T_i`$ and $`W_{J+1}`$ are a $`\mathbb{K}`$-linear image of $`W`$. Let $`\varrho`$ be $`\log_2`$ of the size of this image.

**Lemma 5 (encoding).** The mean length of $`\pi`$ is at least the mean of $`256\sum_i \lvert F_i \rvert + \varrho`$, less $`\log_2 \lvert \mathbb{E} \rvert + h(\epsilon)/(1 - \epsilon)`$.

*Proof.* Fix the prover's own coins, and encode the uniform pair $`(W, H)`$ as follows. A flag of length $`\log_2(1/(1 - \epsilon))`$ or $`\log_2(1/\epsilon)`$ says if the run succeeds. If not, write the pair plainly. Else write $`\Gamma`$ and the first root. Run the verifier, and write the bits of $`\pi`$ and the answers to new calls in the order in which it takes them, but leave out the answer under the name of the first root, which is that root. A decoder now holds the coins, the leaves in all $`T_i`$, $`W_{J+1}`$, and the digests of all $`F_i`$, which stand in the inputs of their parents. Write the index of $`W`$ among the tables that fit, in $`\lvert W \rvert - \varrho`$ bits. The decoder forms all messages and climbs all trees. Write the answers that it lacks, in its order and then for all other inputs. No node of $`F_i`$ was called, and true inputs differ by their names, so $`1 + \sum_i \lvert F_i \rvert`$ answers of 256 bits are never written as answers. The code is prefix-free, with logarithms of counts as lengths, so its mean length is at least $`\lvert W \rvert + \lvert H \rvert`$. Over the prover's coins the flag takes $`h(\epsilon)`$ bits in the mean. $`\square`$

**Lemma 6 (rank).** In each run with no bad coin $`256\sum_i \lvert F_i \rvert + \varrho \ge B + \min_j \left(\sum_{i \lt j} \mathsf{cost}_i(Q_i) + P_j\right)`$.

*Proof.* Let $`j`$ be the first level with $`t_j \ge \kappa_j`$, or $`J + 1`$. If $`j = 0`$, the leaves fix $`W`$ and $`\varrho = B + P_0`$. Otherwise let $`\mathsf{rk}_i`$ be the rank over $`\mathbb{E}`$ of what is shown from level $`i \ge 1`$ on, as linear forms on $`W_i`$, so $`\mathsf{rk}_j = \kappa_{j-1}`$. Let $`i \lt j`$. By MDS the leaves in $`T_i`$ take all values, and the messages on which they vanish have each column free in a space of dimension $`\kappa_i - t_i`$. Since $`a`$ spans $`\mathbb{E}`$,

> (O) these messages fold onto a set that holds a subspace over $`\mathbb{E}`$ of dimension $`\kappa_i - t_i`$.

On it the later forms keep the rank $`\mathsf{rk}_{i+1} - t_i`$ or more. So $`\mathsf{rk}_i \ge t_i(c_i - 1) + \mathsf{rk}_{i+1}`$ for $`i \ge 1`$, and by Lemma 3

```math
\varrho \ge t_0 \lvert W \rvert/\kappa_0 + \max(0, \mathsf{rk}_1 - t_0)\log_2 \lvert \mathbb{E} \rvert \ge t_0 \lvert W \rvert/\kappa_0 + (\mathsf{rk}_1 - t_0)B \ge \sum_{i \lt j} t_i\ell_i + \kappa_{j-1}B .
```

A leaf of level 0 folds onto $`\mathbb{E}`$, so $`\ell_0 \ge 0`$. $`A_i`$ holds the nodes above $`Q_i`$, which have $`2m_{h+1} - m_h`$ further children at height $`h`$. Such a child lies in $`F_i`$, or it is a leaf of $`T_i`$, or both its children are again of these kinds. By induction on $`h`$ its subtree adds $`d_i(h)`$ or more to $`256\lvert F_i \rvert + t_i\ell_i`$. $`\square`$

*Proof of the theorem.* Let $`X`$ be the minimum of Lemma 6, and $`Y = \sum_i \mu_i(\min(\Psi_i(Q_i), C_i) - \beta_i)`$. In each run $`X - Y`$ is at least the minimum of the theorem: a level below the $`j`$ that attains $`X`$ gives $`v_i`$ or more, and each other level takes at most $`\sigma_i`$. By Lemma 4 the mean of $`Y`$ is not negative. By Wald's identity a run has a bad coin with chance at most $`2^g\epsilon_a/(1 - \epsilon)`$, and there Lemma 6 loses at most $`B + X \le \lvert W \rvert`$. Lemmas 5 and 6 end the proof. $`\square`$

The terms $`\sigma_i`$ for $`i \gt j`$ are needed: on two trees of 16 leaves the sum without them passes the least mean over joint distributions.<sup>[computed](../code/calc/obstacles/merkle-openings.py)</sup>

## 5. Sampled affine folds

[The built opening](../specs/aggregate-proof-system.md#73-the-opening), read as a protocol of its own, keeps C1 and C4 to C6 and changes two clauses. In C2 a level folds $`k`$ times by coefficients $`1 + u`$ and $`u + u'Z`$, on [a message of four elements](aggregate-rounds.md#3-one-affine-fold-with-five-samples). The fold is a polynomial of degree below $`\kappa + k`$, whose table $`W_{i+1}`$ goes on while the $`k`$ coefficients $`o`$ above it are sent. A query meets if the folded leaf is the value of this polynomial. In C3 samples are merged after the next fold, by their folded values, and the last five of a level only after $`W_{i+1}`$ is fixed, so *clean* asks that the fold meets these five. C4 holds for the listing, with its refusals at $`u = 1`$ and at equal points among the tests. The prover's message of a fold makes the new claim true of the true fold ([the proof of Lemma 7](aggregate-rounds.md#3-one-affine-fold-with-five-samples)), also in the last rounds, where $`u' = 0`$. True halves fold to true samples (the proof of Lemma 6 there), the queries of a true fold meet, and a rebuilt element of a last row is the true one, since its coefficient is not zero. By [Lemma 9](aggregate-rounds.md#4-the-running-weight) merges and overflow keep the claim true, and the last weight is the true one. Openings of this form that meet S are our second class. Add the $`o`$ to what Lemma 5 shows.

**Proposition 7.**<sup>proof</sup> The theorem holds for the second class over the fields of $`2^{64}`$ and $`2^{128}`$ elements with uniform coins and $`c_0 \ge 5`$, at $`\epsilon_a = 2^{-63}`$. For $`s_i = \kappa_i - 1`$ it needs $`k \ge 5`$ at each level.

*Proof.* Three lemmas change.

- *Lemma 2.* Let $`\Delta`$ be the polynomial whose roots are the points of $`S`$ and the last five samples, of degree at most $`\kappa + 4 \lt \kappa + k`$. The weight on the table is onto in $`\Lambda`$. The table of $`\Delta`$ is zero only if the points of all rows below $`\kappa`$ are roots ([overflow](aggregate-rounds.md#4-the-running-weight)), so only if a sample hits a fixed one of them that $`S`$ lacks. So the weight vanishes on $`\Delta`$ with chance at most $`6/\lvert \mathbb{E} \rvert`$.
- *Lemma 3.* Change only the part $`\Phi`$ of the fold's message.
- *Lemma 6.* The $`o`$ add $`k`$ to the rank and $`k`$ to the dimension, so (O) serves as before. Columns that vanish on $`T`$ are multiples of one polynomial of degree $`t`$. Column 0 has the constant coefficient $`\prod(1 + u) \ne 0`$, which gives (O) at later levels. At level 0, columns 1, 2 and 4 have this constant times $`\alpha = (u + u'Z)/(1 + u)`$ for the coins of three rounds. Call a pair of coins bad if its $`\alpha`$ lies in the span over $`\mathbb{K}`$ of 1 and the earlier ones. Each $`\alpha`$ is uniform on all but a share $`2^{-128}`$ of the affine polynomials, a space of dimension 4 over $`\mathbb{K}`$, so these chances sum to under $`2^{-63}`$. With no bad pair the four span this space, and so all constants of $`\mathbb{E}`$. $`\square`$

The built opening rests on the Johnson bound at $`\lambda = 142`$ and $`g = 28`$: its query lines ([Table 2](aggregate-rounds.md#7-the-pinned-parameters)) bound $`p_S`$ for sets of $`A + k - 2`$ leaves, where $`(A - 1)^2 \gt n(\kappa - 1)`$, and no round grinds more than 27.75 bits. On the Johnson bound S enters through Lemma 3 alone, and symbols of $`128 \ge B`$ bits take its place. A run fails with chance $`\epsilon \lt 2^{-38}`$, where the whole proof [starts again with a new counter word](../specs/aggregate-proof-system.md#73-the-opening).<sup>[computed](../code/calc/aggregate/spec-numbers.py)</sup> The last term of the theorem is under 0.002 bits.

## 6. Figures

The outer circuit commits 786,432 words of 64 bits for one inner proof and up to 1,024 keys ([systems 24 and 26](../specs/aggregate-proof-system.md#10-parameters)). For each shape of levels with codewords of at most 64 GB the script bounds from below the value of the theorem at one choice of $`K`$, $`C`$ and $`\mu`$, and it takes the least bound. It sets $`g = 28`$ and takes fields of at most $`2^{256}`$ elements, where the second term is under 20 bytes. It takes $`\epsilon`$ and $`\epsilon_a`$ as zero, and values as small as those of section 5 change no figure.

| Bits per round | $`s`$ | 786,432 words | $`2^{18}`$ | $`2^{15}`$ | $`2^{10}`$ |
|-|-|-|-|-|-|
| 125.8 | $`\kappa - 1`$ | 17.7 | 14.6 | 10.1 | 4.4 |
| 142 | $`\kappa - 1`$ | 20.9 | 17.3 | 11.9 | 5.0 |
| 128 | Johnson | 34.3 | 27.5 | 19.8 | 8.1 |
| 142 | Johnson | 39.5 | 31.8 | 22.5 | 8.1 |

**Table 1.** Lower bounds on the mean length in kB, rounded down, by the words of the table. For each table of the class with 707,788 to 786,432 words the third column is lower by under 2%, since the bound rises with the width of a leaf.<sup>[computed](../code/calc/obstacles/merkle-openings.py)</sup>

System 24 is the small system, and its built opening, with both roots and its nonces counted, needs at most 51,297 bytes.<sup>[computed](../code/calc/obstacles/merkle-openings.py)</sup> Any opening on that table that falls under the theorem or Proposition 7 and rests on the Johnson bound at 142 bits, with $`g = 28`$ and within these caps, is on average under 12 kB shorter than the built one. Another level of recursion can make the table smaller, and the bounds go down slowly as it does. A BLS signature is 48 or 96 bytes, by variant, and the smallest entry of Table 1 is over 45 times the larger.

Behind the first row is an attack. Assumption (A) says that for every level and every $`S`$, the prover of Lemma 2, on a false statement and having passed the tests, reaches a prefix at which the weight does not vanish on $`\Delta`$. Starting from such prefixes, it redraws this level's queries, and the draw of the first fold round, with new nonces or messages, at $`2^{17.6}`$ gates a try on average. It completes a clean prefix with probability 0.99, and all its other work in the attack needs fewer than $`2^{138}`$ gates. These three figures are part of (A). After $`0.72 \cdot 2^{125.8}`$ tries, at under $`2^{142.93}`$ gates, it has hit an event of chance $`2^{-125.8}`$ a draw with probability above 0.51.<sup>[computed](../code/calc/obstacles/merkle-openings.py)</sup> Under (A), then, Lemmas 2 and 3 hold at $`\lambda = 125.8`$, and the theorem with them, for every opening that fulfils the clauses of section 1 or of Proposition 7, with the exception of S, and that no attack of $`2^{143}`$ gates breaks with chance one half, independently of its analysis.<sup>proof</sup> A script runs the prover of Lemma 2 on one level at small sizes over a prime field, both with plain folds and with the folds of section 5. The false claims it makes pass when all queries lie in $`S`$.<sup>[computed](../code/calc/security/attacks-opening-false-message.py)</sup>

One call of Keccak-f, at [an estimated 2<sup>17.2</sup> gates](../security/recursion-inner-game.md#security-target-in-gates), fits into the $`2^{17.6}`$ gates allowed for a try. Every bit added to the cost of a try subtracts one bit from $`\lambda`$, and at 124.6 bits the bound is 17.5 kB.<sup>[computed](../code/calc/obstacles/merkle-openings.py)</sup> In the built opening, the last five points of a level are followed by five merging coins of that level. This makes the weight on $`\Delta`$, for each $`\Lambda`$, a polynomial of degree 2 in fresh coins. It is the zero polynomial only if five earlier points are roots of $`\Delta`$, so it vanishes with chance about $`2/\lvert \mathbb{E} \rvert`$. System 24 has $`2^{33}`$ and $`2^{28}`$ values for its query nonces, while about $`2^{27}`$ and $`2^{16}`$ calls go into a new tree or last fold. On these numbers a try costs about one compression of SHA-512, reckoned at $`2^{18.3}`$ gates from 760 additions of 64 bits at five gates a bit plus 73,000 other gates.<sup>estimated</sup> Under this hash the relevant figure is the one at 124.6 bits, which allows $`2^{18.8}`$ gates a try, and not the first row.

## 7. Limits

- The table is assumed uniform. The bound ignores both relations that a circuit imposes between words and what earlier messages of a proof reveal about them.
- Not in the class: shorter digests, codes of other lengths, folds without sumcheck, first folds whose coefficients span only part of $`\mathbb{E}`$, verifiers that search for bits the proof leaves out, and lattice commitments.
- An analysis that uses the Johnson bound on just part of the tree need not fit the definition of section 1, and an opening analysed this way is covered by the rows with $`s = \kappa - 1`$ and no others.

## Credit

Scalar folds by sumcheck with out-of-domain samples are defined as in [Arnon et al., 2024](https://eprint.iacr.org/2024/1586). Section 1 puts them in its class for multilinear weights and rates up to 1/2, when compiled according to C5 and C6. Section 5's sampled affine folds are a second class. The Johnson bound and Wald's identity are standard results.
