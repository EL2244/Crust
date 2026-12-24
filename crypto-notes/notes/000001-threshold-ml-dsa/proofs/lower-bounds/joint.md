# What a jointly secret nonce costs

This file collects the model, the theorems and the proofs that support [jointly secret nonces](../../ideas/walls/joint-nonces.md). There are companion files on [shared seeds and nonces with no range](joint-seeds.md), [short shares](short-shares.md) and [linear votes](linear-votes.md). The claims are formulated in [Lean](../../lean/LowerBounds/Joint/Statement/Nonce.lean), and [a script](../../code/calc/bounds/joint.py) computes the tables and most other numbers.

## 1. Results

A Schnorr nonce is a sum of pieces modulo the group order. Because it is uniform, it wraps around the modulus, and even one honest piece hides it completely. An ML-DSA nonce is short and cannot wrap. Each congruence it satisfies becomes an equation over the integers, and the parties are forced to split its variance among themselves.

The main theorem makes this division quantitative. It is stated for a nonce of degree $`D`$ in the parties' views, where a sum of pieces has degree 1. If such a nonce has width $`W`$ with $`2^DW \lt q`$ and the protocol uses only messages, the variances that individual parties hide are together at most $`D`$ times the variance of the nonce. In particular, at least one of $`T`$ parties hides at most $`D/T`$ of it (Theorem 1). Hiding more is impossible inside the model of Theorem 1, and we bound the cost of two ways of leaving it. The first is two-party calls, oblivious transfers for instance: to hide the standard's nonce to within 10 bits, each pair must make about 7.5 bit OTs per coordinate (Theorem 4). The second routes messages through helpers that sit outside the coalitions (Theorem 7). Section 8 gathers more ways out, among them computational hiding, and situates each design with respect to the model.

The bounds hold against an unbounded predictor and assume nothing about hardness, and the coalition is given the key. Each bound identifies the expense of hiding more: part of the variance, calls, or bits sent through helpers.

| | Setting | Bound | Lean |
|-|-|-|-|
| Theorem 1 | messages alone, any rounds, degree $`D`$, $`2^D W \lt q`$ | $`\sum_h V_h \le D \cdot \mathrm{Var}(Y)`$ | `protocol`, `stockWidth` |
| Theorem 2 | messages alone, degree 1, $`2W \lt q`$, the nonce leaves its interval with chance $`\varepsilon`$ and is clipped to it | $`\sum_h V_h \le \mathrm{Var} + 4T\varepsilon W^2`$ | `clipped` |
| Theorem 2b | messages alone, degree $`D`$ with $`2^DW \lt 2q`$ | more than $`D \cdot \mathrm{Var}(Y)`$ only for values at the two ends; at degree 3, for a uniform nonce on the standard's range, about a tenth of the variance more for each party from $`T = 10`$ on | `nearWrap`, `stockDegreeThree` |
| Theorem 3 | pairwise correlations, no message, $`4W \lt q`$ | $`\sum_h V_h \le 2 \cdot \mathrm{Var}(Y)`$ | `pairwise` |
| Theorem 4 | messages and ideal two-party calls, $`2W \lt q`$ | net of calls, the widths that $`m`$ parties hide add up to at most $`W + m`$, and the variances to at most $`\sigma^2 + m/12`$; to hide the standard's nonce up to 10 bits a pair needs 7.5 bit OTs per coordinate, or about 2 OTs of long strings | `callsBox`, `calls`, `stockCalls`, `callsClipped` |
| Theorem 5 | shares of a nonce that is uniform on $`2\delta`$ consecutive points in the view of each side, $`3\delta \le q`$ | each coordinate gives one Rabin OT against passive parties | `nonceGivesOT`, `nonceGivesOTTests` |
| Proposition 6 | an engine among at most $`2T - 2`$ parties that makes shared products, secure against any $`T - 1`$ passive parties | it gives oblivious transfer | `productGivesOT` |
| Theorem 7 | messages alone, with helpers outside two coalitions, $`2W \lt q`$ | the same bits pass through the helpers | `helpers`, `helpersVar` |
| Theorem 8 | width $`W`$ with $`2W \lt q`$, and a premise of hiding on accepted responses alone | the same two bounds | `acceptedCalls`, `acceptedHelpers` |
| Theorem 9 | a premise on boxes, with a width for each coordinate | the bound on calls once the commitment is open | `caught` |

## 2. Model

**Parties and coins.** There are $`T`$ parties, and a coordinator counts as one of them. Party $`i`$ has fresh coins $`X_i`$. The coins are independent of each other and of the *key* $`\kappa`$, which holds all long-term material and all public data, random oracles included. All spaces are finite.

**Steps.** For each $`\kappa`$ a protocol is a fixed list of steps. In a *message*, party $`i`$ sends party $`j`$ a function of its coins and of what it has received. In a *call*, parties $`i`$ and $`j`$ give inputs $`a`$ and $`b`$ to an ideal function $`\mathcal{F}`$, and $`j`$ alone receives $`\mathcal{F}(a,b)`$. A protocol is *plain* if it has no call. The *view* of a party is $`\kappa`$, its coins and what it has received. A fixed list loses nothing for messages, since parties can take turns and send empty ones.

**The nonce.** $`Y`$ is one coordinate of the nonce, read as a real number. It has *width* $`W`$ if it never leaves an interval of length $`W`$. It has *degree* $`D`$ modulo $`q`$ if $`Y \equiv \sum_e \phi_e \pmod q`$, where $`e`$ runs over sets of at most $`D`$ parties and $`\phi_e`$ is a real function of the views in $`e`$. Degree 1 is a sum of pieces, the form that every linear response $`\mathbf{z} = \sum_i \mathbf{z}^{(i)}`$ needs.

**The moment.** The list may stop at any moment at which the pieces are fixed, and the theorems hold there. The bounds on entropy (Theorems 4, 5, 7 and 8) are read before the commitment opens. An opened $`\mathbf{w}_1`$ shows 6,144 of the 25,600 bits of the standard's nonce, and at such a deficit these bounds ask nothing of a pair, or of up to 27 parties. The bounds on variance (Theorems 1 to 3) keep their content: 19,456 bits stay hidden, and with them nearly all of the variance of each coordinate (heuristic). Theorem 9 treats the later moment. FROST's commitment, by contrast, fixes its nonce.

**Fresh coins.** The coalition holds $`\kappa`$, so only fresh coins hide. "The standard's nonce" below means an ideal uniform draw on its range. FIPS 204 expands the nonce from the key and 256 bits of $`\mathit{rnd}`$, so in this model it hides at most 256 bits, and a nonce that dealt material fixes hides nothing. The list of steps does not depend on the coins, so expected counts are means over keys, and a protocol that retries is counted at its longest run.

**Hidden variance.** $`V_h = \mathbb{E}\mathrm{Var}(Y \mid G_h)`$, where $`G_h`$ is the key together with the views of all parties but $`h`$. A nonce is *jointly secret* if the $`V_h`$ of every signer stays a fixed fraction of $`\mathrm{Var}(Y)`$ as $`T`$ grows.

Theorem 1 has four conditions, and the table pairs each with what fails without it.

| | Condition | What happens without it |
|-|-|-|
| H1 | The coalition is everyone but $`h`$, so it sees each message. | Two honest parties exchange secrets, and an honest majority multiplies with no assumption. |
| H2 | Coins are independent, and each message comes from one party. | An opened square hides a sign in full (Example C). |
| H3 | $`Y`$ has degree $`D`$. | The top bits of a uniform sum are hidden in full (Example A). |
| H4 | $`Y`$ has width $`W`$ with $`2^D W \lt q`$. | A scaled parity is hidden in full (Example B). |

The coalition is given the key for a reason. A response makes $`\mathbf{y} + c\mathbf{s}`$ public, and it is the spread of $`\mathbf{y}`$ given $`\mathbf{s}`$ that protects the key. Because $`G_h`$ contains all of the key, including the honest party's part, a small $`V_h`$ constitutes an attack only when the predictor $`\mathbb{E}[Y \mid G_h]`$ is efficient and reads no honest secret. That situation arises for pieces that each party draws locally, since the coalition subtracts the pieces it drew. For the cost in that case, see the [page on leakage](../../ideas/walls/leaks-and-counts.md) and the [page on local nonces](../../ideas/walls/local-nonces.md).

## 3. Two lemmas

Let $`X_1, \dots, X_T`$ be independent, and let $`E_i`$ average a function over $`X_i`$ alone. The $`E_i`$ are commuting orthogonal projections. The *part* of $`\Phi`$ on a set $`U`$ is $`\Phi_U = \prod_{i \in U}(1 - E_i)\prod_{i \notin U}E_i\Phi`$. This is Hoeffding's decomposition, and the *order* of $`\Phi`$ is the size of the largest $`U`$ with $`\Phi_U \ne 0`$.

**Lemma 1** (order; Lean `order`). $`\Phi = \sum_U \Phi_U`$, distinct parts are orthogonal, and

```math
\sum_h \mathbb{E}\,\mathrm{Var}(\Phi \mid X_{-h}) = \sum_U \lvert U\rvert\; \mathbb{E}\,\Phi_U^2 \le \mathrm{order}(\Phi)\cdot \mathrm{Var}(\Phi).
```

*Proof.* Expand $`\prod_i((1-E_i) + E_i)`$ for the sum. Two distinct parts differ at some $`i`$, where one lies in the image of $`E_i`$ and the other in its kernel. Now $`\Phi - E_h\Phi = \sum_{U \ni h}\Phi_U`$, so the $`h`$-th term is $`\sum_{U \ni h}\mathbb{E}\Phi_U^2`$, and each $`U`$ is counted $`\lvert U\rvert`$ times. The parts with $`U \ne \emptyset`$ carry $`\mathrm{Var}(\Phi)`$. ∎

Replacing the order by $`T`$ makes the inequality trivial. The reverse inequality, with the sum at least $`\mathrm{Var}(\Phi)`$, is the Efron-Stein inequality.

**Lemma 2** (no wrap; Lean `noWrap`). If $`\Phi`$ has width $`W`$ and degree $`D`$ modulo $`q`$ in the inputs $`X_i`$, and $`2^DW \lt q`$, then $`\Phi`$ has order at most $`D`$.

*Proof.* Choose $`D+1`$ inputs and a second value for each. The *mixed difference* is the alternating sum of $`\Phi`$ over the $`2^{D+1}`$ ways to pick values. Each $`\phi_e`$ misses one of the chosen inputs, so it cancels, and the difference is a multiple of $`q`$. It is a sum of $`2^D`$ differences of two values of $`\Phi`$, so its size is at most $`2^DW \lt q`$. Hence it is zero. The product of $`1 - E_i`$ over the chosen inputs is an average of such differences, so it kills $`\Phi`$, and $`\Phi_U = 0`$ whenever $`\lvert U\rvert \gt D`$. ∎

**Corollary** (rounding; Lean `degree`). Let $`Y`$ have width $`W`$, let $`Y - \eta`$ have degree $`D`$ with $`\lvert\eta\rvert \le E_0`$, and let $`2^D(W + 2E_0) \lt q`$. Then $`\sum_h \mathbb{E}\mathrm{Var}(Y \mid X_{-h}) \le D \cdot \mathrm{Var}(Y) + TE_0^2`$.

*Proof.* $`Y - \eta`$ has width $`W + 2E_0`$, so its order is at most $`D`$. The parts of $`Y`$ above order $`D`$ are then those of $`\eta`$, and they add at most $`T \cdot \mathbb{E}\eta^2`$ to the sum of Lemma 1. ∎

The corollary covers a homomorphic evaluation of degree $`D`$ on fresh plaintexts $`X_i`$, scaled down to $`q`$ with error $`\eta`$. Even with ciphertexts that hide perfectly, at low degree there is no joint secret beyond the error. At least one party hides at most $`D \cdot \mathrm{Var}(Y)/T + E_0^2`$.

## 4. Messages alone

**Theorem 1.** In a plain protocol, let $`Y`$ have width $`W`$ and degree $`D`$ modulo $`q`$, with $`2^DW \lt q`$. Then $`\sum_h V_h \le D \cdot \mathrm{Var}(Y)`$. So in every set $`S`$ of signers some $`h`$ has $`V_h \le D \cdot \mathrm{Var}(Y)/\lvert S\rvert`$.

*Proof.* Fix $`\kappa`$ and the transcript $`\tau`$, the list of all messages.

1. *The coins that give $`\tau`$ form a product set.* Each message is a function of its sender's coins and of earlier messages, so it restricts the coins of one party. Given $`(\kappa,\tau)`$ the coins are still independent, and each view is a function of that party's coins.
2. On this set $`Y`$ has width $`W`$ and degree $`D`$ in the coins. Lemmas 1 and 2 give $`\sum_h \mathbb{E}[(Y - E_hY)^2 \mid \kappa,\tau] \le D \cdot \mathrm{Var}(Y \mid \kappa,\tau)`$.
3. Each message has a sender or a receiver other than $`h`$, so $`G_h`$ fixes $`\tau`$ as well as $`X_{-h}`$. Thus $`E_hY`$ is a function of $`G_h`$, and $`V_h`$ is at most its mean squared error. Average over $`(\kappa,\tau)`$, with $`\mathbb{E}\mathrm{Var}(Y \mid \kappa,\tau) \le \mathrm{Var}(Y)`$. ∎

The bound is sharp. In a sum of $`T`$ fair signs each party hides $`\mathrm{Var}/T`$, and in the sum of all products of two signs each party hides $`2\mathrm{Var}/T`$.

In ML-DSA-65 the standard's nonce range has $`W = 2\gamma_1 - 1 = 1{,}048{,}575`$, and for accepted responses $`W = 1{,}048{,}182`$ (for a pass fixed by the messages). Because both are just over $`q/8`$, Theorem 1 applies to both up to degree 2. A nonce no wider than $`1{,}047{,}552`$, or 99.9% of the range, falls under it up to degree 3. With a 44-bit working prime as modulus, all of the range is covered to degree 23 at least.

In the worst case, a nonce with tails has no useful width. Theorem 2 gets around this by clipping.

**Theorem 2.** In a plain protocol, let the integer $`Y`$ be congruent to a sum of integer pieces, let $`2W \lt q`$, and let $`Y`$ lie outside an interval $`I`$ of length $`W`$ with chance $`\varepsilon`$. Let $`Y^\ast`$ be the point of $`I`$ nearest to $`Y`$. Then the hidden variances of $`Y^\ast`$ sum to at most $`\mathrm{Var}(Y^\ast) + 4T\varepsilon W^2`$.

*Proof.* As in Theorem 1 it suffices to treat independent inputs, since the bound is linear in $`\varepsilon`$. Write $`g = Y^\ast`$. Let $`X'`$ be an independent copy of $`X`$, let $`X^A`$ take the inputs in $`A`$ from $`X'`$, and put $`K(A) = \mathbb{E}g(X)g(X^A)`$. Then input $`h`$ hides $`K(\emptyset) - K(\lbrace h\rbrace)`$, and $`\mathrm{Var}(g) = K(\emptyset) - K(\text{all})`$. For disjoint $`A, B`$ let $`\Delta = g(X) - g(X^A) - g(X^B) + g(X^{A \cup B})`$. Swapping $`X`$ and $`X'`$ on $`A`$, or on $`B`$, keeps the distribution and negates $`\Delta`$, so

```math
\mathbb{E}\Delta^2 = 4\,\mathbb{E}[\Delta\, g(X)] = 4\big(K(\emptyset) - K(A) - K(B) + K(A \cup B)\big).
```

If all four values of $`Y`$ lie in $`I`$, then $`\Delta`$ is a multiple of $`q`$ of size at most $`2W`$, hence zero. Otherwise, with chance at most $`4\varepsilon`$, $`\lvert\Delta\rvert \le 2W`$. So the bracket is at most $`4\varepsilon W^2`$. Take $`A = \lbrace i\rbrace`$ and let $`B`$ grow one input at a time: $`\sum_{h \in B}(K(\emptyset) - K(\lbrace h\rbrace)) \le K(\emptyset) - K(B) + 4\lvert B\rvert\varepsilon W^2`$. ∎

The only requirement is $`2W \lt q`$, so the interval may be wide. A Gaussian nonce of deviation 124,000, [which passes the norm bound with chance 0.97](leak.md), falls outside an interval of width $`(q-1)/2`$ with chance $`5 \cdot 10^{-64}`$, and at least one party hides at most $`1/T + 2.2 \cdot 10^{-60}`$ of the variance of the clipped nonce.

At degree 3, the standard's range fails the condition of Theorem 1 by a tenth of a percent. Here an alternating sum can reach $`q`$, but only from values at the two ends of the interval. Theorem 2b bounds the resulting excess.

**Theorem 2b** ([Lean](../../lean/LowerBounds/Joint/Statement/NearWrap.lean)). In a plain protocol let $`Y`$ stay in an interval of width $`W`$ and have degree $`D`$, with $`2^DW \lt 2q`$. Put $`o = 2^DW - q`$, take $`a`$ with $`2^{D+1}a \gt o`$, and let $`\psi(Y)`$ be $`a`$ less the distance of $`Y`$ from the nearer end, or 0 if that is negative. Let $`p_v`$ be the chance that $`v`$ parties, each given one of $`D+1`$ colours at random, show every colour, and let $`C \ge 0`$ have $`v - D \le Cp_v`$ for all $`v \le T`$. Then $`\sum_hV_h \le D \cdot \mathrm{Var}(Y) + Cq^2\,\mathbb{E}\psi(Y)/(2^{D+1}a - o)`$.

*Proof.* Again take independent inputs, and fix a colouring. Let $`\Delta`$ be the alternating sum of $`Y(X^A)`$ over the $`2^{D+1}`$ unions $`A`$ of colour classes. Each term of $`Y`$ misses a colour, so $`\Delta`$ is a multiple of $`q`$, and $`\lvert\Delta\rvert \le 2^DW \lt 2q`$. If $`\lvert\Delta\rvert = q`$, the distances of the $`2^{D+1}`$ values from the ends sum to at most $`o`$, so their $`\psi`$ sum to at least $`2^{D+1}a - o`$. Hence $`\mathbb{E}\Delta^2 \le 2^{D+1}q^2\,\mathbb{E}\psi/(2^{D+1}a - o)`$. By swapping, as above, $`\mathbb{E}\Delta^2`$ is $`2^{D+1}`$ times the mass of the parts $`Y_U`$ whose $`U`$ shows every colour. Average over colourings: $`\sum_Up_{\lvert U\rvert}\mathbb{E}Y_U^2 \le q^2\,\mathbb{E}\psi/(2^{D+1}a - o)`$. Now put $`\lvert U\rvert \le D + Cp_{\lvert U\rvert}`$ into Lemma 1. ∎

For the uniform nonce at $`D = 3`$, $`o = 8{,}183`$, and with $`a = 1{,}023`$ the factor of $`C`$ equals $`0.094\,\mathrm{Var}(Y)`$. At $`T = 17`$, $`C`$ is 14.5 and some party hides at most 26% of the variance. At $`T = 67`$, $`C`$ is 64.1 and the bound is 14%. The bound tends to 9.4% as $`T`$ grows. If a coordinator takes part as an 18th party, one of 17 signers hides at most 27%, and it is this version that Lean proves. For $`4 \le T \le 12`$, $`C = 32/3`$, and the bound at $`T = 4`$ is slightly below 100%. A fixed share of 9.4% is consistent with the theorem, and hiding more is possible only at degree 4 and higher.

### The conditions are sharp

**Example A** (a value that wraps; Lean `uniformSum`). Let the $`X_i`$ be uniform on a finite group and $`Y = g(\sum_i X_i)`$ for any $`g`$. Given all inputs but one, the sum is still uniform, so each party hides all of $`\mathrm{Var}(Y)`$. A uniform residue $`\xi`$ modulo $`q`$ has degree 1 and width about $`q`$, against H4. Its top part $`\lfloor \xi/8 \rfloor`$ is short, but it is no sum of pieces, against H3.

**Example B** (parity; Lean `parityHidden`). For bits $`b_i`$ with $`k`$ ones, $`1 - 2(k \bmod 2) = (1-2)^k = \sum_j \binom{k}{j}(-2)^j`$, and $`\binom{k}{j}`$ is the elementary symmetric polynomial $`e_j(b)`$. So $`k \bmod 2 \equiv \sum_{j=1}^{D}(-2)^{j-1}e_j(b) \pmod{2^D}`$. Scaled by $`q/2^D`$, the parity has degree $`D`$ modulo $`q`$ and width $`W`$ with $`2^DW = q`$, and each bit hides all of it. So H4 cannot be relaxed to $`2^DW \le q`$. An integer form works at the real sizes: $`\frac{q-1}{8}(e_1 - 2e_2 + 4e_3)`$ modulo $`q`$ has degree 3, stays inside the standard's width up to $`T = 25`$, and is hidden almost in full by each of 17 parties (computed). It sits at the two ends, as Theorem 2b demands.

**Example C** (an opened square; Lean `openedSquare`). Let $`a = \sum_i a_i`$ with each $`a_i`$ uniform in a field of odd order, open $`a^2`$, and let $`r`$ be a fixed root of it. The sign $`a/r = \sum_i a_i/r`$ has width 2 and is a sum of pieces. Changing $`a_h`$ to $`a_h - 2a`$ keeps $`a^2`$ and the other pieces and flips the sign, so each party hides all of it. No single party could have sent $`a^2`$, against H2.

## 5. Pairwise correlations with no message

Party $`i`$ has an independent seed $`x_i`$. Each pair $`e = \lbrace i,j\rbrace`$ receives outputs $`\varrho_e = (r_{ij}, r_{ji})`$, drawn from $`(x_i, x_j)`$ and from coins fresh for that pair. The distribution of $`r_{ij}`$ given both seeds depends on $`x_i`$ alone. This is the ideal form of correlated OT, OLE and VOLE, whose inputs the seeds fix and whose masks are fresh. Party $`i`$ computes its piece $`y_i`$ from $`x_i`$ and its outputs.

**Theorem 3.** If $`Y \equiv \sum_i y_i \pmod q`$ has width $`W`$ and $`4W \lt q`$, then $`\sum_h V_h \le 2 \cdot \mathrm{Var}(Y)`$.

*Proof.* Given the seeds, the $`\varrho_e`$ are independent. Expand $`Y = \bar Y(x) + \sum_{U \ne \emptyset}Y_U`$ over sets $`U`$ of edges. A mixed difference of $`y_i`$ over some edges vanishes unless all of them touch $`i`$.

1. *Only stars survive.* Two disjoint edges, or the three edges of a triangle, share no vertex. The mixed difference of $`Y`$ over them is a multiple of $`q`$ of size at most $`4W`$, so it is zero. Hence $`U`$ is one edge, or a star with a centre.
2. *A star belongs to its centre.* For edges $`a, b`$ at $`i`$, the mixed difference of $`Y`$ is congruent to that of $`y_i`$ and has size at most $`2W \lt q/2`$. So it is the centred residue, a function of $`x_i`$ and of old and new outputs of $`i`$. Their distribution depends on $`x_i`$ alone, so each $`Y_U`$ with $`a, b \in U`$ is a function of the view of $`i`$. Let $`\eta_i`$ be the sum of these $`Y_U`$.
3. *The rest splits by edges.* $`Y - \eta_i`$ has no part on two edges at $`i`$, so $`g_i = y_i - \eta_i`$ has mixed differences congruent to zero over such pairs. The outputs of $`i`$ range over a product set that depends only on $`x_i`$, so $`g_i \equiv g_i^0(x_i) + \sum_j g_{ij}(x_i, r_{ij})`$. Summing, $`\bar Y + \sum_e Y_e \equiv \sum_i g_i^0 + \sum_e \Gamma_e`$ with $`\Gamma_e = g_{ij} + g_{ji}`$.
4. *An edge part reads its edge.* $`\bar Y + Y_e`$ is an average of $`Y`$, so a difference of $`Y_e`$ in $`\varrho_e`$ has size at most $`W`$ and is the centred residue of that of $`\Gamma_e`$. With its mean zero, $`Y_e`$ is a function of $`(x_i, x_j, \varrho_e)`$.
5. *The seed part has order 2.* Fix one value of each $`\varrho_e`$ as a function of its two seeds. Then $`\bar Y`$ has degree 2 in the seeds and width $`W`$, so order at most 2 by Lemma 2.
6. *Counting.* All terms are orthogonal. $`G_h`$ fixes the parts of $`\bar Y`$ that avoid $`h`$, the $`Y_e`$ with $`h \notin e`$, and the $`\eta_i`$ with $`i \ne h`$. So $`V_h`$ is at most the second moment of the rest, and over all $`h`$ each term is counted at most twice. ∎

For every $`T`$, the sum of all products of two fair signs, computed with as many OLEs as there are products, attains the constant. Two departures from the setting of Theorem 3 give rise to the model of the next section. One is a message that follows the correlations, as in Example C. The other is a chain in which each correlation takes the output of the previous one as input, so that $`T`$ signs are multiplied with no message.

## 6. The price in calls

Now calls are allowed at any point, with inputs that read the whole view. The receiver, who knows $`b`$ and $`\mathcal{F}(a,b)`$, is left with at most $`L_A`$ values of $`a`$, and $`b`$ has at most $`L_B`$ values. A random correlation is a call on inputs from the coins.

| $`\mathcal{F}`$ | bit OT | OT of $`l`$-bit strings | OLE over $`\mathbb{F}_q`$ | VOLE of length $`l`$ |
|-|-|-|-|-|
| $`L_A`$, $`L_B`$ | 2, 2 | $`2^l`$, 2 | $`q`$, $`q`$ | $`q^l`$, $`q`$ |

Let the nonce $`\mathbf{y}`$ have $`n`$ integer coordinates, each of degree 1 and width $`W`$. (In this file $`n`$ counts these coordinates, 1,280 for the standard's nonce, and $`H`$ is entropy. Letters such as $`\eta`$, $`\tau`$, $`\mu`$, $`C`$ and $`\theta`$ are local to the proof in which they stand.) Let $`H_h = H(\mathbf{y} \mid G_h)`$ in bits, and let $`\sigma^2`$ be the mean variance of the coordinates. Fix a set $`U`$ of $`m`$ parties, and *charge* each call inside $`U`$ to one of its two ends, by any rule that reads $`\kappa`$, the place of the call and its ends. A call costs its sender $`\log_2 L_A`$ bits or its receiver $`\log_2 L_B`$ bits. Let $`k_h`$ be the expected bits charged to $`h`$.

**Theorem 4.** If $`2W \lt q`$, then for every $`U`$ and every such rule

```math
\sum_{h \in U} 2^{(H_h - k_h)/n} \le W + m, \qquad \sum_{h \in U} \frac{2^{2(H_h - k_h)/n}}{2\pi e} \le \sigma^2 + \frac{m}{12}.
```

A uniform value on $`w`$ points has $`2^{H/n} = w`$, and a Gaussian of variance $`v`$ has $`2^{2H/n} = 2\pi ev`$. By these formulas, net of calls, the parties divide the width, and the variance, as they would with locally drawn pieces. For $`U`$ equal to the set of all parties, both bounds are attained with zero calls, the second up to the term $`m/12`$. Entropy beyond that is available only at a price in calls.

*Proof.* The coalition guesses the side of $`h`$ in the calls charged to it, and then predicts as in Theorem 1.

1. *Cells.* Fix $`\kappa`$, the coins outside $`U`$, and a transcript $`\tau`$. It lists each message; $`a`$ for a call charged to its sender; $`b`$ and $`\mathcal{F}(a,b)`$ for a call charged to its receiver; and the output of each call from $`U`$ to the outside. Each value restricts the coins of one party of $`U`$: $`a`$ binds the sender, $`b`$ binds the receiver, and once $`b`$ is fixed the output binds the sender. An output that is not listed follows from the receiver's coins, since the sender's input is fixed. So the coins of $`U`$ range over a product set, a *cell*, and each view is a function of that party's coins.
2. *Advice.* For $`h \in U`$, $`G_h`$ fixes each entry of $`\tau`$ but those of calls charged to $`h`$. If $`h`$ sends, the others know $`b`$ and the output, so $`a`$ has at most $`L_A`$ values. If $`h`$ receives, they know $`a`$, so the entry has at most $`L_B`$ values. Let $`M`$ be the product of these numbers under $`\kappa`$. At most $`M`$ cells fit $`G_h`$, and $`\mathbb{E}\log_2 M = k_h`$.
3. *Gibbs' inequality.* For any guess $`Q(\cdot \mid G)`$ of total mass at most 1, $`H(\mathbf{y} \mid G) \le \mathbb{E}[-\log_2 Q(\mathbf{y} \mid G)]`$, since $`\ln x \le x - 1`$. Let $`Q_\tau`$ be a guess that reads the cell and $`X_{-h}`$, and take $`Q = M^{-1}\sum_\tau Q_\tau`$ over the cells that fit. It is at least $`Q_\tau/M`$ at the true cell, so $`H_h - k_h \le \mathbb{E}[-\log_2 Q_\tau(\mathbf{y})]`$.
4. *The box guess.* On a cell all mixed differences of a coordinate $`y_l`$ over two parties vanish, so $`y_l`$ is a constant plus $`\sum_{i \in U}d_i(X_i)`$ over the integers. The cell is a product, so the ranges $`r_i = \max d_i - \min d_i`$ sum to at most $`W`$. Given $`X_{-h}`$, $`y_l`$ lies among $`r_h + 1`$ integers; guess uniformly. By Jensen's inequality $`(H_h - k_h)/n`$ is at most $`\log_2`$ of the mean of $`r_h + 1`$ over cells and coordinates. These means sum to at most $`W + m`$.
5. *The Gaussian guess.* Let $`\mu_{h,l} = E_hy_l`$ on the cell, and let $`\epsilon_h`$ be the mean over $`l`$ of $`\mathbb{E}(y_l - \mu_{h,l})^2`$. By Lemmas 1 and 2 at $`D = 1`$, averaged over cells, $`\sum_{h \in U}\epsilon_h \le \sigma^2`$. For $`v \gt 0`$ put $`\gamma_\mu(y) = (2\pi v)^{-1/2}\exp(-((y - \mu)^2 + 1/12)/2v)`$. The mean of $`(x - \mu)^2`$ over $`x \in [y - 1/2, y + 1/2]`$ is $`(y-\mu)^2 + 1/12`$, so by convexity $`\gamma_\mu(y)`$ is at most the Gaussian mass of that interval, and $`\sum_{y \in \mathbb{Z}}\gamma_\mu(y) \le 1`$. Take $`Q_\tau = \prod_l \gamma_{\mu_{h,l}}`$ with $`v = \epsilon_h + 1/12`$. Then $`\mathbb{E}[-\log_2 Q_\tau] = \frac n2\log_2 2\pi ev`$. ∎

The setting is one pair of parties and the standard's nonce, with $`n = 1{,}280`$ coordinates of 20 bits. Assume that at some moment before the commitment opens, the nonce has a deficit of at most $`\Lambda`$ of its 25,600 bits, both in the view of all parties but $`i`$ and in the view of all but $`j`$. Attribute every call between the two to $`j`$, at a total of $`k`$ bits. Under these assumptions, $`2^{-\Lambda/n} + 2^{-(\Lambda + k)/n} \le 1 + 2^{-20}`$. In words, if $`i`$ hides nearly the whole width, nearly all that $`j`$ hides must be bought with calls. Lean proves the inequality for bit OTs, and at $`\Lambda \le 10`$ one has $`k \ge 9{,}590`$ (`stockCalls`).

| Deficit $`\Lambda`$ in bits (computed) | 0 | 1 | 10 | 64 | 256 |
|-|-|-|-|-|-|
| bit OTs for a pair | 25,600 | 13,885 | 9,631 | 6,176 | 3,519 |
| for each coordinate | 20.0 | 10.8 | 7.5 | 4.8 | 2.7 |
| the same bits as OLEs over $`\mathbb{F}_q`$, rounded up to whole calls | 1,114 | 604 | 419 | 269 | 154 |

Since each pair bears this cost, each of 17 signers makes at least 154,096 bit OTs at $`\Lambda = 10`$. The count vanishes at a deficit of one bit in each coordinate, $`\Lambda = n`$. For $`Q`$ nonces that stay hidden together, the theorem applies to all $`Qn`$ of their coordinates. Making the strings long lowers the count, but only to a point. With each OT charged to its receiver, the inequality of means implies more than $`2559.99 - 2\Lambda`$ calls, independent of the length of the strings.

The bound is attained at one coordinate and $`\Lambda = 0`$. Here $`w = W + 1`$. Party $`i`$ draws $`a`$ below $`w`$ and a uniform $`r`$ modulo $`q`$, and offers the table $`x \mapsto [a + x \ge w] - r`$. Party $`j`$ draws $`c`$ below $`w`$ and obtains the entry $`u`$ at $`c`$ through one OT out of $`w`$. The sum of the shares $`a - wr`$ and $`c - wu`$ is $`(a + c) \bmod w`$, uniform from each side's view. With the call charged to the receiver, its cost is $`\log_2 w`$ bits, and the left side of the first inequality is $`w + 1 = W + 2`$. At $`w = 2`$, one bit of calls buys a bit that both parties hide in full.

The bound is achieved at full size too ([Lean](../../lean/LowerBounds/Joint/Witness/Stock.lean)). XOR sharing hides bits and makes no call. The call $`\mathcal{F}((r, x), c) = xc - r`$ modulo $`q`$, with $`L_A = L_B = 2`$, leaves the parties with additive shares of $`x \oplus c = x + c - 2xc`$. Used once on each bit, the call runs 25,600 times at $`\Lambda = 0`$. [Demmler, Schneider and Zohner, 2015](https://www.ndss-symposium.org/wp-content/uploads/2017/09/08_2_1.pdf) describe this conversion in section IV-E. The remaining parties join one by one. Once the first $`k`$ parties hold shares $`u_i`$ modulo $`q`$ of the XOR $`v`$ of their bits, party $`k + 1`$ calls each of them once on its bit $`c`$, each time under a new uniform $`r_i`$, and learns $`o_i = u_ic - r_i`$. The resulting shares $`u_i - 2r_i`$ and $`c - 2\sum_i o_i`$ sum to $`v + c - 2vc`$. Starting with the third party, $`u_i`$ is a residue, so $`L_A = q`$ and $`L_B = 2`$. Counted against its receiver, such a call comes to one bit. When the parties are passive, the bit of party $`h`$ stays uniform from the standpoint of all the others.<sup>proof; [checked](../../code/calc/bounds/joint.py) for three parties modulo 5</sup> We track the joint view of the others one step at a time. When $`h`$ is the receiver of a call, the sender gets nothing. When $`h`$ sends, the receiver gets $`o_h = u_hc - r_h`$ with $`r_h`$ drawn anew by $`h`$. That leaves $`o_h`$ uniform given the bit and earlier draws of $`h`$ and the view up to that point. Other values are all computed from the view and from new coins of the others. This makes the view independent of the bit of $`h`$ after each step. The upshot is that the count is the cost of additive shares. A nonce left in XOR shares until $`\mathbf{w}_1`$ opens is not of degree 1, so it lies outside the count.

There is a trade-off between calls and a loss of entropy ([Lean](../../lean/LowerBounds/Joint/Statement/MeanPair.lean)). Suppose each coalition faces the entropy of a Gaussian of variance $`\sigma^2/\rho`$, and write $`\nu`$ for the mean number of bit OTs per pair of the $`T`$ signers. The bound is proved in Lean for the case in which all parties sign, and a coordinator is accordingly merged with one signer. Put the signers in a random order and charge each call to whichever of its two ends comes later. On average the party at position $`h + 1`$ is then charged $`h\nu`$, and convexity gives $`1 + x + \dots + x^{T-1} \le \rho(1 + T/12\sigma^2)`$ with $`x = 2^{-2\nu/n}`$. When $`T`$ is large this yields $`\nu \ge \frac n2\log_2\frac{\rho}{\rho - 1}`$, roughly $`0.72n/\rho`$ when $`\rho`$ is large.

| $`\nu`$ at $`n = 1{,}280`$ (computed, rounded to nearest), $`\rho =`$ | 1.01 | 1.1 | 2 | 4 | 8 | 16 |
|-|-|-|-|-|-|-|
| $`T = 2`$, and each single pair | 4,252 | 2,126 | 0 | 0 | 0 | 0 |
| $`T = 17`$ | 4,261 | 2,214 | 640 | 263 | 104 | 7 |
| large $`T`$ | 4,261 | 2,214 | 640 | 266 | 123 | 60 |

At $`\sigma = 24{,}500`$, the [reference width](leak.md) of the second block, and with no loss, a pair needs more than 15.8 bits per coordinate. For $`\rho = 2`$ and above, the single-pair bound is vacuous, and only the bound on the mean is left. A premise limited to $`V_h`$ gives no count of this kind. For a public vector $`\mathbf{a}`$ with the distribution of $`1 - \mathbf{a}`$ and one bit $`v`$ shared by the calls above, $`\mathbf{a} + v(1 - 2\mathbf{a})`$ has the distribution of $`\mathbf{a}`$ and $`V_h = \mathrm{Var}`$ in each coordinate, at one call per pair.<sup>proof; [checked](../../code/calc/bounds/joint.py) for three parties modulo 7</sup> For any fixed loss, the number of calls a signer makes scales proportionally with $`T`$. According to [Harnik, Ishai and Kushilevitz, 2007](https://www.iacr.org/archive/crypto2007/46220279/46220279.pdf), when all parties but one are corrupt, a complete function requires a call per pair (Theorem 4), while a single OT of very long strings per input bit is enough (Theorem 6 and the remark following it). This is consistent with Theorem 4 above, which still counts choice bits when the strings are long.

**Corollary** (means). By the inequality of means, the mean over $`U`$ of $`H_h - k_h`$ is at most $`n\log_2(1 + W/m)`$ and at most $`\frac n2\log_2 2\pi e(\sigma^2/m + 1/12)`$, with each call counted once.

**Corollary** (dealt nonces; [Lean](../../lean/LowerBounds/Joint/Statement/Dealt.lean), in the form of sums). Let $`G_h'`$ be what all but $`h`$ see without the honest part of the key. In a plain protocol that yields $`Q`$ nonces, the mean over $`h`$ of $`H(\mathbf{y}_1, \dots, \mathbf{y}_Q \mid G_h') - H(\kappa \mid G_h')`$ is at most $`Q`$ times these bounds at $`m = T`$.

*Proof.* $`H(\cdot \mid G_h') \le H(\kappa \mid G_h') + H(\cdot \mid G_h)`$. Apply the corollary on means to the $`nQ`$ coordinates. ∎

It follows that each nonce dealt in advance with statistical hiding requires at least roughly $`\frac n2\log_2 T`$ bits of stored entropy when Gaussian and $`n\log_2 T`$ when uniform, that is, 2,616 and 5,232 respectively for $`T = 17`$. The only way for a generator to escape this overhead is to hide computationally.

Theorem 4 bounds ideal calls against an unbounded coalition. It says nothing about bytes. OT extension ([Ishai et al., 2003](https://www.iacr.org/archive/crypto2003/27290145/27290145.pdf)) produces the calls from a few base transfers plus a hash, silent OT eliminates the communication, and encryption-based engines need no calls at all. Counting single-bit OTs, [a binary carry](joint-seeds.md#4-remarks-on-theorem-4) needs about five times the bound at $`T = 2`$.<sup>[computed](../../code/calc/bounds/joint-seeds-spent.py)</sup> The theorem requires the width to hold in every run. If the nonce has tails, applying Theorem 2 in step 5 shows that the second inequality holds for the clipped nonce once $`4T\varepsilon W^2`$ is added to $`\sigma^2`$ (Lean `callsClipped`).

Quantifying how many OTs a correlation requires is the idea behind two earlier lines of work. One is the monotones of Wolf and Wullschleger (CRYPTO 2005), whose one-sided variant matches charging one side. The other is the region of tension of [Prabhakaran and Prabhakaran, 2014](https://arxiv.org/abs/1206.1282) (Theorem 5.4, Corollary 5.5, section V-E). A statistical version is due to Winkler and Wullschleger (CRYPTO 2010, Theorems 1 and 3). Theorem 4 brings the idea to bear on a short sum, with any number of parties and exact constants. The relations among these and nearby results are set out in [the companion file](joint-seeds.md).

### What can make the calls

Theorem 4 admits a converse for uniform nonces, in that the nonce itself provides oblivious transfers.

**Theorem 5** (Lean `nonceGivesOT`). Let two sides hold $`y_1 + y_2 \equiv Y \pmod q`$, where $`Y`$ is uniform on $`\lbrace 0, \dots, 2\delta - 1\rbrace`$ given the view of either side, and $`3\delta \le q`$. Then one message gives Rabin's OT of a bit, with erasure chance 1/2, against passive parties.

*Proof.* The first side sends $`y_1 + x\delta`$ for its bit $`x`$, so the second sees $`Y + x\delta \lt 3\delta`$, which does not wrap. A value below $`\delta`$ shows $`x = 0`$, and a value from $`2\delta`$ on shows $`x = 1`$. A value $`o`$ in the middle third comes from $`Y = o`$ or $`Y = o - \delta`$, which are equally likely given the receiver's view. For either $`x`$, exactly $`\delta`$ of the $`2\delta`$ values of $`Y`$ lead there, so in the sender's view an erasure has chance 1/2, whatever it holds. ∎

The standard's nonce has $`\delta = 2^{19}`$. If the whole vector is uniform to both sides, each coordinate gives one transfer, and Rabin's OT gives 1-out-of-2 OT ([Crépeau, 1987](https://doi.org/10.1007/3-540-48184-2_30)). The two sides can be two groups of signers, so this applies to any protocol among at most $`2T-2`$ parties that hides such a nonce from any $`T-1`$.

Theorem 5 assumes exact hiding, which Theorem 1 rules out for any plain protocol, so an actual engine relies on the version for efficient parties (Lean `nonceGivesOTTests`). A receiver's test for an erased bit is a test on its view together with $`Y`$, evaluated once at $`Y`$ and once at $`Y + \delta`$. Replacing $`Y`$ by a fresh uniform value makes the two means equal. This bounds the receiver's advantage by the sum of two advantages at telling $`Y`$ apart from a fresh value. The sender's test on the erasure is a single test of this kind.

With 20 uniform bits, a box nonce is exact. Gyre's nonce, derived from a value modulo $`q`$, is flat at 0.4994 in the sense of [section 3 of the file on transfers from engines](engine-transfer.md#3-terms), and independent runs of it give OT without amplification (Theorem 2 and Table 1). Asymptotically and at a fixed oracle, a published amplification gives OT from a value under two conditions ([Theorem 4](engine-transfer.md#3-terms)): except with negligible probability it stays among an even number of neighbours, at most $`2q/3`$ of them, and no efficient test of either side tells it from a value uniform on them with an advantage above a constant less than 1/6. A coordinate of the standard's nonce that a public coin names afterwards meets both at a deficit of up to 102 bits, if the protocol realises, up to a negligible error, a box that never misses. [A further theorem](joint-engines.md#6-a-hidden-term-gives-oblivious-transfer) obtains passively secure OT from independent runs on any value modulo a prime whose distribution in either side's view is a single known one up to a public shift, excluding a point mass and the uniform distribution on all residues. The version for efficient parties appears as Theorem 3 of [the file on transfers from engines](engine-transfer.md#3-terms) (proof). Unaided Moulin's engine produces products, and those yield OT directly.

**Proposition 6** (Lean `productGivesOT`, for two sides with ideal shares; for efficient parties and any finite commutative ring, Theorem 1 of [the file on transfers from engines](engine-transfer.md#2-products), proof). A protocol among at most $`2T - 2`$ parties that gives shares of a random product over a field, secure against any $`T - 1`$ passive parties, gives oblivious transfer.

*Proof.* Join the parties into two groups of at most $`T-1`$. They hold $`(a_1, b_1, c_1)`$ and $`(a_2, b_2, c_2)`$ with $`(a_1 + a_2)(b_1 + b_2) = c_1 + c_2`$, and the two factors are uniform in the view of either group. The second sends $`a_2`$. Then $`u_1 = c_1 - a_1b_1 - a_2b_1`$ and $`u_2 = c_2 - a_2b_2`$ satisfy $`u_2 = a_1b_2 - u_1`$. The first group now knows one factor, and $`b_2`$ is still uniform in its view. In the view of the second, $`a_1`$ is uniform. This is a random OLE: a sender with $`(a, b)`$ and a receiver with $`(x, y = ax + b)`$. For an OT of $`(m_0, m_1)`$ with choice $`\chi`$, the receiver sends $`x' = \chi - x`$, the sender sends $`u = m_1 - m_0 - a`$ and $`v = m_0 + ax' - b`$, and the receiver outputs $`y + v + u\chi = m_\chi`$. Here $`x'`$ and $`u`$ are uniform, and $`v`$ follows from the output. In odd characteristic, shares of an unopened square serve too, since $`a^2 = a_1^2 + 2a_1a_2 + a_2^2`$. ∎

At $`2T - 1`$ parties the split into two groups no longer works, and [helpers](../../ideas/test-hidden/moulin-helped.md) multiply without any such assumption. Outside that case, the known OT separations hold for any dealer-free engine whose nonce is exactly uniform or which produces products. [One separation](engine-black-box.md#2-the-theorem) handles a KEM, encryption, signatures and hashes simultaneously, for classical proofs that invoke them [as boxes](engine-black-box.md#1-the-model) at the security parameter of the protocol and incur one polynomial loss (proof, on Theorem 1 of [Mahmoody, Maji and Prabhakaran, 2013](https://eccc.weizmann.ac.il/report/2013/137/)). Below are the published separations for individual primitives, together with the known ways to bypass them.

- Key agreement follows from OT (Gertner et al., below, Theorem 5). By [Impagliazzo and Rudich, 1988](https://doi.org/10.1007/0-387-34799-2_2), if P = NP then no key agreement that uses a random permutation as a black box is secure. No relativizing proof can therefore construct key agreement from one-way permutations. Section 1 of their paper extends the result to collision-free functions and signatures, because these exist relative to such an oracle.
- [Gertner, Kannan, Malkin, Reingold and Viswanathan, 2000](https://doi.org/10.1109/SFCS.2000.892121) construct an oracle under which public-key encryption exists but OT does not, even for honest parties (Theorem 4, numbered as in the authors' preliminary full version). They consider semantic security, and Lemma 3 of [the file on black-box separations](engine-black-box.md#a-kem) obtains an IND-CCA KEM relative to such an oracle. If the keys or ciphertexts of the encryption can be sampled obliviously, OT does follow (Theorem 3).
- One route around the separations uses structure. [Masny and Rindal, 2019](https://eprint.iacr.org/2019/706) (Definition 2.3, Theorem 4.1) construct OT in the programmable random oracle model from a key agreement whose first message is pseudorandom in a group, and they instantiate this with Kyber. This lets an engine base its security on the MLWE instances underlying the keys and ciphertexts of ML-KEM, losing $`Q_h^2`$ against a corrupt receiver (Corollary D.7, for first-round Kyber). It does not, however, rest on ML-KEM's security as a box. For passive security, Theorem 3 of Gertner et al. is enough, as a uniform vector can be used as a key.
- A second approach has a dealer distribute base OTs once, after which hashing extends them ([Ishai et al., 2003](https://www.iacr.org/archive/crypto2003/27290145/27290145.pdf), section 3). With active cheaters, a check whose verdict involves the base choices forces the parties to keep state. A cheater can guess a bit of its partner's choices and tell from the verdict whether the guess was right ([Proposition 6 on coin stores](coin-stores.md#4-checks-on-punctured-seeds-need-a-mark)). Base OTs reused across many runs under such a check need a persistent record of failed checks, similar to [Glaze's failure records](../../ideas/test-hidden/glaze-lasting-pool.md#failure-records) (sketch).
- Everything above is about classical protocols. Once messages may be quantum, OT follows from quantum-secure one-way functions ([Grilo et al., 2020](https://eprint.iacr.org/2020/1500); [Bartusek et al., 2020](https://eprint.iacr.org/2020/1487)).

## 7. Helpers, and accepted responses

Nothing probabilistic entered step 4 of the proof of Theorem 4. It used only the fact that, on a cell, every share of one side occurs together with every share of the other. Consequently the argument holds whenever two views $`G_1, G_2`$ yield shares $`\mathbf{y} \equiv \mathbf{y}_1 + \mathbf{y}_2`$ and some function of the run, a *tag*, partitions the runs into such cells, as the transcript did in step 1. Let $`G_2`$ fix the tag, and let $`G_1`$ leave at most $`M`$ values of it. Within a cell, every coordinate lies among $`r_1 + 1`$ integers given $`\mathbf{y}_1`$ and among $`r_2 + 1`$ given $`\mathbf{y}_2`$, where $`r_1 + r_2 \le W`$. One example is a pair of signers whose calls are all charged to one end, and helpers provide a second.

**Theorem 7** (helpers). In a plain protocol over an alphabet of $`\sigma_M`$ letters, let coalitions $`S_1, S_2`$ share a nonce of width $`W`$, $`2W \lt q`$. They may overlap, as in a corrupt coordinator. Call the other parties helpers, and let $`u`$ be the expected number of messages between the helpers and $`S_2 \setminus S_1`$, both ways. Then $`2^{H_2/n} + 2^{(H_1 - u\log_2\sigma_M)/n} \le W + 2`$ and $`2^{2H_2/n} + 2^{2(H_1 - u\log_2\sigma_M)/n} \le 2\pi e(\sigma^2 + 1/6)`$ for the entropies $`H_1, H_2`$ of the nonce in the eyes of $`S_1, S_2`$.

*Proof.* The tag is $`\kappa`$, the views of $`S_1 \cap S_2`$ and all messages between $`B = S_2 \setminus S_1`$ and the rest. Take two runs with one tag, and give $`B`$ its coins from the second and all others theirs from the first. By induction each message is as before, so $`B`$ sees the second run and the others see the first. $`S_2`$ sent or received each message of the tag, and $`S_1`$ misses only those between $`B`$ and the helpers. Steps 3 and 4 give the first bound. On a cell the coins of $`B`$ and of the rest are independent, so step 5 gives the second. ∎

For a Gaussian nonce the first inequality is empty; it is the second that is needed. As in section 6, a nonce with tails is clipped to an interval $`I`$ whose ends are integers, and $`\sigma^2`$ grows by at most $`4\varepsilon W^2`$ (proof). Within a cell, $`S_1`$'s view and $`B`$'s coins are independent and fix $`y_1`$ and $`y_2`$, whereas $`Y`$ may read the helpers' coins as well. Form two views of $`S_1`$ and two draws of $`B`$'s coins, all independent, and for each of the four pairs redraw the helpers' coins conditioned on that pair's view. If all four values of $`Y`$ fall in $`I`$, the alternating sum $`\Delta`$ of the four clipped values vanishes, so $`\mathbb{E}\Delta^2 \le 16\varepsilon W^2`$ by the argument used for Theorem 2. Two runs with a view, or a draw, in common are independent conditional on it, and other pairs of runs are independent. These facts make $`\mathbb{E}\Delta^2/4`$ equal to the sum of the mean squared errors of two conditional means of the clipped value, one given $`S_1`$'s view and one given $`B`$'s coins, minus the variance. Each side computes its mean from its view together with the tag, and step 5 works with these means. In the three-party case, the links through the third party carry the residual information of the other two; this is shown in [Data, Prabhakaran and Prabhakaran, 2014](https://arxiv.org/abs/1311.7584) (Theorems 1 and 9).

Under an honest majority, then, no OT is needed, but the same bits have to pass through parties belonging to neither coalition. Among $`2T - 1`$ parties, any one of them can be left as the only helper. If the others hold additive shares, then at $`\Lambda = 10`$ the helper exchanges 9,631 bits with each side, for 2.4 kB. The theorem is stated for fresh, independent coins, so it does not reach shared seeds expanded at no cost; those are dealt with in [the companion file](joint-seeds.md).

A reduction to the stock signer is about accepted responses, not about nonces. A response $`\mathbf{z}`$ is *dominated* for a view when, for any set $`E`$ chosen from the view, the chance of a pass with $`\mathbf{z} \in E`$ is at most $`C \cdot \mathbb{E}\lvert E\rvert/V`$, with $`V`$ the number of points in the verifier's box.

**Theorem 8.** Let a pass show $`\mathbf{z}`$ within $`\beta`$ of the nonce in each coordinate, dominated for both views, and put $`s = W + 2 + 4\beta`$. In both cases above, for each $`a \in [0, s]`$, the pass chance is $`p \le C(a^n + M(s - a)^n)/V`$, where $`M`$ bounds the values of the calls or of the messages between the helpers and $`S_2 \setminus S_1`$, both ways.

*Proof.* On a cell each view names a box that holds $`\mathbf{z}`$, of sides $`r + 1 + 2\beta`$, and the sides of the two boxes add up to at most $`s`$. Call the cell wide if the box of $`G_2`$ has more than $`a^n`$ points. Runs in other cells pass with chance at most $`Ca^n/V`$. In a wide cell the sides for $`G_2`$ have mean above $`a`$, by the inequality of means, so those for $`G_1`$ have mean below $`s - a`$ and product at most $`(s-a)^n`$. $`G_1`$ names the union of at most $`M`$ such boxes. ∎

Set $`a^n = pV/2C`$. With $`p = 0.19`$ and the sizes fixed by the standard, $`\log_2 M`$ is at least 7.8 bits per coordinate at $`C = 5`$, and 4.7 even at $`C = 2^{64}`$ (computed). The hash and the key are part of the view, so the view can isolate the few responses that many challenges explain. If a run counts as a failure whenever more than eight challenges explain its response, $`p`$ goes down by $`2^{-31}`$, and the premise then holds for an ideal stock signer with $`C = 5`$ (estimated, modelling the hash as a random function). Again, views are taken before the commitment opens. Whether a particular reduction supplies the premise has to be answered for that reduction, and Theorem 8 does not answer it.

After $`\mathbf{w}_1`$ becomes public, the low part $`\mathbf{A}\mathbf{y} - 2\gamma_2\mathbf{w}_1`$ is short, and it too is a sum of pieces. The nonce is then taken to be all $`n = 2{,}816`$ coordinates, each carrying its width $`W_l`$, with $`s_l = W_l + 2 + 4\beta_l`$. As the pair now lies on a lattice, a premise on all sets fails, and the proof needs one on boxes instead.

**Theorem 9** (Lean `caught`). Let $`2W_l \lt q`$ for each $`l`$, and let a pass show $`\mathbf{z}`$ within $`\beta_l`$ of the nonce in coordinate $`l`$. Charge all calls between $`i`$ and $`j`$ to $`j`$, with at most $`M`$ values. For each $`\theta \in [0,1]`$, every pass lies in one box of at most $`\theta^n\prod s_l`$ points that all but $`i`$ name, or in one of $`M`$ boxes of at most $`(1-\theta)^n\prod s_l`$ points that all but $`j`$ name.

This bounds the chance of a pass by the best catch of one large box plus the best catch of $`M`$ small ones, and it is in this form that the result appears in Lean.

*Proof.* As for Theorem 8, with each side divided by $`s_l`$. ∎

For an estimate, let the nonce appear uniform, to within a factor $`C = 2^{10}`$, on the values compatible with $`\mathbf{w}_1`$, and let large boxes hold their fair share of lattice points. If $`\theta`$ is chosen so that the first box catches half the runs, $`1 - \theta = 0.0027`$. A small box is then a $`2^{-24{,}020}`$ fraction of the whole, whereas $`\mathbf{w}_1`$ leaves $`2^{19{,}456}`$ points, so on average such a box holds $`2^{-4{,}560}`$ of them (computed). If every such box holds at most a few points, $`j`$'s piece hides next to nothing, and nearly all of the 19,456 bits pass through the calls (estimated, under the heuristic that no small box holds far more points than this average).

## 8. Where the designs leave the model

For each design, the table gives its position with respect to the model: which condition, if any, it breaks, and how. That this list of ways out is complete has not been shown.

| Design | What it breaks | How |
|-|-|-|
| Rime, Glaze, Nilas | nothing | Their nonces are local pieces. They pay $`1/T`$, in attempts or in the life of the key. |
| [Gyre](../../ideas/test-opened/wrapped-response.md), Nunatak | H4 for the response, H1 for the commitment | The response rides on $`\xi`$, uniform modulo $`q`$ (Example A). The factor 8 is $`q/W`$, about the ratio at which degree 3 leaves Theorem 1. The commitment still needs shares of the short $`\lfloor\xi/8\rfloor`$, which come from products under an honest majority. With fresh coins and ideal channels it would pay Theorem 7. |
| Majority Moulin, [helped Moulin](../../ideas/test-hidden/moulin-helped.md) | H1 | Fewer than half of the parties that make the nonce are corrupt. With fresh coins and ideal channels they would pay Theorem 7, in its variance form. The real engine expands pairwise keys by a PRF, so the predictor would have to break it. |
| [Unaided Moulin](../../ideas/test-hidden/moulin-unaided.md) | H2, over ideal products | Signs come from opened squares (Example C), a message after the correlations. From OT or OLE calls they would pay Theorem 4. The real engine encrypts under ring-LWE, so it is plain, Theorem 1 holds modulo $`P`$, and the predictor would have to decrypt. |
| [Graupel](../../ideas/test-hidden/graupel-seed.md) | no condition | The encrypted seed and a public coin fix the nonce up to each party's small fresh noise, so $`V_h`$ is only the variance of that noise. The step from bound to attack fails, since the predictor needs the decryption key. |
| dealt nonces | no condition | As for Graupel, with stored bits in place of a generator (section 6). |

## 9. Open

- Degree 3: whether a smooth nonce of degree 3 can hide a constant share of its variance, up to the 9.4% left by Theorem 2b.
- Degree 4 and higher: for $`j \le D`$, parities of amplitude $`q/2^j`$ put a jointly secret point on a grid with step $`q/2^D`$. One honest piece must fill a step, and $`T`$ pieces must fit inside the width, which suggests $`2^D \gtrsim q\sqrt{T}/W`$, and so $`D \gtrsim 3 + \frac12\log_2 T`$ (estimated, on the heuristic, for which we have no proof, that degree $`D`$ gives no finer grid).
- Correlations that reveal part of a seed: Theorem 3 is stated only for outputs that each hide the partner's seed, and without this condition we do not know the constant.
- The gap in the count of calls for single-bit OTs, for strings sent in both directions (2 to 20 per coordinate at deficit 0, and [between 2 and 4.65](../../code/calc/bounds/joint-seeds-strings.py) at a deficit of 0.1), and at a deficit.
- After the opening: a proof of the two premises on lattice points on which the estimate after Theorem 9 rests.
- Messages alongside free correlations: [a further file](joint-engines.md#4-messages-when-correlations-are-free) bounds them when correlations are fresh for each pair, and for seeds common to all pairs its bound is near zero.

## 10. What Lean covers

The following are stated for finite spaces with arbitrary weights and an arbitrary modulus (integer values and pieces from Theorem 2 on, but real ones in Theorem 2b), in the model of section 2: Lemmas 1 and 2, the corollary on rounding, Theorems 1 to 5 with 2b, the bound for the mean pair, the corollary on dealt nonces, Proposition 6 for ideal shares, [Theorems 7 to 9](../../lean/LowerBounds/Joint/Statement/Sides.lean), the figures 1,047,552 and 9,590, and Examples A to C. The [witnesses](../../lean/LowerBounds/Joint/Witness/Nonce.lean) are the sum of signs, the OLE on two signs, parity at $`2^DW = q`$, a bit that one call hides in full, dealt shares of a uniform value, and [the conversion that meets Theorem 4 at full size](../../lean/LowerBounds/Joint/Witness/Stock.lean). The same conversion also [meets the premises](../../lean/LowerBounds/Joint/Witness/Sides.lean) of Theorems 8 and 9 with $`C = 1`$ and $`\beta = 0`$, while Theorem 7's are met by a helper that deals a bit. For the stock signer, no witness meets them. [Cases just outside](../../lean/LowerBounds/Joint/Witness/Limits.lean) the claims are proved as well. Theorem 5 has a proof [for one coordinate](../../lean/LowerBounds/Joint/Statement/Transfer.lean), for perfect hiding and test by test. Lean has nothing on the tables, the OT out of $`w`$, the fold of more parties, the corollary on means, the clipped form of Theorem 7, the cited separations, or section 8, which compares the designs with the model. It is also silent on a schedule that depends on coins and on calls that give output to both sides on chosen inputs.

## Credit

The decomposition in section 3 is the Hoeffding decomposition, and the inequality opposite to Lemma 1 is the Efron–Stein inequality. Demmler, Schneider and Zohner (2015) gave the conversion that attains Theorem 4 at full size. Measuring a correlation in oblivious transfers originates with Wolf and Wullschleger's monotones and Prabhakaran and Prabhakaran's region of tension, plus the statistical form of Winkler and Wullschleger, all cited in section 6; Theorem 4 brings that idea to bear on a short sum. Harnik, Ishai and Kushilevitz (2007) obtain the matching count of calls for complete functions, and Data, Prabhakaran and Prabhakaran (2014) a related three-party result, which section 7 takes up together with Theorem 7. Section 6's separations come from Impagliazzo and Rudich, from Gertner, Kannan, Malkin, Reingold and Viswanathan, and, for several primitives together, from Mahmoody, Maji and Prabhakaran (2013). Masny and Rindal found the structured way around them, and Crépeau constructed 1-out-of-2 OT from Rabin's OT.
