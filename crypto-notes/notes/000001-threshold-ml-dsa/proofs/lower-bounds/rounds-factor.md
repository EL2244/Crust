# What a hashed binding factor must carry

This file uses the cost of two forgers to prove how many bits a hashed binding factor must carry in one round. The first forger works for a request whose free field may have any size, and hashes a single list at one commitment (section 1). The second fixes a class and works when depth or memory is limited (section 2). In addition, the file proves a sufficient count of bits in a generic model.

When, at ML-DSA-65, a session lands at the commitment that the forger targets, one round with a hashed binding factor of at most 157.3 bits admits a forgery with fewer calls than key search at level 192 costs. Each bit of free field chosen by the coalition in a request adds one bit to this requirement, until the requirement is close to the level itself.

These results are attacks. They give upper bounds on a forger's cost and do not show that a factor with more bits is safe. Proposition 29 is the one bound that goes the opposite way, and it gives a count of bits that is enough in a generic model.

The file follows on from [the bound on rounds](rounds.md) and [its quantum form](rounds-quantum.md). It works in their models and its numbering continues theirs, and any letter introduced here is local to this file. Numerical values are obtained with [rounds-factor.py](../../code/calc/bounds/rounds-factor.py).

| Setting, at ML-DSA-65 and $`p = 1`$ | Bits that $`G`$ must exceed | Result |
|-|-|-|
| classical, a free field of $`F = 1`$, $`2^{20}`$, $`2^{35}`$, $`2^{37}`$, $`2^{45}`$ values | 157.3, 177.3, 190.3, 191.0, 191.8 | Corollary 28 (a) |
| classical, no free field, and a hashed shift or a table of $`2^{35.5}`$ cells | 155.3 | Corollary 32 (a) |
| quantum, depth $`6000Q \le \mathcal{D} \le 2^{76.6}`$, against $`2^{192}/\mathcal{D}`$ | 153.2 | Corollary 32 (b) |

Proposition 29 shows that in a generic model $`158.7 + \log_2 F`$ bits are sufficient at ML-DSA-65 against classical calls, and the paragraph after it that 194.5 bits are sufficient for any $`F`$.

## 1. A free field

**The model.** A request is a pair $`(\mu, s)`$ of a fresh message and one of $`F`$ values of a field that the coalition forms with no call. Its *factor* $`\rho(\mu, s) \in \mathbb{Z}_G`$ is a hash value and costs one call. The factors of all requests are uniform and independent of each other, of $`\mathsf{st}`$ and of the values at points. A session on $`(\mu, s)`$ reads $`\mathsf{st}`$, the row of $`\mu`$ and its own factor, and no other factor. The view $`V`$ fixes a value $`\pi_0`$ and a commitment $`\bar{\mathbf{w}}_1`$. For each $`s`$, a session on $`(\mu, s)`$ with a fresh $`\mu`$, fed $`\pi_0`$ as its factor, lands at $`(\mu, \bar{\mathbf{w}}_1)`$ with chance at least $`p`$. This extends the model of [the Lean statement](../../lean/LowerBounds/Rounds/Statement/Salt.lean), where $`\pi_0`$ is a constant and the chance $`p`$ holds for each message. The forger there tests one match and so needs $`F`$ near $`G`$.

The case $`F = 1`$ is a hashed factor with no free field, and $`G = 1`$ is one commitment that is known ahead. Let the view fix $`K`$ commitments for each value of the factor, and let a session land at one of those of its own factor with chance $`p`$. Then the coalition draws $`\pi_0`$ and one of its commitments, and the model holds with $`p/K`$. If the request also fixes a public shift of the commitment by a hash, one of $`G_s`$, read the pair as the factor, with $`GG_s`$ values.

**The forger** uses that requests and targets are hashed at one commitment, so that one list serves as both. Fix $`m`$, a number $`r \le F`$ of values and a number $`n`$ of tests.

1. Draw fresh messages $`\mu_1, \dots, \mu_m`$ and hash each with $`\bar{\mathbf{w}}_1`$, for a challenge $`c_i`$. A *partner* of $`i`$ is a $`u \ne i`$ with $`c_u = c_i`$.
2. *Test* the $`i`$ that have a partner, in order: hash the factors of $`(\mu_i, 1), \dots, (\mu_i, r)`$. Go to step 3 at the first $`s`$ with $`\rho(\mu_i, s) = \pi_0`$, and give up after $`n`$ failed tests.
3. Request a signature on $`(\mu_i, s)`$, follow the scheme, and move the output to $`\mu_u`$ for a partner $`u`$ by Lemma 1.

**Theorem 27 (one list).** Let $`mp_{\max} \lt 1`$, and put $`a = 1 - (1 - 1/G)^r`$, $`p^\ast = p_{\max}/(1 - mp_{\max})`$ and $`x_0 = a(1 - a/2)(m-1)^2p^\ast`$. Let $`\delta`$ be the smaller of $`(1 - a)^{n-1}`$ and the chance of $`(n-1)/2`$ or more successes in $`m`$ independent trials, where trial $`j`$ has the chance $`(j-1)p_{\max}`$. The forger makes at most $`m + nr`$ calls before the session and none after it. It wins with chance at least

```math
p\,\frac{p_{\min}}{p^\ast}\,\Bigl(1 - e^{-x_0} - \tfrac32mp^\ast - am^2p^\ast\delta\Bigr).
```

<sup>proof</sup>

*Proof.* The table $`\rho - \pi_0`$ is uniform and independent of $`\mathsf{st}`$, the messages and the points. Call $`i`$ *usable* if it has a zero among its first $`r`$ entries, and let $`s_i`$ be the first. These events are independent of each other and of all challenges, each of chance $`a`$. Call $`i`$ *good* if it is usable and the session on $`(\mu_i, s_i)`$ lands at $`(\mu_i, \bar{\mathbf{w}}_1)`$. Given the table, this session is fed $`\pi_0`$ and reads nothing else of the table, so $`i`$ is good with chance at least $`ap`$.

For $`u \ne i`$, call the $`m - 2`$ further indices *others*, and call one *paired* if it has a partner among them. Let $`\mathsf{Win}_{iu}`$ say that $`i`$ is good, $`c_u = c_i`$, $`u`$ is not usable if $`u \lt i`$, no other has $`c_i`$, and the paired others below $`i`$ are not usable and number under $`n - 1`$. Then at most $`n - 1`$ tests come before that of $`i`$ and all fail, $`u`$ is the one partner of $`i`$, and $`\mu_u`$ gets no session. So the forger wins, and these events are disjoint.

Fix $`\mathsf{st}`$, the message $`\mu_i`$ and its row, with $`i`$ good. The conditions on $`u`$ hold with chance at least $`p_{\min}`$ for $`u \gt i`$ and $`(1 - a)p_{\min}`$ for $`u \lt i`$, independently of the others. Let $`k`$ others below $`i`$ be usable, and take them first. The $`j`$-th avoids $`c_i`$ and the earlier ones with chance at least $`1 - jp_{\max}`$, and each of the rest avoids these $`k + 1`$ values with chance at least $`1 - (k+1)p_{\max}`$. Since $`\ln(1 - z) \ge -z/(1 - z)`$, the product is at least $`e^{-p^\ast\psi(k)}`$ for $`\psi(k) = (k+1)(m - k/2)`$. This $`\psi`$ is concave and rises on $`[0, m - 1/2]`$, and $`k`$ has a mean of at most $`y_i = (i-1)a`$. By Jensen's inequality, used twice, the mean of the product is at least $`e^{-p^\ast\psi(y_i)}`$. The limit on tests takes off at most $`\delta`$. For if $`n - 1`$ others below $`i`$ are paired, none of them may be usable, and at least $`(n-1)/2`$ others repeat an earlier challenge, which the $`j`$-th does with chance at most $`(j-1)p_{\max}`$ given the earlier ones.

The factors of $`p_{\min}`$ add up over $`u`$ to $`m - 1 - y_i`$. The function $`(m - 1 - y)e^{-p^\ast\psi(y)}`$ decreases on $`[0, m - 1]`$, and $`\psi'(y) = m - 1/2 - y`$. So

```math
\sum_i a(m - 1 - y_i)e^{-p^\ast\psi(y_i)} \ge \int_0^{y_m}\bigl(\psi'(y) - \tfrac12\bigr)e^{-p^\ast\psi(y)}\,dy \ge \frac{1 - mp^\ast - e^{-x_0}}{p^\ast} - \frac{m}{2},
```

since $`\psi(0) = m`$ and $`p^\ast\psi(y_m) \ge x_0`$. The terms in $`\delta`$ add up to at most $`am^2\delta`$. Multiply by $`p\,p_{\min}`$. $`\square`$

**Corollary 28 (cost).**

- (a) Let $`G \ge 2^{41}`$, put $`r = \min(F, \lfloor 2^{-40}G \rfloor)`$, and let $`G/r \le 2^{-41}B`$. For each $`x`$ from $`2^{-10}`$ to 2 a forger costs at most $`\bigl(Q + 1.001\sqrt{xBG/r} + 1.011\,xG\bigr)/\bigl(0.996(1 - e^{-x})p\bigr)`$. At $`x = 1.256`$ this is under $`(1.58\sqrt{BG/r} + 1.79\,G + 1.41\,Q)/p`$.
- (b) Let $`G \le 2^{41}`$ and $`1000(Q + 1) \le \sqrt{B}`$. For any $`F`$ a forger costs at most $`1.575\sqrt{BG/(1 - 1/2G)}/p`$, which is under $`2.23\sqrt{B}/p`$ at $`G = 1`$.

Wherever a bound lies under $`2^{192}`$, it holds on one oracle too.<sup>proof</sup>

*Proof.* Read $`p_{\min} = 0.999/B`$ and $`p_{\max} = 1.001/B`$. Take $`m = \lceil\sqrt{xB/(a - a^2/2)}\rceil + 1`$, so that $`x_0 \ge x`$. (a) We have $`2^{-40} \ge r/G \ge a \ge (1 - 2^{-41})r/G`$, so $`aB \ge 2^{40}`$ and $`x/a \ge 2^{30}`$. Take $`n = \lceil 1.01x/a \rceil + 1`$. Then $`mp^\ast \le 1.002\sqrt{x}\,2^{-20} \lt 2^{-14}(1 - e^{-x})`$ and $`m^2p^\ast \le 1.0011x/a`$. The trials in $`\delta`$ have a mean of at most $`1.0011x/2a`$ successes, so Chernoff's bound gives $`\delta \lt e^{-14{,}000}`$. The chance to win is over $`0.9979(1 - e^{-x})p`$. The calls number at most $`Q + m + nr`$, and $`nr \le 1.01xr/a + 2r \le 1.011xG`$. (b) Take $`r = 1`$, $`x = 1.256`$ and $`n = 40G + 1`$, so that $`a = 1/G`$ and $`\delta \le e^{-40}`$. The calls number under 1.122 times the root, and the chance is over $`0.7137p`$.

On one oracle the factors of a message lie in its row. Let $`p`$ be the chance for a session on a fresh message with $`\pi_0`$ written at the input of its factor, and let the session query no other factor in its row. Use the coupling of [Lemma 7](rounds.md#5-from-fresh-messages-to-independent-rows), and let $`\mathsf{Bad}`$ also hold if the ideal session on some $`(\mu_i, s_i)`$ touches another chosen message. The forger's own calls stay in the rows, so $`\mathsf{Bad}`$ has chance at most $`m(m/2 + Q + mQ)\zeta`$, and $`p`$ loses $`Q\zeta`$. With a bound under $`2^{192}`$, the chance to win is over $`(m + Q)2^{-192}`$, and so is $`p`$. Both losses are under a share $`2^{-26}`$ of these, which the rounding of the constants absorbs. $`\square`$

**Table C.** Bits that $`G`$ must exceed at $`p = 1`$, by the size of the free field.<sup>[computed](../../code/calc/bounds/rounds-factor.py)</sup>

| $`\log_2 F`$ | 0 | 10 | 20 | 30 | 35 | 37 | 40 | 45 | 50 |
|-|-|-|-|-|-|-|-|-|-|
| ML-DSA-44, level 128 | 61.9 | 71.9 | 81.9 | 91.9 | 96.9 | 98.9 | 101.9 | 106.9 | 111.9 |
| ML-DSA-65, level 192 | 157.3 | 167.3 | 177.3 | 187.1 | 190.3 | 191.0 | 191.5 | 191.8 | 191.9 |
| ML-DSA-87, held to 192 | 125.6 | 135.6 | 145.6 | 155.6 | 160.6 | 162.6 | 165.6 | 170.6 | 175.6 |

The forger in Theorem 27 needs messages accepted by the signers as requests, and it forges on one of these messages. If the forgery must be outside the accepted requests, the forger keeps two lists, and the free field counts as before. It hashes $`m`$ requests and $`m`$ targets with $`\bar{\mathbf{w}}_1`$, and a partner of a request is a target with its challenge. Corollary 28 (a) then holds with 2.002 in place of 1.001 in its first bound, so at ML-DSA-65 and $`p = 1`$ the factor must exceed 155.3, 175.3, 189.4, 190.3 and 191.7 bits for $`F = 1`$, $`2^{20}`$, $`2^{35}`$, $`2^{37}`$ and $`2^{45}`$.<sup>proof; [computed](../../code/calc/bounds/rounds-factor.py)</sup> At $`F = 1`$ the forger of section 2, which may aim at any fresh message, reaches the same figure with a small table. For the proof let $`i`$ be good, with $`k`$ usable requests below it. Target $`u`$ has $`c_i`$ with chance at least $`p_{\min}`$. The $`k`$ requests avoid $`c_i`$, and the other targets avoid these $`k + 1`$ values, with chance at least $`e^{-p^\ast m(k+1)}`$. Jensen's inequality puts $`(i-1)a`$ for $`k`$, and the sum over $`i`$ and $`u`$ is at least $`p(p_{\min}/p^\ast)e^{-mp^\ast}(1 - e^{-am^2p^\ast})`$. Take $`m = \lceil\sqrt{xB/a}\rceil`$ and $`n`$ as in (a). Given the targets, the other requests have a partner independently, each with chance at most $`mp_{\max}`$, so the limit on tests takes a share under $`e^{-14{,}000}`$ by Chernoff's bound. The calls number at most $`Q + 2m + nr`$, and the step to one oracle holds with $`2m`$ messages.<sup>[computed](../../code/calc/terms/rounds_factor.py)</sup>

The required size of the factor grows by one bit with each bit of free field, up to the point where the term in $`G`$ dominates. At ML-DSA-65 this happens near $`F = 2^{35}`$. Once that point is passed, the requirement approaches the level itself. Three consequences at ML-DSA-65 follow by putting values into Corollary 28, with $`p/K`$ for $`p`$ where the view fixes $`K`$ commitments for each value of the factor.<sup>proof; figures [computed](../../code/calc/bounds/rounds-factor.py)</sup>

- **One known commitment** costs a forger $`2^{113.9}/p`$ calls, where [Corollary 5](rounds.md#4-the-birthday-search) gives $`2^{114.7}/p`$. So $`K'`$ [prepared commitments](rounds.md#12-ways-out-and-limits-of-the-bound) need $`K' \gt 2^{78.1}p`$.
- **Shares of signers.** Let $`F = 1`$, and let each point that the coalition's signers hash have one of the $`K`$ commitments of its factor. Then [Theorems 11](rounds.md#7-the-bound-on-rounds-and-delays) and [12](rounds.md#8-votes-of-one-message), read for a fresh message, give $`p`$ with their shares. So for $`G \ge 2^{10}`$ the product $`K^2G/(p_s - \varepsilon_0)^2`$ must exceed $`2^{149.1}`$ with one corrupt signer of 17, and $`2^{154.9}`$ and $`2^{155.2}`$ for votes among 25 and 100 validators. At $`G = 1`$ each figure is one bit lower.
- **Signs.** At $`F = K = p = 1`$, a factor with 29 signs has 155.8 bits and is beaten at $`2^{191.3}`$ calls. One with 30 signs has 159.7 bits, which suffice in the following model.

**Proposition 29 (what suffices).** Let all factors $`\rho(\mu, s)`$ be uniform in $`\mathbb{Z}_G`$, for $`F \le G`$, and all values $`h(\mu, \pi)`$ uniform in $`\mathbb{Z}_B`$, independent and at one call each, as in [Corollary 25 (d)](rounds-quantum.md#3-lower-bounds-for-generic-search). Let a win need a request $`(\mu^\ast, s)`$ with the factor $`\pi`$, a message $`\mu' \ne \mu^\ast`$ with $`h(\mu', \pi) = h(\mu^\ast, \pi)`$, and an independent event of chance $`p`$. A classical forger with $`q \ge 1`$ calls wins with chance at most $`pq\bigl(1.006(q + 15)F/G + 400\ln G\bigr)/B`$. So $`158.7 + \log_2 F`$ bits of $`G`$, up to 1,000, give level 192 at ML-DSA-65.<sup>proof</sup>

*Proof.* Let the forger end with the three calls of its win, for $`q' = q + 3`$ calls. Let $`U_\pi`$ count the messages that some call names and that have $`\pi`$ among their factors. A message that is named for the first time counts with chance at most $`F/G`$, whatever came before. So $`\mathbb{E}e^{tU_\pi} \le \exp\bigl(q'(F/G)(e^t - 1)\bigr)`$, and Jensen's inequality at $`t = 0.01`$ gives $`\mathbb{E}\max_\pi U_\pi \le 1.006q'F/G + 100\ln G`$. A new value of $`h`$ is uniform given the past and all factors, so it meets each earlier value at its $`\pi`$ with chance $`1/B`$. A win needs such a pair with a message that counts in $`U_\pi`$, and these pairs of calls number at most $`q'\max_\pi U_\pi`$. Finally $`q'^2 \le q(q + 15)`$ and $`q' \le 4q`$. For $`q \lt 2^{192}`$ the bound is under $`q2^{-192}`$. $`\square`$

*A field of any size.* In the same model 194.5 bits of $`G`$, up to 1,000, give level 192 at ML-DSA-65 for any $`F`$. This is the smaller count from $`F = 2^{36}`$ on, and it lies 2.7 bits above the entry of Table C at $`2^{45}`$.<sup>proof; [computed](../../code/calc/bounds/rounds-factor.py)</sup> For take $`q \lt 2^{192}`$, and see which of the three calls of the win was first made last. If it is a call of $`h`$, let $`U_\pi`$ count the calls of $`\rho`$ that gave $`\pi`$. The proof above then holds with 1 in place of $`F`$, and gives a chance under $`q2^{-207}`$. If it is the call of $`\rho`$, let $`c_\mu`$ count the $`\pi`$ at which $`h(\mu, \pi)`$ was called and met the value of another message. A new factor of $`\mu`$ is uniform, so it is one of the $`\pi`$ counted so far with chance their number over $`G`$, and the case has chance at most $`q'\,\mathbb{E}\max_\mu c_\mu/G`$. At most $`q'`$ pairs of calls of $`h`$ at one $`\pi`$ hold a given $`\mu`$, each meets with chance $`1/B`$, and at most $`q'`$ messages are named. So Jensen's inequality at $`e^t = 2^{36}`$ gives $`\mathbb{E}\max_\mu c_\mu \le (\ln q' + 2^{36}q'/B)/(36\ln 2) \lt 5.6`$. This mean is also at most $`q'^2/B`$, which serves for $`q \lt 3{,}000`$, and beyond that $`q' \le 1.001q`$. So this case has chance at most $`5.61q/G \lt q2^{-192.01}`$, and the two cases together stay under $`q2^{-192}`$.<sup>[computed](../../code/calc/terms/rounds_factor.py)</sup>

## 2. One class under a limit

**The model** follows [the quantum file](rounds-quantum.md#1-the-model-and-what-carries-over), in rows. A *round* may hold calls that do not wait for each other, and the number of rounds of a program is its *depth*. The lister's $`L`$ calls have depth $`d_L`$. The forger reads its table in superposition, and such reads cost nothing. To this we add one premise.

- **(U)** For each $`\mathsf{st}`$, a list on a fresh message names $`K`$ points. Their classes are uniform and independent, and can be read after the first $`L_0 \le L \le Q`$ calls, in depth $`d_0 \le d_L`$.

With $`K = L_0 = d_0 = 1`$ and $`L = 2`$, a hashed factor with no free field satisfies (U) if distinct values give distinct commitments, under any shift. The lister hashes first the factor, which names the class, and then the point. The same call may fix a public shift, which is removed by the conversion. Define $`K_0 = L_0/K`$ and $`\sigma = K/G`$. A list contains a point of a given class with chance $`\eta = 1 - (1 - 1/G)^K`$, which belongs to $`[\sigma - \sigma^2/2, \sigma]`$.

**The level.** Grover's search with one check, run for $`j`$ steps, makes $`J = 2j + 1`$ calls in depth $`J`$. The keys are divided into $`P`$ parts, and one run is assigned to each part. The inequality $`\lvert\sin J\theta\rvert \le J\sin\theta`$ bounds the chance of finding the key with $`PJ`$ calls by $`J^2P2^{-\lambda}`$. In this form, key search in depth $`\mathcal{D}`$ therefore costs at least $`2^\lambda/\mathcal{D}`$, and we use this as the level.

In this level, each step of key search counts as two calls. [At one call](rounds-quantum.md#1-the-model-and-what-carries-over), 2 fewer bits are needed under a limit on depth.

**Lemma 30 (short runs).** Let $`J`$ be odd, and put $`\Delta_J = J^2/3`$ for $`J \ge 3`$ and $`\Delta_1 = 0`$. Let each of $`M`$ indices carry an independent value with one distribution $`\nu`$, and mark those with a value in a set $`C`$. A run with $`J`$ evaluations gives a marked index with chance at most $`J^2\nu(C)`$. For each $`E \subseteq C`$ it gives an index with a value in $`E`$ with chance at least $`J^2\nu(E)\bigl(1 - \Delta_J(\nu(C) + 1/M)\bigr)`$. Given that it is marked, the index found carries a value with the distribution $`\nu`$ given $`C`$.<sup>proof</sup>

*Proof.* Let $`t`$ indices be marked, $`t_E`$ of them by a value in $`E`$, and let $`\sin^2\theta = v^2 = t/M`$. By [the first fact of Boyer et al.](rounds-quantum.md#2-two-forgers), the run gives a uniform marked index with chance $`\sin^2J\theta \le J^2v^2`$. We claim $`\sin^2J\theta \ge J^2v^2(1 - \Delta_Jv^2)`$. For $`J = 1`$ both sides are equal. Let $`J \ge 3`$ and $`Jv \lt \sqrt3`$, as the claim is empty otherwise. If $`J\theta \le \pi/2`$, use $`\theta \ge v`$ and $`\sin^2z \ge z^2 - z^4/3`$. If not, $`v \lt 1/\sqrt3`$ gives $`\theta \lt 1.067v`$, so $`J\theta \lt 1.85`$ and the left side is over 0.92, while the right side is at most $`3/4`$. So the chance for $`E`$ is at least the mean of $`(J^2t_E/M)(1 - \Delta_Jt/M)`$, and $`\mathbb{E}t_Et \le M\nu(E)(1 + M\nu(C))`$. The last claim holds since the run reads only the pattern of marks. $`\square`$

**The forger.** Its parameters are odd $`J_1`$ and $`J_2`$ and numbers $`n_0`$, $`n_1`$ and $`n_2`$. A run with $`J`$ evaluations has its own domain of $`1000J^2`$ fresh messages, derived by the forger as in [section 2 there](rounds-quantum.md#2-two-forgers).

1. Draw a uniform class $`\pi`$. Perform $`n_1`$ runs in parallel, each with $`J_1`$ evaluations of the $`L_0`$ calls. A message is marked if its list holds a point of class $`\pi`$. For each of the first $`n_0`$ runs that output a marked message, run the lister in full and store the cell of the first such point, and its message.
2. Perform $`n_2`$ runs in parallel, each with $`J_2`$ calls. A message $`\mu'`$ is marked if its challenge at the target of $`\pi`$ gives a stored cell. Select the first run whose output is a marked $`\mu'`$, and the first request that stored this cell.
3. Request a signature, follow the scheme and convert.

**Theorem 31 (one class, any depth).** Put $`a^- = J_1^2\eta(1 - \Delta_{J_1}\sigma - 1/3000)`$, $`a^+ = J_1^2\sigma`$, $`k^\pm = n_1a^\pm`$ and $`\alpha^\pm = J_2^2(1 + k^\pm)p_{\max}`$, with $`0 \lt a^-`$, $`a^+ \le 1`$ and $`\alpha^+ \le 1`$. Let $`\delta`$ be the chance of $`n_0`$ or more successes in $`n_1`$ trials of chance $`a^+`$, and put $`\Xi = (1 - (1 - \alpha^-)^{n_2})(1 - \alpha^+/3 - 1/3000) - n_2\alpha^+\delta`$. The forger makes at most $`n_1J_1L_0 + n_0L + n_2J_2`$ calls before the session, in depth $`J_1d_0 + d_L + J_2`$, and stores at most $`n_0`$ cells. If $`\Xi \ge 0`$, it wins with chance at least

```math
\frac{p_{\min}}{p_{\max}}\cdot\frac{k^-}{1 + k^-}\cdot\Xi\cdot\frac{p - K^2/2G}{K} - \frac{n_2J_2^2(k^+)^2Lp_{\max}^2}{2G\eta}.
```

This holds also when any real $`G' \ge G`$ replaces $`G`$, including in $`\sigma`$ and $`\eta`$.<sup>proof</sup>

*Proof.* *Step 1.* Fix $`\mathsf{st}`$ and $`\pi`$. By (U) and Lemma 30 the runs are independent, and each succeeds with one chance $`a \in [a^-, a^+]`$ that reads neither $`\mathsf{st}`$ nor $`\pi`$. The message found, with its row, is a fresh one given its mark. Call run $`i`$ *good* if it succeeds and a session on its message ends on its list at the first point of class $`\pi`$, whose cell is $`e_i`$. Let $`p_\pi`$ be the chance that a session on a fresh message ends on its list in class $`\pi`$. Two listed points lie in $`\pi`$ with chance at most $`K^2/2G^2`$, so run $`i`$ is good with chance at least $`a(p_\pi - K^2/2G^2)/\eta`$. The sum of $`p_\pi`$ has mean $`p`$ and $`G\eta \le K`$, so the mean over $`\mathsf{st}`$ and $`\pi`$ is at least $`ap'`$ with $`p' = (p - K^2/2G)/K`$.

*Overlaps.* Let $`\ell_\pi`$ be the mean number of points of class $`\pi`$ that a lister queries, so $`\sum_\pi\ell_\pi \le L`$. Fix the outcomes of the runs before $`i`$, with $`k`$ cells. The proof of Lemma 3, summed over points of class $`\pi`$, bounds by $`\ell_\pi kp_{\max}`$ the chance that a fresh list has such a point with one of these cells. So run $`i`$ succeeds with a cell that an earlier run stored with chance at most $`a\ell_\pi kp_{\max}/\eta`$, whose mean is at most $`a \cdot (i - 1)aLp_{\max}/G\eta`$.

*Step 2.* Let $`\mathsf{Win}_{ui}`$ say that run $`i`$ is good, the number $`k_i`$ of other runs that succeed is under $`n_0`$, no earlier run stored $`e_i`$, run $`u`$ of step 2 gives a message with the cell $`e_i`$, and the runs before $`u`$ give unmarked messages. These events are disjoint, and on each the forger wins. Fix all of step 1. The runs of step 2 are independent, on challenges with masses between $`p_{\min}`$ and $`p_{\max}`$, and at most $`1 + k_i`$ cells are stored.

Put $`y = J_2^2(1 + k_i)p_{\max}`$ and $`\Psi_u(y) = (1 - y/3 - 1/3000)_+(1 - y)_+^{u-1}`$. By Lemma 30 the last two conditions hold with chance at least $`J_2^2p_{\min}\Psi_u(y)`$. A product of convex, falling, non-negative functions is convex and falling. The count $`k_i`$ is independent of the event that run $`i`$ is good, since the other runs succeed with the chance $`a`$ whatever $`\mathsf{st}`$ and $`\pi`$ are. So Jensen's inequality puts $`\alpha = J_2^2(1 + n_1a)p_{\max}`$ in place of $`y`$, and $`k_i \ge n_0`$ takes at most $`\delta`$ off each $`\Psi_u`$. With $`\Psi_u \le 1`$ on overlaps, the sum over $`u`$ and $`i`$ is at least $`(J_2^2p_{\min}n_1a/\alpha)\,p'\bigl((1 - (1 - \alpha)^{n_2})(1 - \alpha/3 - 1/3000) - n_2\alpha\delta\bigr)`$ less the last term of the claim. Here $`J_2^2p_{\min}n_1a/\alpha`$ and $`1 - (1 - \alpha)^{n_2}`$ rise with $`a`$, and $`\alpha \le \alpha^+`$.

*More classes.* Let the forger keep each place of each list only if a coin of its own with bias $`G/G'`$ says so, and read "point of class $`\pi`$" as a kept one. A place then shows such a point with chance $`1/G'`$, independently, which gives $`\eta`$ and the term for two points at $`G'`$. The coins do not read the rows, so $`p_\pi`$ and the bound on overlaps shrink by $`G/G'`$, and their means over $`\pi`$ have $`G'`$ in place of $`G`$. $`\square`$

**Corollary 32 (cost).** Let $`1000(Q + 1) \le \sqrt{B}`$ and $`p \ge B^{-1/2}`$.

- (a) For any $`G^+ \ge \max(G, 2000K^2L/p)`$ with $`K_0G^+ \le 2^{-20}B`$, a classical forger storing at most $`1.35\sqrt{B/(K_0G^+)} + 2`$ cells has cost at most $`3.16\,K\sqrt{K_0G^+B}/p`$.
- (b) For $`\mathcal{D} \ge 6000Q`$ and any $`G^+ \ge \max(G, 2000K^2L/p, K\mathcal{D}^2/d_0^2)`$ with $`K_0d_0G^+ \le 2^{-20}B`$, a forger of depth $`\mathcal{D}`$, counting set-up and session, has cost at most $`6.6\,K\sqrt{K_0d_0G^+B}/(p\mathcal{D})`$. When $`\mathcal{D} \le d_0\sqrt{G^+/K}/8`$, the constant 6.6 improves to 6.32.

When $`Q \le 2^{90}`$, both hold on one oracle wherever they are below the level for $`\lambda \le 192`$.<sup>proof</sup>

*Proof.* Use Theorem 31 with $`G^+`$, and write $`G`$ for it. A bias of 1,000 binary digits meets $`G^+`$ from above within a share that the constants absorb. In (a) take $`J_1 = J_2 = 1`$ and read $`d_0`$ as 1 below. A run is then classical and needs no domain: it draws one fresh message, which meets the bounds of Lemma 30. The runs go one after another, so only the stored cells are kept. In (b) take the largest odd $`J_1 \le (\mathcal{D} - 2Q)/2d_0`$ and $`J_2 \le (\mathcal{D} - 2Q)/2`$. Since $`d_0 \le d_L \le L \le Q`$, the depth is at most $`\mathcal{D}`$, both $`J_1d_0`$ and $`J_2`$ lie in $`[0.4995\mathcal{D}, 0.5\mathcal{D}]`$, and $`a^+ \le 1/4`$, or $`1/256`$. Put $`\chi = a^-/a^+`$, which is at least 0.999 in (a), and 0.916 or 0.998 in (b). Put $`x = 1.256`$, $`W = \sqrt{K_0d_0GB}`$ and $`k_0 = \sqrt{\chi x}\,B/W \ge 1{,}090`$, and take $`n_1 = \lceil k_0/a^- \rceil`$, $`n_0 = \lceil 1.2k^+ \rceil`$ and $`n_2 = \lceil x/\alpha^- \rceil`$.

*The chance.* We have $`k_0 \le k^- \le k_0 + 1/4`$ and $`\delta \lt e^{-14}`$. In (b) $`\alpha^+ \le 0.3(d_0/L_0)W/B \lt 2^{-11}`$, by $`G \ge K\mathcal{D}^2/d_0^2`$, and in (a) it is far smaller. The last term of Theorem 31 is under $`k^+L/(pB)`$ times the first, and $`K_0G \ge 2000L/p`$ makes this share at most $`0.027\sqrt{Q/(pB)} \lt 0.001`$. So the forger wins with chance at least $`0.995(1 - e^{-x})p/K \gt 0.7116\,p/K`$.

*The calls.* The runs of step 1 take $`k_0K_0G/(\chi J_1)`$ calls and those of step 2 at most $`xB/(J_2k_0)`$, up to the roundings. In (a) each is $`\sqrt{x/\chi}\,W`$, and in (b) each is at most $`\sqrt{x/\chi}\,W/(0.4995\mathcal{D})`$. The roundings, $`n_0L`$ and $`Q`$ add under a thousandth of the sum. The quotients are under 3.16, 6.6 and 6.32.

*One oracle.* Read (U) for a fresh digest and row that are written over any oracle. The runs range over $`M^\ast \le 1000(n_1J_1^2 + n_2J_2^2) \le 2400W`$ messages, and a cost under the level gives $`M^\ast \le 2^{\lambda + 10}p/K`$. Use the coupling of Lemma 7 for all these messages, and let $`\mathsf{Bad}`$ also hold if the ideal session on one of them touches another. Outside $`\mathsf{Bad}`$ the functions that the runs evaluate are the same in the true and in the ideal world, so the runs and the session are too. $`\mathsf{Bad}`$ has chance at most $`M^\ast\bigl(M^\ast/2 + Q + M^\ast(L + Q)\bigr)\zeta \lt 2^{-14}p/K`$, and $`p`$ loses $`Q\zeta`$. $`\square`$

**Table D.** Bits that $`K^2K_0d_0G^+/p^2`$ must exceed, for the least $`G^+`$ and in the ranges of Corollary 32, with $`d_0 = 1`$ in the first column. For a hashed factor at $`p = 1`$ these are bits of $`G`$, up to the depth in the last column.<sup>[computed](../../code/calc/bounds/rounds-factor.py)</sup>

| Parameter set | classical, against $`2^\lambda`$ | depth $`\mathcal{D}`$, against $`2^\lambda/\mathcal{D}`$ | largest $`\mathcal{D}`$ for a hashed factor |
|-|-|-|-|
| ML-DSA-44, $`\lambda = 128`$ | 59.9 | 57.7 | $`2^{28.8}`$ |
| ML-DSA-65, $`\lambda = 192`$ | 155.3 | 153.2 | $`2^{76.6}`$ |
| ML-DSA-87, held to 192 | 123.6 | 121.5 | $`2^{60.7}`$ |

The following remarks apply to Corollary 32 and Table D.

- **Limited depth.** Under a depth limit, key search and the forger gain the same factor $`\mathcal{D}`$, and the classical count is nearly restored. A hashed factor must then have 153 bits at ML-DSA-65, up from the 115 that [Corollary 21](rounds-quantum.md#2-two-forgers) requires at unlimited depth. Under the same premise, and in the form of section 1 with shares of signers, the coalition draws one place among the $`K`$; the lister hashes the factor and names the commitment at the chosen place. The lister's list consists of one point. After one call its class is apparent, and that class is uniform if distinct values map to distinct commitments. It follows that the list satisfies (U) with $`L_0 = d_0 = 1`$ and with $`p/K`$ in place of $`p`$. Because the product of Table D divides by $`p^2`$, a share of signers enters squared.<sup>proof</sup>
- **Sufficient bits under a limit.** For $`6000Q \le \mathcal{D} \le 2^{76.6}`$, the requirement under a limit is known with an accuracy of six bits in the generic model. Consider ML-DSA-65 with $`K = L = 1`$, independent lists and targets, and a schedule set in advance. There, 159.0 bits are enough over the ranges of [Proposition 26](rounds-quantum.md#3-lower-bounds-for-generic-search), which begin at $`\mathcal{D} = 2^{12}`$: its bound $`\sqrt{GB}/(1.1\,\mathcal{D})`$ reaches $`2^{192}/\mathcal{D}`$ at $`G = 1.21 \cdot 2^{384}/B \lt 2^{159.0}`$.<sup>proof; [computed](../../code/calc/bounds/rounds-quantum-consts.py)</sup> This result does not cover a hashed factor. For a hashed factor, it is not known what count suffices under a limit.
- **Memory.** The forger of section 1 keeps every one of its challenges, and at 157.3 bits these number $`2^{191.5}`$. The forger of Corollary 32 (a) stores $`2^{35.5}`$ cells at $`G^+ = 2^{155.3}`$. So with a small table the figure shown is two bits lower.<sup>proof (Corollaries 28 (a) and 32 (a)); [computed](../../code/calc/bounds/rounds-factor.py)</sup>
- **Gate cost.** Denote by $`\mathsf{c}_1`$ and $`\mathsf{d}_1`$ the number of gates and the depth of a step of the runs in step 1, and by $`\mathsf{c}_2`$ and $`\mathsf{d}_2`$ those in step 2. At depth $`\mathcal{M} \le \mathsf{d}_1\sqrt{G}/2`$, the same count puts the cost at about $`1.57\sqrt{\mathsf{c}_1\mathsf{d}_1\mathsf{c}_2\mathsf{d}_2GB}/\mathcal{M}`$ gates. Using [the circuits of Table B](rounds-quantum.md#4-prices), key search on AES-192 costs $`2^{219.8}/\mathcal{M}`$ up to $`\mathcal{M} = 2^{70}`$. From $`2^{76}`$ onward, with a run checking two blocks, it costs $`2^{220.8}/\mathcal{M}`$. With ten permutations to a call, $`G`$ then needs 137.8 bits at ML-DSA-65 in the first range and 139.8 from $`2^{76}`$ to $`2^{82}`$. A class test made of two permutations adds 4.6 bits, and a SHAKE circuit with half the gates and half the depth adds 4. With both changes and $`2^{221}/\mathcal{M}`$ as the level, the figure is 148.8. Measured in classical gates and compared with $`2^{207}`$, two lists cost $`3.13\sqrt{\mathsf{c}_1\mathsf{c}_2GB}`$. This corresponds to 144.3 bits, or 146.6 with the class test above. With one list the figure is 146.3, and with one list and tested requests it is 146.9: $`q_h`$ points at ten permutations and $`3q_h`$ class tests at two result in $`4q_h^2/GB`$ pairs. These figures assume the gate counts of Table B.<sup>[estimated](../../code/calc/bounds/rounds-factor.py)</sup>

## 3. Limits

- Section 1 is classical, counting calls and taking memory to be free. For $`F \gt 2^{-40}G`$, the root in Corollary 28 (a) stays near $`2^{20}\sqrt{B}`$, much lower than the level, and so none of the counts of bits depends on it.
- Section 2 assumes that a request has no free field, that classes are uniform, and that reads of the table in superposition are free. Using the figures of Table D, the range of depths is non-empty only if $`Q \le 2^{64}`$ at ML-DSA-65 and $`Q \le 2^{16}`$ at ML-DSA-44.
- The row for ML-DSA-87 measures that parameter set against level 192. Its designated level, 256, is not covered by these results, since Corollary 28 (a) stops at $`G/r = 2^{216}`$, Corollary 32 at 237 bits, and the steps to one oracle at level 192.
- Every result here is for a single session. If responses leave room for a sum, [sums of open sessions](open-sessions.md) need more bits.

**Credit.** Lemma 30 relies on the first fact of Boyer et al. about runs of Grover's search, in the form used in [the quantum file](rounds-quantum.md#2-two-forgers).
