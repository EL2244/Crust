# An engine gives oblivious transfer

This page shows that any preprocessing that hides a product or a term from every $`T - 1`$ of at most $`2T - 2`$ parties implies oblivious transfer, and that no preprocessing can do this if a random oracle is the only primitive. It follows on from [what a jointly secret nonce costs](joint.md).

Moulin and the designs that use seeds need an *engine*, a preprocessing after which the signers hold shares of values that no $`T - 1`$ of them may learn. Examples are the factors of a product and a nonce before its commitment opens. If there are at most $`2T - 2`$ parties, they divide into two sides of at most $`T - 1`$ each, and the value is hidden from both.

The theorems below show that the two sides can then use runs of the engine to obtain oblivious transfer against efficient passive parties. Each theorem states what it loses. In a model with a random oracle, private channels and keys the parties generate themselves, no engine hides its value. Within quadratically many calls, one side always gains a constant advantage. The model assumes static, passive corruption and classical messages, and no dealer hands out keys.

The results can be avoided in three ways:
- with more parties, as [helped Moulin](../../ideas/test-hidden/moulin-helped.md) does by preparing on $`2T - 1`$ of them;
- with a dealt set-up;
- with an engine built on the structure of MLWE.

The limits that bear on the last two are given in Section 6.

For each result, the table shows what it assumes to be hidden and what follows from it.

| Result | What is hidden | What follows |
|-|-|-|
| Theorem 1 | the factors of a product, or the root of an unopened square | a transfer from one run |
| Theorem 2 | a flat term: a sign, the standard's nonce, Gyre's nonce, a stock key before $`\mathbf{t}`$ opens | a transfer with error $`2^{-k}`$ from about $`k`$ runs |
| Theorem 3 | a term of any known distribution but a point or the uniform one | a transfer from runs polynomial in $`k`$, $`1/d`$ and $`1/\upsilon`$ |
| Theorem 4 and its corollary | a value uniform on $`2\delta`$ neighbours, $`3\delta \le q`$, at constant advantages, and any of the above at small ones | at a fixed oracle, a transfer by a published amplification |
| Theorem 5 | any of these, on a random oracle | a side with a constant advantage, in quadratically many calls |
| Lemma 6 | a nonce, on free shared strings | private messages can go in public |

## 1. Model

**Sides.** At most $`2T - 2`$ parties take part in a protocol $`\Pi`$, with a coordinator that may be corrupt beside any $`T - 1`$ of them. All follow $`\Pi`$, send classical messages and call an oracle $`O`$, which is fixed, or drawn first and counted in all chances. Nothing is dealt: beside $`O`$ there are only keys that a party makes itself, uniform keys of sets of parties and uniform public strings. A *run* is $`\Pi`$ on fresh coins with its set-up, so runs are independent given $`O`$. Split the parties into two sets of at most $`T - 1`$, and add the coordinator to the first. One player runs each *side*. A key or string that both sides know is drawn by the first player and sent, which changes no view. $`V_i`$ is the view of side $`i`$. Each side adds its points of a linear sharing with their public weights, so all shares below are additive.

**Advantage.** A *test* is an algorithm with values in $`[0, 1]`$ that may call $`O`$. Let the two views fix a value $`X`$, and let $`X'`$ be a fresh draw from a known distribution $`\mu`$. (A public shift of $`\mu`$ comes off the first share.) The *advantage* $`\varepsilon_i`$ of side $`i`$ is the largest $`\lvert\mathbb{E}\phi(V_i, X) - \mathbb{E}\phi(V_i, X')\rvert`$ over a class of tests $`\phi`$, and $`\varepsilon_0 = \min(\varepsilon_1, \varepsilon_2)`$. In Theorems 1 to 3 the class holds each test that calls a test against the transfer once, and makes the runs, draws and steps of one transfer itself. Such tests draw from $`\mu`$ within total variation $`\theta`$, and we put $`\bar\varepsilon_i = \varepsilon_i + 2\theta`$.

**Transfer.** A sender has bits $`m_0, m_1`$ and a receiver a bit $`\chi`$. A protocol is an $`(\eta, \varepsilon_S, \varepsilon_R)`$-*transfer* if for all inputs the receiver misses $`m_\chi`$ with chance at most $`\eta`$, a test moves by at most $`\varepsilon_S`$ between the sender's views at $`\chi = 0`$ and 1, and by at most $`\varepsilon_R`$ between the receiver's views at $`m_{1-\chi} = 0`$ and 1. A simulator that runs both sides on a default input then gives the usual passive security.

**Lemma 1 (from a simulation).** Let $`\Pi`$ realise an ideal box against side $`i`$ with error $`\varepsilon`$, for environments that see $`V_i`$ and $`X`$, draw by the sampler and run a test.<sup>proof</sup>

- (a) In the ideal run let $`X`$ be within total variation $`\vartheta`$ of a fresh draw, given the simulator's state. Then $`\varepsilon_i \le 2\varepsilon + \vartheta + 2\theta`$.
- (b) Let each party end in a pass or a miss, which environments see, and let a run *pass* if all parties do. Let the premise of (a) hold with these outcomes in the state and with $`X'`$ for $`X`$ where the run misses. In $`\Pi_k`$ the players make up to $`k`$ runs, tell each other the outcomes, and keep the shares of the first run that passes, or zeros if none does. If a real run misses with chance $`\gamma(O)`$, then $`\Pi_k`$ has $`\varepsilon_i \le k(2\varepsilon + \vartheta + 2\theta) + g_k`$ for $`g_k = \mathbb{E}\gamma(O)^k`$.

*Proof.* (a) Go from the real pair $`(V_i, X)`$ to the ideal one, replace $`X`$ by $`X'`$ and this by a draw of the sampler, go back, and return to $`X'`$. The simulator answers the test's calls from its state. (b) Write a test as $`\phi_0 + \dots + \phi_k`$, where $`\phi_j`$ is the test if run $`j`$ is the first that passes (none, for $`j = 0`$) and 0 if not. Both means of $`\phi_0`$ lie in $`[0, g_k]`$. For $`j \ge 1`$, $`\phi_j`$ is a test on run $`j`$ that makes the earlier runs itself and is 0 where run $`j`$ misses, so the steps of (a) apply. $`\square`$

On a random oracle each run can read $`O`$ under a label of its own, and then $`g_k`$ is the $`k`$-th power of the mean of $`\gamma(O)`$.

The functionality $`\mathcal{F}_{\mathrm{prep}}`$ of [unaided Moulin](../../specs/moulin-unaided.md#4-preprocessing) is such a box. Let $`\Pi`$ realise it on the program of key generation among $`N = T`$ parties, stop at the final check, and take [a row for sd](../../specs/moulin-unaided.md#62-the-program). Let $`a`$ be one coordinate over $`\mathbb{F}_P`$ of the row's first key, $`b`$ a bare mask and $`c`$ this coordinate of their shared product. An environment forms $`X = (a, b)`$ from the honest shares and those in $`V_i`$. Each side leaves out a party, so a run that passes has a first honest pass. There the shares of $`a`$ and $`b`$ of one honest party become uniform given the past, by [Lemma 5 of its proof](../moulin-unaided.md#6-preprocessing-game-5). The simulator gets nothing of them, and by rule 3 there they decide no later pass, so $`\vartheta = 0`$ in (b). The box makes products exact only with the coordinator's additions as one more share, so let $`\eta`$ bound the chance that a real run passes with $`c \ne ab`$. Then Theorem 1 applies to $`\Pi_k`$, with $`\varepsilon_i \le 2k(\varepsilon + \theta) + g_k`$ and $`k\eta`$ for $`\eta`$.<sup>proof</sup> So at a fixed $`O`$ or under labels a constant chance of a miss, as under [the engine's own checks](../../specs/moulin-unaided-engine.md#7-checks-and-rules), costs only more runs.

**Lemma 2 (fresh values).** Let a test read the views of side $`i`$ and the values $`X_j`$ of $`n`$ runs, and coins of its own. Its mean moves by at most $`n\bar\varepsilon_i`$ when all $`X_j`$ are replaced by independent draws from $`\mu`$, and by at most $`n\bar\varepsilon_0`$ if it reads no view.<sup>proof</sup>

*Proof.* Replace the values by draws of the sampler, one run at a time. Step $`j`$ is a test on run $`j`$ that makes the other runs itself, so it costs $`\varepsilon_i + \theta`$. The last hybrid is within $`n\theta`$ of exact draws. $`\square`$

If one run hides a vector of $`n`$ independent coordinates as a whole, its coordinates serve for the $`n`$ runs below, and $`n\bar\varepsilon_i`$ becomes the advantage on the vector.

## 2. Products

**Theorem 1.** Let the sides hold $`(a_i, b_i, c_i)`$ in a finite commutative ring, put $`a = a_1 + a_2`$ and $`b = b_1 + b_2`$, let $`c_1 + c_2 = ab`$ but for a chance $`\eta`$, and take the advantages for $`X = (a, b)`$ and the uniform $`\mu`$. Then one run and two messages give an $`(\eta, 2\varepsilon_1, 2\varepsilon_2 + 2\eta)`$-transfer. The same holds for shares of $`a`$ and $`a^2`$ with $`X = a`$, if 2 is a unit.<sup>proof</sup>

*Proof.* Take the messages of [Proposition 6](joint.md#what-can-make-the-calls). The receiver, side 2, sends $`a_2`$ and $`\chi - b_2`$. The sender returns $`u = m_1 - m_0 - a_1`$ and $`v = m_0 + a_1(\chi - b_2) + c_1 - ab_1`$. With $`e = c_1 + c_2 - ab`$ we have $`c_2 - a_2b_2 + v + u\chi = m_\chi + e`$, which the receiver outputs.

The sender's view is a function of $`V_1`$, $`(a, b)`$ and the inputs, as $`a_2 = a - a_1`$ and $`b_2 = b - b_1`$. On a fresh pair $`\chi - b_2`$ is uniform given $`V_1`$ and $`a_2`$, so the views for both $`\chi`$ lie within $`\varepsilon_1`$ of one distribution. For the receiver, put $`m_\chi - c_2 + a_2b_2 - u\chi`$ for $`v`$, at a cost of $`\eta`$. The view is then a function of $`V_2`$, $`u`$, $`\chi`$ and $`m_\chi`$, and on a fresh pair $`u = m_1 - m_0 - a + a_2`$ is uniform given $`V_2`$.

For a square put $`s_i = (c_i - a_i^2)/2`$, so that $`s_1 + s_2 = a_1a_2 + e/2`$ for $`e = c_1 + c_2 - a^2`$. The receiver sends $`\chi - a_2`$, the sender returns $`u`$ and $`v = m_0 + a_1(\chi - a_2) + s_1`$, and the receiver outputs $`s_2 + v + u\chi = m_\chi + e/2`$. On a fresh $`a`$ the other side's share is uniform given each view, and the same steps follow. $`\square`$

## 3. Terms

Let $`X = y_1 + y_2`$ modulo $`q`$. Fix a shift $`\delta`$, and let $`\mu_0 = \mu`$ and $`\mu_1(o) = \mu(o - \delta)`$. To *send* a bit $`x`$ on a run, the sender sends $`y_1 + x\delta`$, and the receiver forms $`o = X + x\delta`$. An opened square gives a term, its sign. So does the joint part of a nonce, once each side takes the noise that it added off its share.

Call $`\mu`$ *flat at* $`\varrho \gt 0`$ if there are sets $`E, R_0, R_1`$ with $`\mu_0 = \mu_1 \gt 0`$ on $`E`$, $`\mu_{1-x} = 0 \lt \mu_x`$ on $`R_x`$, and $`\mu_0(E) = \mu_0(R_0) = \mu_1(R_1) = \varrho`$, and if these sets are easy to recognise.

**Theorem 2.** If $`\mu`$ is flat at $`\varrho`$, then $`n`$ runs give a $`(2(1 - \varrho)^n + n\bar\varepsilon_0,\ 2n\bar\varepsilon_1,\ 2n\bar\varepsilon_2)`$-transfer.<sup>proof</sup>

*Proof.* The sender sends a fair bit $`x_j`$ on each run. Call run $`j`$ *read* if $`o_j \in R_0 \cup R_1`$, which names $`x_j`$, and *erased* if $`o_j \in E`$. If no run is read or none is erased, the receiver says so and stops. Else it sends $`(j_0, j_1)`$ with the first read run as $`j_\chi`$ and the first erased one as $`j_{1-\chi}`$, and the sender returns $`m_0 \oplus x_{j_0}`$ and $`m_1 \oplus x_{j_1}`$. Each side's view, and the event of a miss, are functions of the inputs, the bits and what Lemma 2 replaces, so take fresh values. For both values of $`x_j`$ a run is read with chance $`\varrho`$ and erased with chance $`\varrho`$, independently of $`V_1`$ and of the other runs. Swapping the two names keeps this distribution, so the receiver's message has one distribution for both $`\chi`$, given all that the sender holds. Given all $`V_2`$ and $`o_j`$ the bits are independent, and an erased one is fair, so $`m_{1-\chi}`$ lies under a fair bit. A read bit is right, and a class is empty with chance at most $`(1 - \varrho)^n`$. $`\square`$

| Term | $`\mu`$ | $`\delta`$ | $`\varrho`$ |
|-|-|-|-|
| a bit, or a sign $`s`$ as $`(s + 1)/2`$, at an odd modulus | uniform on 0 and 1 | 1 | 1/2 |
| a coordinate of the standard's nonce | uniform on $`2^{20}`$ neighbours | $`2^{19}`$ | 1/2 |
| a coefficient of a stock key, in shares before $`\mathbf{t}`$ opens | uniform on $`[-4, 4]`$ | 4 | 4/9 |
| a coordinate of [Gyre's nonce](../gyre.md), $`\lfloor\xi/8\rfloor - m`$ | on $`[-287, 1047840]`$, of mass $`8/q`$ on $`[288, 1047264]`$ | 523,776 | 0.4994 |

**Table 1.** Flat terms. In the last row $`\lfloor\xi/8\rfloor`$ has the mass $`8/q`$ on each of 0 to 1,047,551 and $`m`$ is uniform on $`[-288, 287]`$. Each set has 523,200 points, $`[524064, 1047263]`$ for $`E`$, $`[288, 523487]`$ for $`R_0`$ and $`[1047841, 1571040]`$ for $`R_1`$, and nothing wraps.

For other terms let $`q`$ be prime and $`\mu`$ neither a point nor uniform on all residues. Two points of its support differ by some $`\delta \ne 0`$, which generates $`\mathbb{Z}_q`$, so $`\mu_0`$ and $`\mu_1`$ differ and overlap. Let $`d, \upsilon \gt 0`$ be known lower bounds on their total variation distance and on one less this distance, and put $`\lambda = \mu_1/\mu_0`$ and $`M = \ln(4/\upsilon)`$.

**Theorem 3.** Let $`l \ge 2/d`$ and $`k \ge 1`$. Let the receiver compute a function $`g`$ within $`1/16l`$ of $`\ln\lambda`$ where both masses are positive, and equal to it where one vanishes. Then $`n = 2k\lceil 200Ml^2/\upsilon^2\rceil`$ runs give a $`(k(e^{-l} + e^{-ld^2/13}) + n\bar\varepsilon_0,\ 2n\bar\varepsilon_1,\ 4^{-k} + 2n\bar\varepsilon_2)`$-transfer.<sup>proof</sup>

*Proof.* Run the protocol of [Theorem 7 on engines](joint-engines.md#6-a-hidden-term-gives-oblivious-transfer), with its $`\Lambda`$ and size $`S`$, on $`k`$ groups of $`\lceil 200Ml^2/\upsilon^2\rceil`$ bits. Put $`t = 1/4l \le d/8`$ and $`\tilde\Lambda = g(o) - g(o')`$. A bit is *good* if $`\lvert\tilde\Lambda\rvert \ge d - t/2`$ and *bad* if $`\lvert\tilde\Lambda\rvert \le 3t/2`$, the guess is the sign of $`\tilde\Lambda`$, and the receiver stops if a group lacks $`l`$ bits of a kind. Lemma 2 again gives fresh values, on which $`\tilde\Lambda`$ is within $`t/2`$ of $`\Lambda`$. Steps 1 and 2 there hold for lower bounds $`d`$ and $`\upsilon`$.

1. *The sender.* $`\lvert\tilde\Lambda\rvert`$ does not change when $`o`$ and $`o'`$ swap, so it has one distribution for both bits. The kinds are thus independent with one distribution, given the sender's view, and the named sets are a uniform pair of disjoint sets for both $`\chi`$.
2. *Counts.* A bias of $`d/2`$ has $`S \ge d`$, as $`\tanh(S/2) \le S/2`$, so a bit is good with chance at least $`d/2`$ by step 1 there. It is bad if $`S \le t`$, which has chance at least $`\upsilon^2/48Ml`$ by step 2 there. A group thus holds in the mean over $`4.16l`$ bad bits and $`277l`$ good ones, and by Chernoff's bound it lacks $`l`$ of a kind with chance under $`e^{-1.2l} + e^{-130l} \le e^{-l}`$.
3. *Good sets.* A good bit has $`S \ge 7d/8 \gt t/2`$, so the guess is the best one, with a bias of at least $`\tanh(7d/16) \ge 0.4d`$. A majority of $`l`$ errs with chance at most $`e^{-2l(0.2d)^2} \le e^{-ld^2/13}`$.
4. *Bad sets.* A bad bit has $`S \le 2t`$, so the log-odds of a set's first bit are at most $`2tl = 1/2`$ in size, a bias under $`1/4`$. The biases of $`k`$ groups multiply. $`\square`$

For fixed $`d`$ and $`\upsilon`$, $`l = \lceil 13k/d^2\rceil`$ gives errors of order $`ke^{-k}`$ beside the advantages, from $`O(k^3)`$ runs. Tables and discrete Gaussians have such a $`g`$, and parties that are bounded only in calls compute $`\ln\lambda`$ itself.

**Theorem 4.** Fix $`O`$ and take a family of protocols in a security parameter, with polynomial time relative to $`O`$. Let $`3\delta \le q`$, let $`\mu`$ be uniform on $`[0, 2\delta)`$, and let $`X`$ leave this range with a negligible chance $`\eta`$. Let all tests in polynomial time have advantages of at most the constants $`\varepsilon_1, \varepsilon_2`$, for all but finitely many parameters. If $`2\varepsilon_1 + \varepsilon_2 \lt 1/2`$, polynomially many runs give a transfer with negligible errors against such tests.<sup>proof</sup>

*Proof.* Send fair bits $`x_0, x_1`$ on two runs. A run is read if $`o \notin [\delta, 2\delta)`$, and $`r_j`$ is 1 if run $`j`$ is read. If $`r_0 \ne r_1`$, let $`C`$ be the read run. Else the receiver says so and draws a fair $`C`$, and the sender shows both bits. The receiver holds $`x_C`$. Put 0 for a value $`X`$ outside the range, which changes the experiment only on an event of chance $`2\eta`$, off which the receiver makes no error. Then each $`X`$ erases one bit $`x^\circ(X)`$ and lets the other be read, so the $`r_j`$ are fair and independent given views and values.

Let $`p`$ and $`p'`$ be the chance of a right guess less that of a wrong one, of $`C`$ by the sender and of $`x_{1-C}`$ by the receiver. If $`\alpha = \pm1`$ is the sender's guess of 0 or 1 on $`r_0 \ne r_1`$, then $`p = \mathbb{E}\alpha(r_0 - \frac12) - \mathbb{E}\alpha(r_1 - \frac12)`$. Each term is a test on one run, less $`\frac12`$, whose mean is 0 on a fresh value, so $`p \le 2\varepsilon_1`$. The case $`r_0 = r_1`$ adds at most $`\frac12`$ to $`p'`$. The case that run $`j`$ alone is erased adds $`\frac14`$ of the mean sign of a guess at $`x^\circ(X_j)`$ from $`V_2`$ and $`X_j + x^\circ\delta`$. On a fresh value the latter is uniform on $`[\delta, 2\delta)`$ and independent of the fair bit $`x^\circ`$, so this mean is at most $`2\varepsilon_2`$, and $`p' \le \frac12 + \varepsilon_2`$.

So there are constants $`\bar p, \bar p'`$ with $`\bar p + \bar p' \lt 1`$ such that, for $`\zeta = (1 - \bar p - \bar p')^4`$ and all large parameters, this is a computational weak transfer with these leaks and the error $`\zeta/3600`$, in the sense of [Wullschleger's thesis, 2007](https://arxiv.org/abs/cs/0608076), Definition 7.2. The definition also shows each guesser whether the receiver errs, a bit that is 0 off the event of chance $`2\eta`$. On ideal weak transfers, the reduction of Theorem 6.2 there at $`k = 6`$ takes at most $`72/\zeta`$ instances and leaves leaks that sum to at most $`2^{-6}`$. It is made of the reductions of Lemmas 6.7 and 6.9, so the error stays under $`72/3600 = 1/50`$, and Lemma 6.17 amplifies the result. Theorem 7.2 carries this to tests in polynomial time. Its proof calls protocol and tests only as boxes, so it holds relative to $`O`$. From the random result, bits $`\beta_0, \beta_1`$ for the sender and $`(C, \beta_C)`$ for the receiver, the receiver sends $`\chi \oplus C`$ and the sender $`m_i \oplus \beta_{i \oplus \chi \oplus C}`$. $`\square`$

**Corollary (small constants).** For $`O`$, protocols and tests as in Theorem 4, a transfer whose three errors are at most $`1/150`$ gives one with negligible errors. So Theorems 1 to 3 serve at constant errors too: Theorem 1 at $`\eta, \varepsilon_i \le 1/600`$, Theorem 2 on Table 1 at $`\bar\varepsilon_i \le 3 \cdot 10^{-4}`$ with $`n = 11`$, and Theorem 3 below a constant that $`d`$ and $`\upsilon`$ fix, about $`10^{-12}`$ at best.<sup>proof</sup>

*Proof.* Count a stop, or an output that is no bit, as 0. On fair inputs this is a weak transfer, and the bit on the receiver's error adds at most $`2\eta`$ to each leak. So its three parameters are at most $`1/50`$, and Lemma 6.17 and Theorem 7.2 apply, and the last step above gives chosen inputs. In Table 1, $`2(5/9)^{11} \lt 0.0032`$. In Theorem 3 take $`k = 5`$, $`l = \lceil 105/d^2\rceil`$ and $`\bar\varepsilon_i \le 1/400n`$. Since $`d + \upsilon \le 1`$, $`n`$ is least near $`d = 2/3`$ and $`\upsilon = 1/3`$, where it is about $`2.5 \cdot 10^9`$. $`\square`$

**A nonce at a deficit.** Let $`\Pi`$ realise, with a negligible error for environments that see the nonce, a box that never misses, whose nonce has $`n`$ coordinates in $`[0, 2\delta)`$ and lacks at most $`\Lambda'`$ of its $`n\log_22\delta`$ bits given the simulator's state. Take a coordinate that a public coin names afterwards. The entropies of the coordinates sum to at least that of the vector, so by the inequalities of Pinsker and Jensen $`\vartheta \le (\Lambda'\ln2/2n)^{1/2}`$ in Lemma 1 (a). For the standard's nonce this is 0.052 at 10 bits, and under $`1/6`$ up to 102 bits, where, at a fixed $`O`$, Theorem 4 applies. A miss of chance $`\gamma`$ adds $`\gamma`$ to $`\vartheta`$, by (b) at $`k = 1`$.

## 4. Hashes alone

Let $`O`$ be a random oracle, whose answers at distinct points are independent, and let the sides make at most $`n_1, n_2 \ge 1`$ calls in a run. Channels between parties are private. Tests are bounded in calls only. Fix $`0 \lt \sigma \lt 1/4`$ and take the advantages over tests with $`Q = 400n_1n_2/\sigma^2`$ calls.

**Theorem 5.**<sup>proof</sup>

- (a) For a product or a square as in Theorem 1, $`2\varepsilon_1 + \varepsilon_2 \ge \frac12 - 2\eta - \sigma`$.
- (b) For a term whose shift has distance $`d`$ and overlap $`\upsilon = 1 - d`$, $`(1 + 5/2\upsilon)\max(\varepsilon_1, \varepsilon_2) \ge d/2 - \sigma`$.
- (c) For $`\mu`$ uniform on $`[0, 2\delta)`$ with $`3\delta \le q`$, if $`X`$ leaves this range with chance $`\eta`$, then $`\varepsilon_1 + \varepsilon_2 \ge \frac14 - 2\eta - \sigma`$.

*Proof.* Let $`\tau`$ list the messages between the two players, which both views hold. If their outputs agree with chance $`\rho \gt \sigma`$, a deterministic listener $`\mathsf{E}`$ reads $`\tau`$, stops at $`Q`$ calls on any input, and finds the output of the player that we name with chance $`\rho - \sigma`$ or more ([Barak and Mahmoody, 2009](https://arxiv.org/abs/0801.3669), Theorem 3.1 of the full version). Each test below calls $`\mathsf{E}`$ once.

(a) Run Theorem 1 on fair $`m_0, m_1, \chi`$, let the receiver then announce $`\chi`$, and let both output $`m_\chi`$. With $`\tau`$ cut before the announcement, put $`p_1 = \Pr[\mathsf{E}(\tau, \chi) = m_\chi] \ge 1 - \eta - \sigma`$ and $`p_2 = \Pr[\mathsf{E}(\tau, 1 - \chi) = m_{1-\chi}]`$. (For $`\eta \ge 1/4`$ there is nothing to prove.) Both are means of tests of side 1, and on a fresh value $`\chi`$ is independent of $`(\tau, m_0, m_1)`$, so the two agree. Hence $`p_1 \le p_2 + 2\varepsilon_1`$. With $`v`$ replaced as in Theorem 1, $`p_2`$ is the mean of a test of side 2, and on a fresh value $`m_{1-\chi}`$ is independent of $`(\tau, \chi)`$. So $`p_2 \le \frac12 + \varepsilon_2 + \eta`$.

(b) Send a fair bit $`x`$ on one run. The sender outputs $`x`$, and the receiver its best guess from $`o`$, which is right with chance at least $`\frac12 + \frac d2 - \varepsilon_0`$. We may take $`\varepsilon_0 \lt d/2`$. Let $`s = \Pr[\mathsf{E}(\tau) = x]`$, $`\nu = \min(\mu_0, \mu_1)`$, $`B = \nu(o)/\mu_x(o)`$ (0 off the support) and $`I = 1`$ if $`\mathsf{E}(\tau) = x`$, else 0. On a fresh value $`B`$ has mean $`\upsilon`$ given $`(V_1, x)`$, which fix $`I`$, and $`I(B - \upsilon)`$ lies in an interval of length 1. So $`\upsilon s \le \mathbb{E}IB + \varepsilon_1`$. Side 2 forms the last message as $`o - y_2`$. On a fresh value the mean of $`B(I - \frac12)`$ given $`V_2`$ is $`\frac12\sum_o\nu(o)\sum_x(I - \frac12) = 0`$, since one $`x`$ of two matches $`\mathsf{E}`$. So $`\mathbb{E}IB \le \frac12\mathbb{E}B + \varepsilon_2 \le \frac12(\upsilon + \varepsilon_0) + \varepsilon_2`$. Join these to $`s \ge \frac12 + \frac d2 - \varepsilon_0 - \sigma`$.

(c) As in (b), with a coin for a guess on an erased bit and $`x^\circ`$ as in Theorem 4. Off the event of chance $`\eta`$ the bit is read with chance $`\frac12`$, so $`s \ge \frac34 - \eta - \sigma`$. Let $`P`$ be the chance that $`\mathsf{E}`$ finds $`x^\circ(X)`$ when this bit is sent. On a fresh value $`x^\circ`$ is fair and independent of $`V_1`$, so $`s \le P + \varepsilon_1`$. For side 2 it is independent of $`V_2`$ and $`o`$, so $`P \le \frac12 + \varepsilon_2 + \eta`$. $`\square`$

**Corollary (helpers).** On a random oracle, private channels and uniform keys, a batch among at most $`2T - 2`$ parties that gives shares of a product, right but for a chance $`\eta \le 2^{-10}`$, has a passive coalition of at most $`T - 1`$ parties with the coordinator that tells the factors from fresh ones with an advantage over 0.149, in $`160{,}000n_1n_2`$ calls. This is under $`2^{98}`$ calls if each side makes $`2^{40}`$. No such batch realises a box that never misses for the standard's nonce at a deficit of up to 57 bits with $`\varepsilon, \eta \le 8 \cdot 10^{-5}`$ against $`4 \cdot 10^8n_1n_2`$ calls.<sup>proof</sup> [Helped Moulin](../../ideas/test-hidden/moulin-helped.md) prepares on $`2T - 1`$ parties, so the count is met.

*Proof.* Take $`\sigma = 1/20`$ in (a). For the nonce, $`2(57\ln2/2560)^{1/2} \lt 0.2485`$, so at $`\sigma = 10^{-3}`$ Lemma 1 (a), with $`\theta = 0`$, and (c) give $`4\varepsilon + 2\eta \gt 0.0005`$. $`\square`$

## 5. Private messages in public

**Lemma 6.** Take a protocol with a fixed schedule and messages of fixed lengths on private channels, in which any set of parties may share fresh uniform strings. Send each message in public, under a fresh pad that its sender and receivers share. Then lengths and shares stay, and each value of the old run has the same entropy given the view of each coalition.<sup>proof</sup>

*Proof.* Let $`\omega`$ hold the key, coins and strings of the old run, which fix its messages $`M_i`$. The public strings $`C_i = M_i \oplus P_i`$ are uniform and independent of $`\omega`$. A coalition's new view holds its old view, all $`C_i`$, and the pads of the messages that it sent or received, which are $`C_i \oplus M_i`$ with $`M_i`$ in the old view. So it is equivalent to the old view beside $`(C_i)`$. $`\square`$

Each public string is a function of what its sender knows and of earlier public strings. So [Theorem 10](joint-seeds.md#1-helpers-with-free-shared-seeds), which is proved for public messages, holds on private channels.

## 6. Limits

- Theorems 1 to 4 put no bound on bytes. They leave room for an engine that uses the structure of MLWE, which [gives transfers](joint.md#what-can-make-the-calls) itself.
- A dealt set-up is not part of the model. If the parties are passive, a random oracle stretches a few dealt transfers to polynomially many ([Ishai et al., 2003](https://www.iacr.org/archive/crypto2003/27290145/27290145.pdf), section 3), so a few dealt transfers are enough to escape the results.
- Theorem 4 and its corollary are asymptotic and are stated for uniform tests at a fixed $`O`$. For that reason they do not apply to a simulation that programs a random oracle.
- In Theorem 5 only the calls of a test are bounded, and its running time is not. An oracle that has an inverse, as an ideal cipher does, is not covered by the theorem of Barak and Mahmoody behind Theorem 5. [The file on box proofs](engine-black-box.md#2-the-theorem) adds a KEM and signatures to the random oracle, and [such oracles too](engine-black-box.md#5-reach-and-limits). It bars proofs with negligible error that use them as black boxes, and does so without counting calls.
- At some point while it is hidden, the value must be held in additive shares. For a nonce that point is before its commitment opens, and for a key it is before $`\mathbf{t}`$ opens.
- The corruptions are static and passive, which is all a lower bound needs. Classical messages and calls are a limit of Theorem 5 and its corollary, and [quantum messages](joint.md#what-can-make-the-calls) escape them. The theorem of Barak and Mahmoody counts classical calls, so Theorem 5 does not cover parties that send classical messages and call $`O`$ in superposition. For key agreement among such players, [Austrin et al., 2022](https://eprint.iacr.org/2022/218) give a listener with quadratically many classical calls if one player is classical (Theorem 1.1), and with polynomially many under a conjecture if both are quantum (Theorem 1.3). Both results need outputs that always agree, and the players in the proof of Theorem 5 may disagree.

How much the constants of Theorem 4, its corollary and Theorem 5 can be raised is an open problem. Theorem 6.4 of Wullschleger's thesis, proved there with the aid of a computer calculation, amplifies a weak transfer for which the sum of the two leaks and twice the error is bounded by 0.24. It raises $`1/150`$ to 0.03, since three errors of 0.03 bound each leak by 0.09.

In Theorem 4 and its corollary, the amplification of a weak transfer into a full one comes from Jürg Wullschleger's thesis (2007). The thesis credits weak transfers, and the bound without error that its Theorem 6.2 recovers, to Damgård, Kilian and Salvail (1999), and its Theorem 7.2 rests on Holenstein's uniform hard-core lemma. Theorem 2 is a transfer from erasures, which the thesis credits to [Crépeau, 1987](https://doi.org/10.1007/3-540-48184-2_30) for Rabin's transfer and to [Crépeau and Kilian](../../references.md#ck88) for an erasure channel. The listener that finds the players' common output in Theorem 5 is that of Boaz Barak and Mohammad Mahmoody (2009), who bring the $`\tilde{O}(n^6)`$ calls of [Impagliazzo and Rudich](../../references.md#ir89) down to $`O(n^2)`$. Ishai et al. (2003) gave the extension of a few dealt transfers that the limits use. For Theorem 1, the messages are those of [Proposition 6](joint.md#what-can-make-the-calls).
