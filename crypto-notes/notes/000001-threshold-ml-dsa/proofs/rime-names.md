# Rime: naming cheaters in the open form

This file holds the proofs of what an honest coordinator learns from a failed session of the open form ([specification](../specs/rime-variants.md#6-the-open-form), section 6). Section 2 of the file also bounds two costs that enter Theorem V6 on forgery ([proofs of the variants](rime-variants.md#6-the-open-form-unforgeability), section 6). Notation and lemmas are taken from that section and from [the main proof](rime.md).

## 1. Model and theorem

A cheater has four moves in an attempt. It can send a wrong response, claim a false excuse, commit to a nonce that does not come from its seed, or abstain. The first needs a short kernel vector, the second a hash preimage, and the third must escape four audits. Abstentions are counted, and an honest signer abstains about once in 15 sessions. So a session that fails under attack names a cheater except at a small rate, and an honest party is convicted only with negligible probability.

**Model.** The coordinator is honest and follows the specification. Its channels authenticate each message, and each carries the replies of one signer alone. Frames tie each reply to the key, the step and the request. The adversary reads all channels, orders the messages and answers last. It is classical, and the corrupt set $`C`$ is fixed at the start, with $`f \le \min(N - T, T - 1)`$, so each piece has an honest holder. In this file $`F`$ is also a random oracle, independent of SHAKE256, and $`Q_h`$ counts its queries too. A PRF assumption would say nothing here, since corrupt signers know the keys of their own nonces.

A *batch* is the $`T`$ commitments that the coordinator asks from one set $`S`$, counted when it draws the salts. The coordinator holds the handles of $`S`$ before it draws the salts, keeps one batch open at a time and discards none. It draws aud once all commitments and the message are in. A party is *named* if it is convicted or suspected. A batch is *fair* if each honest signer approves it, keeps its states and replies in time, with a value or with an abort at Spread or at a failed draw. A fair batch that ends with no signature is *unnamed* if it names no corrupt party. It is *mixed* if it is unnamed or names an honest party.

**Two measured rates.** Let $`\Sigma_S`$ be the sum of the nonce covariances of the $`T`$ ranks. Draw $`T`$ uniform images $`\mathbf{w}_i`$, open their sum, and run Steer on fresh hash values. For a pick $`c`$ draw $`\bar{\mathbf{z}}`$ with weight $`\varphi_{\Sigma_S}`$ on the coset of $`\sum \mathbf{w}_i + c\mathbf{t}`$. Then $`p_c`$ is the chance of a pick at which Combine gives a signature. The rate $`p_S`$ bounds the chance that Spread fails on the responses of an honest signer, whatever the other signers send. Both rates are properties of the key. We take the values of Table 1 and $`p_S = 2^{-13.1}`$, and let $`\varepsilon_{\rm key}`$ be the chance that the key's rates are worse. The rate $`p_c`$ follows the public norm of $`\mathbf{t}_0`$, and falls by 0.003 to 0.008 for each standard deviation of its square. The values of Table 1 are measured on keys 7.3 deviations above the mean, so we estimate $`\varepsilon_{\rm key}`$ near $`Q_g 2^{-41}`$, with a Chernoff bound of $`2^{-37}`$ on the tail of the norm.<sup>[measured](../code/calc/rime/long_keys.py)</sup> These tails are those of a uniform $`\mathbf{t}`$, which the key has under MLWE. That the rates depend on the key through this norm alone is measured and not proved. The coordinator can test the norm with 1,536 squarings.

**Theorem V7.** Put $`\varepsilon_b = \varepsilon_{\rm once} + (K' + 2) Q_h^2 2^{-511} + Q_g (\mathsf{Adv}_{\rm MSIS} + Q_h 2^{-256})`$, and, with $`\varepsilon_1'`$ as in Theorem V6, put for $`n_b`$ batches

```math
\varepsilon_c = \varepsilon_b + \varepsilon_{\rm key} + \varepsilon_1' + Q_h Q_{\rm run} 2^{-255} + Q_g \big( \varepsilon_A + 2^{-71} + Q_h 2^{-255} \big) + n_b Q_h 2^{-252} .
```

- (a) *No framing.* No honest party is convicted, except with probability $`Q_{\rm off}^2 2^{-385} + Q_h^2 2^{-512}`$. This holds for any $`f`$ and needs neither rate.
- (b) *Faithfulness.* Outside $`\varepsilon_b`$, take a fair batch in which no honest signer aborts, with $`x`$ corrupt signers, and let $`m_0`$ be the most abstentions of an honest signer. If it is unnamed, the audits met no malformed attempt and it has at most $`x(m_0 - 1)^+`$ good attempts. If it is mixed, the same holds with $`x m_0`$. Section 4 defines malformed and good attempts.
- (c) *Rate.* Among the first $`n_b`$ batches at most $`n_b p_{\rm un} + 3.8\sqrt{n_b}`$ are unnamed and at most $`n_b p_{\rm mix} + 3.8\sqrt{n_b}`$ are mixed, except with probability $`\varepsilon_c + 2^{-40}`$. Lemma N7 defines the two rates, and Table 1 gives their values.
- (d) *Honest play.* If all signers are honest, a signer is a suspect in a fair batch with probability at most $`2^{-10.8}`$, outside $`\varepsilon_c`$.
- (e) *Progress.* Let $`T`$ honest parties approve, keep their states and their channels, and reply before the coordinator's timer. Outside $`\varepsilon_c`$, a message takes at most $`((1 - p_{\rm mix})^{-(N-T+1)} - 1)/p_{\rm mix}`$ batches on average. It takes more than $`y(N-T+1)`$ with probability at most $`(1 - (1 - p_{\rm mix})^{N-T+1})^y`$.<sup>proof</sup>

**Table 1.** The rates. The values of $`p_c`$ are [measured](../code/calc/rime/long_keys.py) on keys with $`\lVert \mathbf{t}_0 \rVert^2 = 1536 \cdot 6{,}524{,}094`$, less 0.001 to 0.003 for noise and for the spread between keys. A key of mean norm has 0.02 to 0.06 more. The rest is [computed](../code/calc/rime/open_names.py) from them and rounded up. [ROAST](https://eprint.iacr.org/2022/550) ends surely within $`N - T + 1`$ sessions.

| $`T`$ of $`N`$ | 2 of 3 | 2 of 4 | 2 of 5 | 3 of 4 | 3 of 5 | 4 of 5 |
|-|-|-|-|-|-|-|
| $`p_c`$ | 0.932 | 0.925 | 0.929 | 0.860 | 0.826 | 0.762 |
| $`p_c - p_{\rm raw}`$, at most | 0.017 | 0.022 | 0.024 | 0.028 | 0.052 | 0.040 |
| $`\log_2 p_{\rm un}`$ | −6.5 | −6.3 | −6.4 | −6.0 | −4.9 | −5.2 |
| $`\log_2 p_{\rm mix}`$ | −6.2 | −6.0 | −6.1 | −5.5 | −4.2 | −4.6 |
| $`\log_2`$ of the bound in (d) | −11.2 | −11.0 | −11.2 | −11.0 | −11.0 | −10.9 |
| mean batches in (e) | 2.05 | 3.10 | 4.15 | 2.07 | 3.34 | 2.13 |

If $`p_c`$ is lower by 0.025, the rates rise by 0.25 bit or less. At $`N = T`$ the model allows only $`f = 0`$. Honest batches then fail at $`2^{-8.1}`$ to $`2^{-7.2}`$, for $`p_c`$ = 0.944, 0.896, 0.842 and 0.781 at $`T`$ = 2 to 5, and the bound in (d) is $`2^{-10.8}`$ or less.

## 2. The cost of outcomes and responses

Take $`d_0 = 2^{-55}`$ in $`\epsilon_{\rm clip}`$, $`\epsilon_{\rm flag}`$ and $`\Gamma_{\rm rel}`$ of the main proof. Put $`\tilde{\nu}^2 = \bar{\nu}^2 - \nu^2`$ and $`Z' = 2^{32} Z \ge 2^{64.5}`$. The blur of an attempt is $`2^{12} x_1 + x_2`$ for exact discrete Gaussians of variances $`2^{32} - 16`$ and $`2^{28}`$, read in units of $`2^{28}`$.

**Lemma N1 (the integer rule).** The means $`\mathbb{E}(p_F - \Xi)^+`$ and $`\mathbb{E}(p_F\Xi - 1)^+`$ of Lemma O1, and the rate of abstentions of Lemma O2, move by less than $`2^{-59.8}`$ when the integer rule replaces the real one. The chance to respond stays at most $`\min(1, \alpha)`$.

*Proof.* Exp is low by less than $`2^{-88}`$ and never high, as in Appendix C of the main proof, with 80 factors of 96 bits. A test $`n(u' + 1) \le W`$ on a uniform 64-bit $`u'`$ holds with chance $`\min(1, W/2^{64}n)`$ less at most $`2^{-64}`$. The exponent of $`a'`$ differs from its real value by at most $`(1 + \lvert \mathsf{g} \rvert)/Z'`$, and $`x \mapsto (p_F - e^x)^+`$ has slope at most $`p_F`$. These roundings cost under $`2^{-63}`$. By Poisson summation over the grid $`2^{12}\mathbb{Z}`$, the blur is within $`\exp(2^{-452})`$ of the discrete Gaussian of variance $`2^{56}`$. Each of the three means is a sum of $`\mathsf{v}(x) = \varphi_1(x)(p_F - e^{x_0 - \tilde{\nu} x})^+`$ over a shifted grid of step $`2^{-28}`$, where the second mean takes this form after the tilt of Lemma O1. By the Euler–Maclaurin formula, sum and integral differ by at most $`2^{-56}/12`$ times the total variation of $`\mathsf{v}'`$, which is at most $`p_F(0.968 + 2.4\tilde{\nu})`$. For the upper bound, each of $`x_1`$ and $`x_2`$ has a moment generating function below the normal one, $`r`$ is rounded down and the exponent is rounded up, so the mean of $`a'/2^{96}`$ is at most $`\alpha`$. ∎

So Lemma O1 holds, with a shortfall of at most $`2^{-55.3}`$, and the rate of abstentions is within $`\epsilon_{\rm abs} = 2^{-59}`$ of $`p_A`$ on each coset.<sup>[computed](../code/calc/rime/open_names.py)</sup>

**Lemma N2 (costs).** Under the premises of Lemma O2 put $`p_E = 1 - 1/M - p_A`$, $`\epsilon_E = \epsilon_{\rm flag}/M + \epsilon_{\rm abs}`$ and $`\epsilon_{\max} = \max(\epsilon_{\rm flag}, \epsilon_{\rm abs}/p_A, \epsilon_E/p_E)`$. The outcome and the response cost at most

```math
\Gamma_{\rm out} = \tfrac{a^2}{2}\, e^{a\epsilon_{\max}} \Big( \frac{\epsilon_{\rm flag}^2}{M} + \frac{\epsilon_{\rm abs}^2}{p_A} + \frac{\epsilon_E^2}{p_E} \Big), \qquad \Gamma_{\rm rel}' = \Gamma_{\rm rel} + e^{2a\epsilon_{\rm clip}}\, a^2 d_0\, \epsilon_{\rm clip} .
```

With all terms at $`\nu_{\max}`$, Lemma 10 holds for

```math
\Lambda = (1 + 2^{-74})^8\, Q_a \max_{\rm rank} \Big[ e^{256\Gamma_{\rm rel}' + 2a\epsilon_{\rm clip}} \big( \bar{G} + 3a^2d_0^2 + a^2 d_0 \epsilon_{\rm clip} \big) + \Gamma_{\rm out} + a(e_{\rm s} - 1) \Big].
```

*Proof.* *Outcome.* The real rates differ from $`1/M`$, $`p_A`$ and $`p_E`$ by at most $`\epsilon_{\rm flag}/M`$ (Lemma 8(b), which reads Lemma O1 alone), $`\epsilon_{\rm abs}`$ and their sum. For the ratio $`X`$, $`\mathbb{E}_{\mathcal{Q}} X^a = 1 + \mathbb{E}_{\mathcal{Q}} \Psi(X)`$ with $`\Psi(X) = X^a - 1 - a(X - 1) \le \frac{a^2}{2} e^{a\lvert X - 1 \rvert}(X - 1)^2`$. Sum over the three outcomes.

*Response.* Lemma 8(c) uses that the test accepts surely where $`\theta \ge 0`$. In the open form the ratio $`\pi/\alpha`$ only lies in $`[e^{-\theta} - d_0, e^{-\theta}]`$ there. As $`\lvert \Psi'(u) \rvert \le a^2(1 - u)`$ on $`[0, 1]`$ and $`1 - e^{-\theta} \le \theta`$, the term $`\Psi(\pi/\alpha)`$ grows by at most $`a^2 d_0(\theta^+ + d_0)`$. Its mean is at most $`a^2 d_0 \epsilon_{\rm clip}`$, by the claim in the proof of Lemma 8. The bound on the lost mass is unchanged.

*Sum.* One hidden state serves a session. Charge $`\Gamma_{\rm rel}'`$ at each accepted attempt, which has chance $`1/M`$ under the ideal process, on fresh challenges. This is the proof of Lemma 10 with $`h = 1`$. ∎

On the ten rows $`\epsilon_{\rm clip} \le 2^{-49.7}`$, $`\Gamma_{\rm out} \le 2^{-75.2}`$ and $`\Lambda \le 1598`$ at $`a = 4096`$, so $`e^{\Lambda/a} \lt 2^{0.57}`$.<sup>[computed](../code/calc/rime/open_names.py)</sup>

## 3. Honest responses and the tests

An *ideal* response of a signer has the weight $`\varphi_\Sigma(\bar{\mathbf{z}})`$ on the coset of $`\mathbf{w} + c\mathbf{t}^{(i)}`$. Its residue is $`\mathrm{res} = \mathbf{w}_{\rm lo} - \mathbf{z}'`$, where $`\mathbf{w}_{\rm lo} = (\mathbf{w} \bmod 2^{13}) - 2^{12}`$. Let $`\mathsf{Q}`$ be the upper tail of a standard normal.

**Lemma N3 (Short).** Let $`\mathbf{A}`$ be good. On each coset an ideal response fails Short with probability at most

```math
p_{\rm sh} = 5632\, e_{\rm s} \min_{x} \frac{\mathsf{Q}\big(5.75\sqrt{1 - \zeta} - x\sqrt{\zeta}\big)}{1 - \mathsf{Q}(x)} \le 2^{-13.9} .
```

So an honest signer abstains at an attempt with probability at most $`p_A^+ = p_A + \epsilon_{\rm abs} + e_{\rm s}p_{\rm sh}/M`$, for each $`\mathbf{w}`$ and pick, and $`K p_A^+ \lt 0.068`$.

*Proof.* As $`1058/32 = 529/16 = 5.75^2`$ and $`\lvert \mathbf{w}_{\rm lo} \rvert \le 2^{12}`$, a failure needs one of 2,816 coordinates beyond 5.75 deviations, on one of two sides. Split a standard normal $`y`$ into parts $`y'`$ and $`y - y'`$ of variances $`1 - \zeta`$ and $`\zeta`$. Given $`y \gt 5.75`$, the part $`y'`$ exceeds $`y_0 = 5.75(1 - \zeta) - x\sqrt{\zeta(1 - \zeta)}`$ with probability at least $`1 - \mathsf{Q}(x)`$. So $`\varphi_1(y) 1_{y \gt 5.75}`$ lies below the mixture over $`y' \gt y_0`$ of normals of variance $`\zeta`$, divided by $`1 - \mathsf{Q}(x)`$. Lemma 3(a) sums each of them over the coset, as in the claim of Lemma 8. A real response has at most $`1/M`$ times the ideal weight. ∎

**Lemma N4 (honest pieces).** Let $`N \gt T`$. For a sum $`\mathbf{x}`$ of $`n_x`$ pieces and a covariance $`(32V', V')`$ put $`l_1 = n_x \mathit{vp1}/(2^{13} V')`$, $`l_2 = n_x \mathit{vp2}/(2^8 V')`$ and

```math
\nu_H^2 = 49(1280\, l_1 + 1536\, l_2) + 16\sqrt{(49^2 + 64^2)(1280\, l_1^2 + 1536\, l_2^2)} + 128\,(49 + 64\sqrt{255}) \max(l_1, l_2).
```

Consider, for each $`S`$, each share in its own covariance and each sum of shares in $`\Sigma_S`$. Except with probability $`2^{-71}`$ for a run, and the hash terms of $`\varepsilon_c`$, the chance is at most $`2^{-12}`$ that a uniform $`c`$ passes the filter and that $`c`$ times one of these vectors is longer than its $`\nu_H`$.

*Proof.* Define each piece by the seed of its least honest holder. That seed was drawn by the holder, or it opens a digest of round 1 (V6). Outside a late preimage it lies in the log before sid is drawn. So the inputs under piece/key are new, and the pieces are outputs of Sample on independent uniform strings, whoever chose the seeds. On exact samples each coefficient is subgaussian with the parameter of its variance. For a fixed $`c`$ the squared length is a quadratic form with eigenvalues $`\lvert c(\mathsf{z}) \rvert^2 l_1`$ and $`\lvert c(\mathsf{z}) \rvert^2 l_2`$ over the 256 roots $`\mathsf{z}`$. For $`c`$ that passes the filter, $`\lvert c \rvert^2`$ has mean 49 and maximum at most $`49 + 64\sqrt{255}`$, and $`\lvert c \rvert^4`$ has mean at most $`49^2 + 64^2`$. The tail bound of [Hsu, Kakade and Zhang](https://arxiv.org/abs/1110.2842) (Theorem 1) gives $`e^{-64}`$ for each vector. There are fewer than $`2^9`$ vectors, so Markov's inequality gives $`2^{21}e^{-64} \lt 2^{-71.3}`$, and the Rényi step of Lemma 4 carries this to Sample. ∎

This is the one place in this file where the digests of deals are used. A corrupt dealer can end a run, but it cannot shape a piece that an honest party holds.

**Lemma N5 (Spread, given the challenges).** Let an honest signer respond to $`n_r`$ attempts with challenges $`c_1, \dots, c_{n_r}`$, and put $`\upsilon_y = \sum_j \lvert c_j(\mathsf{z}_y) \rvert^2/(49 n_r)`$ at the 128 pairs of roots. For $`0 \lt \mathsf{k}, \mathsf{k}' \lt 1/(2\max\upsilon_y)`$, Spread fails with probability at most

```math
1.01 \Big( e^{-1536\mathsf{k}} \prod_y (1 - 2\mathsf{k}\upsilon_y)^{-5} + e^{-1843.2\mathsf{k}' + \mathsf{k}' o/(1 - 2\mathsf{k}'\max\upsilon_y)} \prod_y (1 - 2\mathsf{k}'\upsilon_y)^{-6} \Big) + 2^{-26},
```

where $`o = \lVert \mathbf{o} \rVert^2/(49 n_r (V + 5592406))`$ and $`\lVert \mathbf{o} \rVert \le 3 \cdot 7 \cdot 2^{12} + \frac{\sqrt{6}}{2}\sum_j \lVert c_j \cdot (1 + X + \dots + X^{255}) \rVert`$.

*Proof.* Condition on the cells, the challenges and the set of attempts with a response. The responses are then independent. A challenge reads $`\mathbf{w}`$ through its cell alone. Sum $`e^{\langle \mathbf{g}, (\mathbf{z}, \mathrm{res}) \rangle}`$ against the ideal weight over the cosets of a cell. Lemma 3(a) gives the normal moment of $`\bar{\mathbf{z}}`$ times the moment of a uniform $`\mathbf{w}_{\rm lo}`$. The real weight is at most the ideal one, and its total is smaller by at most $`e_{\rm s}/((1 - \epsilon_{\rm clip})(1 - p_{\rm sh}))`$, whose power $`n_r \le K`$ is below 1.01. A coordinate of $`\mathbf{w}_{\rm lo}`$ is uniform on $`[-4096, 4095]`$, so it has mean $`-1/2`$ and, centred, a moment below that of a normal of variance $`(2^{26} - 1)/12`$. In the top cell, which holds one value, it is $`-4096`$. Four or more top cells, or a residue that wraps mod $`q`$, have probability under $`2^{-26}`$, and three top cells give the bound on the offset $`\mathbf{o}`$. Now write $`e^{\mathsf{k}\lVert \cdot \rVert^2}`$ as a normal mean of linear moments, diagonalise at the roots, and apply Markov's inequality. The thresholds are $`75264/49 = 1536`$ and $`90317/49 \gt 1843.2`$. ∎

The rate $`p_S`$ is at most the mean of this bound over the picks of Steer. That mean is measured: $`2^{-13.4}`$ to $`2^{-13.7}`$ at $`T = 2`$ and $`2^{-14.6}`$ to $`2^{-15.8}`$ above, with $`2^{-13.2}`$ at the worst of eight keys. A saddle-point estimate puts the rate itself near $`2^{-17}`$ or lower.<sup>[measured](../code/calc/rime/open_rates.py)</sup> Other signers have little hold on the picks. As $`1023 \cdot 2^{13} = q - 1`$, their cells shift a uniform cell cyclically and move the opened sum by at most $`T`$ in a coefficient. With all other cells fixed at 0 or at 1,023 the mean moved by 0.1 bit or less. On keys with a long $`\mathbf{t}_0`$ the means are the same, and they vary between keys by no more than the noise of the measurement.<sup>[measured](../code/calc/rime/long_keys.py)</sup> We take $`p_S`$ as a premise, since we have no proof for the picks' distribution.

## 4. Proofs of (a) and (b)

*Proof of (a).* A handle repeats only if fresh bytes repeat, a hash collides or $`F`$ gives equal seeds at two labels, which for a random oracle is a collision on more than 64 bytes. The steps under a handle come in one order, each once (V11). If the coordinator gets a value for each of its requests, these values come from one state, which holds its hd, salt, $`S`$, aud, list of digests, sum and message. Outside a collision behind gid both sides hold the same public data, so they compute one tk, one ssid, one set of audits and one list of picks. Each test of the judge is then an identity on values that the signer computed, or the correctness of ML-DSA-87, or a bound that the signer tested first on the same integers. An excuse comes only from a coin of Phi or more. ∎

Lean proves (a) on typed oracles for keys that the adversary picks, and leaves the collision of $`F`$ as a term.<sup>[Lean](../lean/Rime/Main.lean "Rime.noFraming")</sup>

**Reference values.** For a corrupt signer $`l`$, read from the log the list under its handle and the seeds under the digests of the list when its salt is drawn, and the pad seed under cm when aud is drawn. Its *reference share* sums the pieces of Lemma N4. It is *well formed* at attempt $`j`$ if its seed gives a nonce, by Nonce, whose top bits are part $`j`$ of sw less pad. It is *forced* at $`j`$ if the digest of its coin has no preimage or the coin is below Phi. An attempt is *malformed* if some corrupt signer is not well formed there. A live attempt is *good* if it has a pick, each corrupt signer is well formed and forced, each honest signer responds, and the responses from the reference nonces and shares are Short and combine with the honest ones.

*Proof of (b).* Outside $`\varepsilon_{\rm once}`$ each honest party passed Load on the data of gid, so each piece has an honest holder whose copy has the listed image. Exclude collisions, and preimages of handles, digests and cm that come after the reading. Each batch costs the coordinator a query for each list, so there are at most $`(2K' + 2)Q_h`$ such strings. A solver for MSIS guesses the run, embeds $`\mathbf{A}`$ as in Theorem 2 and holds all honest secrets. Two honest copies of a piece that differ give it a short kernel vector. So reference shares have the images $`\mathbf{t}^{(l)}`$ and sum to the key.

Let no honest signer abort. If a step has a conviction, a silence or an abort, it names a corrupt party and no honest one, by (a) and fairness, and the batch is not mixed. An audit that meets a malformed attempt makes Reveal such a step. Else all values pass the judge, and the opened sums are true, since no value of sw less pad reaches 1,024. At a good attempt a corrupt signer cannot excuse. A Short response other than the reference one gives the nonzero kernel vector $`(\mathbf{z} - \mathbf{z}_{\rm ref}, \mathrm{res}_{\rm ref} - \mathrm{res})`$, of norm at most $`2\lfloor\sqrt{1058V}\rfloor \le 1{,}046{,}942`$. If all respond, Combine signs. So each good attempt has a corrupt abstention. In an unnamed batch each corrupt signer has fewer abstentions than $`m_0`$, or none. In a mixed batch it has at most $`m_0`$. ∎

## 5. Proof of (c)

The reference responses of corrupt signers have passed no rejection test, so they are centred on $`c`$ times their shares. The next lemma bounds what this shift costs. Take a set $`S`$ with corrupt ranks $`\mathcal{F}`$, $`x = \lvert \mathcal{F} \rvert`$. Given the corrupt reference nonces of attempt $`j`$, let $`\varpi_j`$ be the chance that $`j`$ has a pick, and that ideal honest responses and the corrupt reference responses are Short and combine.

**Lemma N6 (well-formed attempts).** Let $`\mathbf{A}`$ be good, the table balanced and the key as in Lemma N4, with $`\nu_{\mathcal{F}}`$ the bound for the sum of the corrupt shares and $`\nu_l`$ that for the share of $`l`$. On exact samples the $`\varpi_j`$ are independent, with mean at least

```math
p_{\rm raw} = p_c - \sqrt{(1 - p_c)\big(e_{\rm s}^2 e^{\nu_{\mathcal{F}}^2} - 1\big)} - 2^{-9} - \sum_{i \notin \mathcal{F}} p_{{\rm sh}, i} - \sum_{l \in \mathcal{F}} \min_{o \ge 2}\, e^{(o-1)\nu_l^2/2}\, p_{{\rm sh}, l}^{\,1 - 1/o} - 2^{-37} .
```

For $`x = 0`$ the second and third terms drop.

*Proof.* Images are within $`e_{\rm s}`$ of uniform. Lemma 3(b) holds for unequal covariances, since each conditional covariance is at least half of the least one and so above $`\zeta\Sigma`$. So the sum of the responses has the distribution that defines $`p_c`$, with its centre moved by $`c`$ times the corrupt shares. The chance that one of eight fresh challenges passes the filter and gives a long product in Lemma N4 is at most $`2^{-9}`$. Otherwise the $`\chi^2`$ divergence of the moved from the centred distribution on the coset is at most $`e_{\rm s}^2 e^{\nu_{\mathcal{F}}^2} - 1`$, by Lemma 3(a). The Cauchy–Schwarz inequality bounds the added chance of failure by the root of this times the chance itself, and Jensen's inequality averages over attempts. Hölder's inequality gives the last sum. The term $`2^{-37}`$ holds all factors $`e_{\rm s}`$ and $`1 + 2^{-74}`$. ∎

The drop from $`p_c`$ to $`p_{\rm raw}`$ is 0.017 to 0.052 (Table 1). It is a loose bound: the measured drop is below $`10^{-4}`$.<sup>[measured](../code/calc/rime/open_rates.py)</sup>

**Lemma N7 (one batch).** Put $`p_G = \prod_{l \in \mathcal{F}} p_{F,l} \prod_{i \notin \mathcal{F}} M_i^{-1}`$. Let $`m_0`$ and $`m_\Sigma`$ be the largest and the sum of independent binomials $`\mathrm{Bin}(K, p_{A,i}^+)`$ over the honest signers. For $`\mathit{cap}(m) = x(m - 1)^+`$ or $`xm`$ let $`\mathsf{P}_y = \Pr[\mathrm{Bin}((y - m_\Sigma)^+, p_G) \le \mathit{cap}(m_0)]`$ and

```math
p_{\rm cap} = (1 + 2^{-22})\; \mathbb{E}_{y \gets \mathrm{Bin}(K', p_{\rm raw} - 2^{-37})}\; \max_{y' \le y}\; \sum_{o = 0}^{4} \frac{\binom{y'}{o}\binom{K' - y}{4 - o}}{\binom{K'}{4}}\, \mathsf{P}_{y' - o} .
```

Given all that happened before the salts, and outside $`\varepsilon_c`$, a batch is unnamed or mixed with probability at most $`p_{\rm cap} + (T - x)(p_S + 2^{-20})`$ at the first or second cap. For $`x = 0`$ take $`y' = y`$. The rates $`p_{\rm un}`$ and $`p_{\rm mix}`$ are the largest values over $`\mathcal{F}`$.

*Proof.* Abort at the events of (b), which cost $`\varepsilon_b`$. Abort at a query to $`F`$ under the key $`\kappa_i`$ of an honest party, at a late preimage of the digest of a deal and at an early query on sid, which cost $`Q_h Q_{\rm run} 2^{-255}`$ together. Abort if a numbered view has a matrix seed that was queried early, a matrix that is not good or a key outside Lemma N4, at $`Q_g(\varepsilon_A + 2^{-71} + Q_h 2^{-255})`$. Abort at a query that meets an unsent seed, at $`\varepsilon_1'`$, and if the key's rates are worse than taken, at $`\varepsilon_{\rm key}`$. No other hop is made, and all pieces stay known.

1. *Corrupt nonces.* The salt is new, so tk and the strings under nonce are new. Each pair of key and label is uniform, whatever the seed gave, and $`F`$ is new there. So the reference nonces are outputs of Sample on uniform strings.
2. *The malformed set.* Until Reveal an honest sd and the honest seeds are outputs of $`F`$ under a key that nobody else has queried, so cm, sw and list are uniform strings. So the malformed set $`I`$ is a function of the corrupt nonces and of values that are independent of all that follows, and it is fixed when aud is drawn.
3. *Audits, coins, challenges.* The audits are a uniform set within $`1 + 2^{-22}`$. As ssid hashes aud, the strings under excuse are new, so corrupt signers are forced independently, with chance $`p_F`$ or more. An honest image is within $`e_{\rm s}`$ of uniform, so the challenge inputs are new (Lemma 6, with the constant of change 3 in the proof of Theorem V6).
4. *A model that dominates.* Attempts are now independent. An attempt $`j \notin I`$ is good with chance at least $`p_j = p_G(\varpi_j - 2^{-37})^+`$, since the real weight of an honest response falls short of $`1/M`$ times the ideal one by a total of $`\epsilon_{\rm clip}/M`$. Given images and picks, honest signers abstain independently, each with chance at most $`p_A^+`$. Order the states of an attempt as good, then not good, then by the set of those who abstain. Compare with the model in which independent coins of bias $`p_{A,i}^+`$ decide abstentions, and an attempt with none is good with chance $`p_j`$. Each up-set has real chance at most its chance in the model, and the event of (b) is increasing in this order.
5. *The best malformed set.* For fixed $`I`$ the chance of "audits miss $`I`$, and the event of (b)" is affine and nonincreasing in each $`p_j`$. Its maximum over $`I`$ is convex in each $`p_j`$, and the $`p_j`$ are independent with values in $`[0, p_G]`$. A chord lies above a convex function, so each $`p_j`$ may be replaced by a variable that is $`p_G`$ with chance $`p_{\rm raw} - 2^{-37}`$ and 0 otherwise. Let $`y`$ attempts have the value $`p_G`$. Spoiling another attempt only helps the audits, so $`I`$ leaves some $`y' \le y`$ of them. The audits take $`o`$ of these and $`4 - o`$ of the other $`K' - y`$. Placing all honest abstentions on the $`y' - o`$ that are left only lowers the count of good attempts.
6. *The rest.* Sample is within statistical distance $`2^{-36}`$ of exact over the $`T(K' + 1)`$ vectors of a batch, by Pinsker's inequality on the figures of Lemma 4. This, failed draws and a session signature that does not finish (FIPS 204, Appendix C) stay under $`2^{-20}`$. An honest abort at Spread has chance at most $`p_S`$. ∎

*Proof of (c).* The coordinator draws a batch only when the last has ended, and $`S`$ and the handles are fixed before the salts. So Lemma N7 bounds each indicator given the past, and the Azuma–Hoeffding inequality gives $`e^{-2 \cdot 3.8^2} \lt 2^{-41}`$ for each count. The term $`n_b Q_h 2^{-252}`$ covers guesses of salts and aud, and old challenge inputs. ∎

## 6. Proofs of (d) and (e)

*Proof of (d).* The requests hold values that the judge accepted, so an honest signer aborts only at Spread or inside $`2^{-20}`$. Else it is a suspect only if it abstains at some attempt and no other attempt signs. Attempts are independent, and each signs with chance at least $`p = (p_{\rm raw} - 2^{-37})/\prod M_i`$ at $`x = 0`$. The total is at most $`K p_A^+(1 - p)^{K-1} + p_S + 2^{-20}`$, which Table 1 gives. ∎

*Proof of (e).* Let $`\mathcal{H}`$ be the $`T`$ steady parties. Call a batch *clean* if it names some party and none of $`\mathcal{H}`$, and *bad* if it neither signs nor is clean. A bad batch has an abort of an honest signer at Spread or at a draw, or all its signers replied and it is mixed. So it has chance at most $`p_{\rm mix}`$ given the past. A round of offers that opens no batch names some party and none of $`\mathcal{H}`$, since these give their handles in time and keep their channels. In a row of clean batches no party of $`\mathcal{H}`$ moves in the list, and each named party goes behind all of $`\mathcal{H}`$, where the first $`T`$ of the list no longer reach it. So a party is named at most once in such a row, and the row has at most $`N - T`$ batches and such rounds together. A signature therefore comes no later than the first $`N - T + 1`$ batches in a row with no bad one. ∎

## 7. Limits

- A careful cheater is only ever a suspect. It goes quiet or abstains, as an honest signer also does from time to time.
- A name convinces one coordinator. The judge's view of the responses carries no signature.
- If a party serves a handle on any channel, an eavesdropper can get to the state first and use it up, which leaves the party a suspect. So a party serves a handle only on the channel on which it made the offer, as the specification requires. Another coordinator that it serves can still get in first and spend its approval, which names no requester, or that coordinator can fill a bound on states that coordinators share. Then the party is a suspect once more. Neither fairness nor the premise of (e) covers this case. If repeated at more than $`N - T`$ parties, this can block the message and name no cheater.<sup>[measured](../code/calc/security/attacks-rime-names.py) at 2 of 3</sup>
- There has to be a timer. Otherwise a silent cheater holds up its batch forever.
- If the coordinator's application may look at a waiting batch and then drop it, once before each signature, the rates among the sessions that are run can double, and the means of (e) grow by at most $`p_{\rm mix}`$ times one plus the mean.<sup>sketch</sup>
- (b) to (e) say nothing about pieces that no honest party holds. The holders of such pieces can publish the image of a long piece. Spread convicted a cheater in all 16 sessions of four such moves, and we have no bound for other moves.<sup>[measured](../code/calc/security/attacks-rime-long-pieces-open.py)</sup>
- Both rates were measured. The adversary selects the key from among $`Q_g`$ runs. Table 1 builds this into $`p_c`$, and $`p_S`$ is set to exceed the measured means.
