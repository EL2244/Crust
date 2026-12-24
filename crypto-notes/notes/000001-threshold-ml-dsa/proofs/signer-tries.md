# ML-DSA with its rejected tries in view

We prove that a stock signer of ML-DSA-65 or ML-DSA-87 stays unforgeable when its running time reveals its rejected tries and the tests that refused them, on condition that it tests hints after the low bits. The games, Lemmas 1, 7, 11 and 12 and Theorems 1 and 4 come from [the file on low bits](low-bits.md#games-and-results), and Lemma 3 follows the proof of its Lemma 6.

ML-DSA signs by rejection sampling. Each try draws a mask, hashes the commitment into a challenge, and is thrown away if the response would leak information about the key. A signer whose running time varies therefore discloses how many tries were made, and possibly also which test rejected each one. Pingo, Glaze's keys, Rime and Rime with earned responses have their parties sign under identity keys inside the protocol with a *stock* signer, unmodified FIPS 204, and for their proofs this leakage has to be harmless.

By Theorem 1 this leakage is harmless, for ML-DSA-65 and ML-DSA-87 and for both ordinary and strong unforgeability. The running time is allowed to reveal the number of tries, the commitment hash $`\tilde{c}`$ of each try and the tests that refused it, as long as hints are tested after the low bits. The setting is as follows:

- Key generation follows the standard and runs on a uniform seed.
- The hashes are random oracles that accept both classical and quantum queries.
- The reduction runs the adversary once, without programming any oracle value.

The proof arrives at the standard's game (Corollary 2), which places the result on rung 1, the standards themselves. Section 4 sets out what a design has to guarantee in order to apply the theorem; section 5 lists the values that have to stay hidden even so. Section 5.5 of [the round 3 specification of Dilithium](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf) gives a short argument that three things may be revealed: the challenge of a rejected try, the condition that rejected it and the coefficient that broke a norm.

*Words.* Outside section 3, the *host* is the machine or program, with its store and all processes on that store, that runs a party. In section 3, as in the game of a rule of [the lift](quantum-lift.md), it is the honest code that runs around the adversary.

## 1. What time shows

Letters are those of FIPS 204. $`H`$ is SHAKE256, and it and SHAKE128 are independent random oracles. A *try* is one pass of the loop of Algorithm 7. It expands $`\mathbf{y}`$, forms $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ and $`\mathbf{w}_1`$, reads $`\tilde{c}`$ from $`H`$ at the *point* $`\mu \Vert \mathsf{w1Encode}(\mathbf{w}_1)`$, and puts $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ and $`\mathbf{u} = \mathbf{w} - c\mathbf{s}_2`$. SampleInBall reads at most 256 bytes, and an overrun ends the call with no signature.

The *pattern* of a try has one entry for each coefficient of $`\mathbf{z}`$ and of $`\mathbf{u}`$. A coefficient of $`\mathbf{z}`$ *fails* if its size is $`\gamma_1 - \beta`$ or more, and else passes. A coefficient of $`\mathbf{u}`$ fails if its low part has size $`\gamma_2 - \beta`$ or more. Else it passes, with a hint if adding the coefficient of $`c\mathbf{t}_0`$ changes its high part, or with none. Since $`\lVert c\mathbf{t}_0\rVert_\infty \le 2^{12}\tau \lt \gamma_2`$ in both parameter sets, a try is accepted exactly if no coefficient fails and at most $`\omega`$ have a hint. The *trace* of a call lists $`\tilde{c}`$ and the pattern for each of its tries, and $`\tilde{c}`$ alone at an overrun.

The trace gives the count of tries, the verdicts on $`\mathbf{z}`$ and on the low bits in either order, the verdict on hints once the low bits have passed, and the place at which a test of a norm stops. [The crate's signer](../code/common/mldsa/src/sign.rs) makes up to 1,000 tries and opens $`\tilde{c}`$, one verdict on both norms and, after it has passed, one on hints, which are functions of the trace.

**The game** $`\mathsf{G}^{\rm tr}`$. The key comes from Algorithm 6 on a uniform seed $`\xi`$, and $`\mathcal{A}`$ gets the public key, $`\mathbf{t}_0`$ and the places of the half-bytes that ExpandS refuses. A request names a context, a message and the 32 bytes $`\mathit{rnd}`$, so the adversary picks the hedge and can repeat it. $`M'`$ is the string that Algorithm 2 or 4 forms from context and message. The signer makes at most $`L \le L^\ast`$ tries (Table 1), and answers with the trace and the signature, if there is one. $`\mathcal{A}`$ wins by a forgery, ordinary or strong. In $`\mathsf{G}_{\mathbf{t}}`$ and $`\mathsf{G}_1`$ of the file on low bits we take the hedged signer, on fresh bytes, with the loop bound $`L^\ast`$ and the same bounds on samplers. These games show no trace. A forgery must be new in context and message, and *message* below means this pair. If requests may name $`\mu`$ and the signer of these games takes $`\mu`$ too, read $`\mu`$ for the message in all games. The first rule of part (b) then never acts.

| | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| bytes of $`\tilde{c}`$; of a point | 48; 832 | 64; 1,088 |
| $`L^\ast`$, tries before the counter of ExpandMask repeats | 13,107 | 9,362 |
| $`\bar\varepsilon`$, mean of the Fourier term | $`2^{-390}`$ | $`2^{-491}`$ |
| $`\bar{p}`$, mean of the largest mass of $`\mathbf{w}_1`$ | $`2^{-6143}`$ | $`2^{-8191}`$ |
| $`m = 2^{256\ell}3^{256k}`$, patterns | $`2^{3715}`$ | $`2^{5039}`$ |
| $`b`$, overrun of SampleInBall | $`2^{-424}`$ | $`2^{-331}`$ |

**Table 1.** Upper bounds, but for the first two rows. The second and third rows are from [the constants on low bits](low-bits.md#constants-for-the-three-parameter-sets).<sup>[computed](../code/calc/security/signer-tries.py)</sup>

## 2. The theorem

In [the model of quantum adversaries](quantum-lift.md#1-the-model), let $`\mathcal{A}`$ make $`Q`$ queries to $`H`$ in superposition in $`D`$ layers, $`h`$ classical ones and $`Q_s`$ requests. Queries to SHAKE128 are free, since each step holds for a fixed table and the means run over $`\mathbf{A}`$. Put $`n = h + 2^{17}(Q_s + 1)`$, which also holds all calls of honest code in the games below, and $`\beta_{\rm s} = (2\sqrt{DQ} + \sqrt{n})^22^{-256}`$. A classical adversary has $`Q = 0`$ and $`\beta_{\rm s} = n2^{-256}`$.

**Theorem 1.** For both parameter sets, in both senses and for each of the two terms

```math
\begin{aligned}
\text{(a)}\quad \varepsilon_{\rm tr} &= \big(3 + (5Q_s + 2)2^{-256}\big)\beta_{\rm s} + Q_s^22^{-256} + Q_s2^{-317} + 2^{-257.9}, \\
\text{(b)}\quad \varepsilon_{\rm tr} &= \big(4 + (3Q_s + 5)2^{-256}\big)\beta_{\rm s} + (Q_s + 1)^42^{-515} + Q_s2^{-317} + 2^{-257.9},
\end{aligned}
```

there is a forger $`\mathcal{B}`$ with $`\Pr[\mathsf{G}^{\rm tr}(\mathcal{A})] \le \Pr[\mathsf{G}_{\mathbf{t}}(\mathcal{B})] + \varepsilon_{\rm tr}`$. It runs $`\mathcal{A}`$ once, passes its queries on unchanged and sets no value of an oracle. It adds at most $`(L + 1)Q_s + 1`$ classical queries and about the time of the signer, and it asks for at most $`Q_s`$ signatures, or $`Q_s + 1`$ in (b).<sup>[proof](#3-proof)</sup>

**Corollary 2 (the standard's game).** There is a forger $`\mathcal{B}'`$ with $`Q_0 = 10^7`$ more signatures and $`\Pr[\mathsf{G}^{\rm tr}(\mathcal{A})] \le \Pr[\mathsf{G}_1(\mathcal{B}')] + \varepsilon_{\rm tr} + 2^{-254.9}`$. With the streaming solver $`Q_0`$ is $`2^{33.2}`$ or $`2^{33.8}`$.<sup>proof</sup>

*Proof.* Lemma 1 and Theorem 1 or 4 on low bits, with [Table 2 there](low-bits.md#variants), give $`Q_02^{-512} + 2^{-255}`$. $`\square`$

For both parameter sets, then, the result rests on rung 1. Here $`\beta_{\rm s}`$ is the probability that a search for one 32-byte string succeeds. One such search, for $`\xi`$, already appears in the standard's game, and the theorem adds three or four. If as many terms for a 256-bit key are added to the cost of ML-DSA-87 in [the table of reserves](../security/margins.md#reserves), its reserve over ML-DSA-65 stays at 63.2 bits in gates, and at the depths $`2^{40}`$ and $`2^{64}`$ it drops from 52.5 and 30.5 to 51.0 and 28.9 in (a), or to 50.7 and 28.6 in (b).<sup>[estimated](../code/calc/security/signer-tries.py)</sup> The terms driven purely by the number of requests make up an online error for each key: $`2^{-215}`$ for $`2^{20}`$ requests, about $`2^{-128}`$ in (a) and $`2^{-173}`$ in (b) for $`2^{64}`$ requests, and about $`2^{-100}`$ and $`2^{-159}`$ for $`2^{78}`$.<sup>[computed](../code/calc/security/signer-tries.py)</sup> From $`2^{129}`$ requests onwards both bounds are vacuous.

## 3. Proof

If $`\beta_{\rm s} \ge 1`$ there is nothing to prove, so let $`DQ`$ and $`n`$ be under $`2^{256}`$. Each game refuses requests past $`Q_s`$, so it makes at most $`n`$ tries.

### One try

The *ideal pattern* for $`c`$ is the pattern of a pair $`(\mathbf{z}, \mathbf{u})`$ with independent uniform coefficients, in $`[-\gamma_1 + 1, \gamma_1]`$ and in $`\mathbb{Z}_q`$. It reads $`c`$ and $`\mathbf{t}_0`$ and no other part of the key. Let $`\varepsilon(\mathbf{A})`$ be the sum $`\varepsilon_1(\mathbf{A})`$ of [the section on one attempt](low-bits.md#one-attempt-with-a-uniform-commitment), with the lengths below in $`\varphi_y`$ and $`\varphi_w`$, as [its script](../code/calc/security/ladder-t0-fourier.py) reads them for each parameter set. Put $`\iota = ((2\gamma_2 + 1)/q)^{256k}`$.

**Lemma 3.** Fix a key and a challenge $`c`$, and let $`\mathbf{y}`$ be uniform. (a) Each value of $`\mathbf{w}_1`$ has mass at most $`p(\mathbf{A}) = \iota(1 + \varepsilon(\mathbf{A}))`$. (b) The masses of the pattern differ from those of the ideal pattern by at most $`\varepsilon(\mathbf{A})`$ in sum. (c) Over a uniform $`\mathbf{A}`$, the means of $`\varepsilon`$ and $`p`$ are at most $`\bar\varepsilon`$ and $`\bar{p}`$.<sup>proof</sup>

*Proof.* Fix $`\mathbf{w}_1`$ and a pattern. All coefficients of $`c\mathbf{s}_1`$ and $`c\mathbf{s}_2`$ have size at most $`\beta`$. So a coefficient of $`\mathbf{z}`$ passes on one interval of $`2(\gamma_1 - \beta) - 1`$ values of $`\mathbf{y}`$ and fails on the other $`2\beta + 1`$, in two intervals at most. A coefficient of $`\mathbf{u}`$ passes on an interval of $`W = 2(\gamma_2 - \beta) - 1`$ values of $`\mathbf{w}`$ inside the cell that $`\mathbf{w}_1`$ names, which the hint cuts in two at most, and it fails on the rest of the cell, at most $`2\beta + 2`$ values in two intervals. The event is thus a product of such sets.

Expand the indicators on $`\mathbf{w}`$ in characters $`\mathbf{v}`$ and average over $`\mathbf{y}`$. The term $`\mathbf{v} = 0`$ is the mass for a uniform $`\mathbf{w}`$ that is independent of $`\mathbf{y}`$. Bound the others by moduli, and sum over all patterns. The sum splits by coefficient. The two choices at a coefficient of $`\mathbf{y}`$ give at most $`\varphi_y`$, and the three at a coefficient of $`\mathbf{w}`$ at most $`\varphi_w`$ times the size of the cell over $`q`$, since these functions are defined to cover passing and failing values. So the differences sum to at most $`\varepsilon(\mathbf{A})`$ times the mass $`\iota(\mathbf{w}_1) \le \iota`$ of $`\mathbf{w}_1`$ for a uniform $`\mathbf{w}`$. This gives (a), and (b) by a sum over $`\mathbf{w}_1`$: for a uniform and independent $`\mathbf{w}`$ the vector $`\mathbf{u}`$ is uniform, and each coefficient of $`\mathbf{z}`$ fails with chance $`(2\beta + 1)/2\gamma_1`$ at every shift. (c) is Lemma 7 there. $`\square`$

### From the signer to a middle game

The steps use three [rules on oracles](quantum-lift.md#4-the-rules), with honest code as the host. [Never shown](quantum-lift.md#57-values-that-are-never-shown) bounds a difference of chances in both directions. In each of its uses a uniform string names inputs that the oracle answers from a private table, and honest code reads the table and not the string.

1. *The seeds.* Let $`H`$ answer $`\xi \Vert k \Vert \ell`$ from a private stream, which only renames a cell. Then cut the oracle off from it. A point has the share $`2^{-256}`$ of all $`\xi`$, so this costs $`\beta_{\rm s}`$. Now $`\rho`$, $`\rho'`$ and $`K`$ are uniform data of the game. Do the same for the inputs of ExpandS, which begin with $`\rho'`$, at $`2^{-256}\beta_{\rm s}`$. An accepted half-byte gives a uniform coefficient, so $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$ are uniform and independent of the refused places.
2. *The key $`K`$.* Do the same for all inputs $`K \Vert x`$ of 128 bytes, with a table indexed by $`x`$, at $`\beta_{\rm s}`$. Now $`\rho''`$ is a private uniform value for each pair $`(\mathit{rnd}, \mu)`$. A call is a function of this pair, so the game answers a repeated pair from its record.
3. *The nonces.* Draw $`Q_s`$ strings ahead, and give string $`i`$ to the pair number $`i`$ as its $`\rho''`$. Answer each input of 66 bytes that begins with one of them from a table indexed by the least such $`i`$ and the counter. This is exact unless two strings are equal, which is the hit, of share $`Q_s^22^{-513}`$. A point has the share $`Q_s2^{-512}`$. As $`n \ge Q_s`$, the step costs $`1.5Q_s2^{-256}\beta_{\rm s}`$. The counter does not repeat within $`L^\ast`$ tries, so all $`\mathbf{y}`$ are now uniform, independent and private.
4. *Fresh values at points.* Each try writes a fresh uniform stream at its point before it reads $`\tilde{c}`$. The host names the distribution of the point, whose mass is $`p(\mathbf{A})`$. The masses sum to $`W_{\rm p} \le n\bar{p}`$ in the mean, and [Reprogram](quantum-lift.md#53-reprogramming) gives $`\sqrt{sW_{\rm p}} + 2sW_{\rm p}`$ for $`s = Q + n`$.
5. *Tries that are not accepted write nothing.* Take the fresh streams from a private table, and let the oracle show only the writes of accepted tries. Here the signer belongs to the game, and the host keeps only the calls for $`tr`$, $`\mu`$ and Verify. The signer's other inputs are shorter than a point, so no step writes them. The two oracles differ only at points of tries that were not accepted. In the new game such a try is read only through its pattern, since its $`\tilde{c}`$ is independent of $`\mathbf{y}`$. Fix all coins and tables but this $`\mathbf{y}`$. Each pattern then fixes the rest of the run and the point that a program names, and this is the point of the try with chance at most $`p(\mathbf{A})`$. So a program names such a point with chance at most $`\epsilon = nm\bar{p}`$, and [Hide](quantum-lift.md#52-hide-and-search) gives the root form $`(2\sqrt{DQ\epsilon}, n\epsilon)`$.
6. *Ideal patterns.* Given the key and $`H`$ at the inputs of SampleInBall, let $`\mathcal{S}`$ be the distribution of the signature of a try, given that it is accepted (no signature, if no try is). In the middle game $`\mathsf{M}`$ a try draws $`\tilde{c}`$, ends the call at an overrun, and else reads $`c`$ and draws the ideal pattern. If this pattern accepts, the game drops it and $`\tilde{c}`$, draws a signature from $`\mathcal{S}`$, writes at its point a fresh stream that begins with its $`\tilde{c}`$, and shows this string with its hints as the last entry of the trace. An accepted try is read only through its signature, which fixes point and pattern. By Lemma 3 (b) each try moves by at most $`\varepsilon(\mathbf{A})`$ given the past, so the step costs $`Q_sL^\ast\bar\varepsilon`$. It changes only the game's own draws at messages, so it holds for [the shadow](quantum-lift.md#2-the-shadow).

Steps 4 and 5 are the hybrids Prog and Trans of [Barbosa et al., 2023](https://eprint.iacr.org/2023/246), except that here the trace is visible.

In all games $`\mathbf{A}`$ is uniform and independent of the nonces, since $`\rho`$ is uniform and a bound on a sampler only removes keys.

### From the standard's signer to the same game

**The forger** $`\mathcal{B}`$ draws the refused places on coins of its own, again if they pass the bound of the sampler. It computes $`\mu`$ for each request, and answers a recorded pair $`(\mathit{rnd}, \mu)`$ from its record. Else it draws up to $`L`$ tries as $`\mathsf{M}`$ does, from $`\mathbf{t}_0`$. At a pattern that accepts it asks its oracle to sign the message of the request, and takes the answer in place of the draw from $`\mathcal{S}`$. It gives up if there is none. It asks only on messages of requests and hands on each signature, so a forgery of $`\mathcal{A}`$ is one of $`\mathcal{B}`$, in both senses. It draws each coefficient of $`\mathbf{u}`$ from at most 128 words of 23 bits, and the at most $`2^{11}n`$ draws fail with chance under $`2^{-1000}`$ in all.

*Part (a).* Apply steps 1 to 5 to $`\mathsf{G}_{\mathbf{t}}(\mathcal{B})`$, with one change.

- *Step 2′.* The hidden string is $`K`$ with the $`Q_s`$ hedges $`\mathit{rnd}_i`$ of the signer, drawn ahead. Answer $`K \Vert \mathit{rnd}_i \Vert \mu`$, for each $`\mu`$, from a table indexed by the least such $`i`$ and $`\mu`$. This is exact unless two hedges are equal, a hit of share $`Q_s^22^{-257}`$, and a point has the share $`Q_s2^{-512}`$. By $`(x + \sqrt{y + \eta})^2 \le 2(x + \sqrt{y})^2 + 2\eta`$ the step costs $`2Q_s2^{-256}\beta_{\rm s} + Q_s^22^{-256}`$.

In step 5 the view reads of a try only whether it was accepted. In the last game each call makes up to $`L^\ast`$ independent tries, so an answer has the distribution $`\mathcal{S}`$, and its point is written. This game is $`\mathsf{M}`$ unless a call has no answer.

*A call is answered.* By Lemmas 11 and 12 on low bits and [their constants](low-bits.md#constants-for-the-three-parameter-sets), all keys but a share of $`2^{-258}`$ accept a try on a uniform $`c`$ with ideal chance $`0.195 \cdot 0.322`$ or $`0.257 \cdot 0.256`$ at least. By Markov's inequality $`\varepsilon(\mathbf{A}) \le 2^{-20}`$ but for $`2^{-370}`$. On such keys the chance is over $`1/16`$. The coins of a call are fresh, so we may bound its failure in a run with no adversary. There the challenges are uniform and independent unless two strings $`\tilde{c}`$ are equal. So a call fails with chance at most $`(15/16)^{L^\ast} + L^{\ast 2}2^{-385} + L^\ast b`$.

*The sum.* Steps 1, 2 and 1 again give $`(3 + 2 \cdot 2^{-256})\beta_{\rm s}`$, and steps 3, 2′ and 3 give $`5Q_s2^{-256}\beta_{\rm s} + Q_s^22^{-256}`$. Step 6 and the failure of a call give under $`2^{-317}`$ for each request. Steps 4 and 5 give under $`2^{-950}`$ on both sides together, which $`2^{-257.9}`$ holds beside the keys and the draws of $`\mathcal{B}`$.<sup>[computed](../code/calc/security/signer-tries.py)</sup>

*Part (b).* Give $`\mathcal{B}`$ two more rules. If a request names a message on which $`\mathcal{B}`$ has not asked, with the $`\mu`$ of a signature that it holds, it stops and outputs the message with this signature, which is a forgery in both senses. We count this stop as a win in $`\mathsf{M}`$ too. And the first time that an answer equals an earlier answer on the same message, $`\mathcal{B}`$ drops it and asks once more. It has handed on this pair before, so forgeries stay forgeries. Apply steps 1 to 3 as they stand, with $`Q_s + 1`$ strings in step 3, at $`(2 + (1 + 1.5(Q_s + 1))2^{-256})\beta_{\rm s}`$.

A call of the signer is *old* if its pair $`(\mathit{rnd}, \mu)`$ has come before, and it then returns an earlier answer on the same message. Call number $`i`$ draws a fresh hedge, so it is old with chance at most $`(i - 1)2^{-256}`$ given the past, and two calls are old with chance at most $`(Q_s + 1)^42^{-515}`$. A signature and the key fix $`\mathbf{y}`$, so some other call returns an earlier answer with chance at most $`L^\ast n^22^{-5120\ell} \lt 2^{-25000}`$. Off these two events, which read the game's own coins, $`\mathcal{B}`$ asks again exactly at an old call, and each answer that it hands on comes from fresh nonces. So we may drop the old call and the rule, and steps 4 and 5 and the sum follow as in (a). $`\square`$

## 4. In the proof of a design

A design in which parties sign under identity keys bounds a forged signature in a first game, the way [event (B5) on Pingo's keys](pingo-keys.md#4-proof-views-seeds-and-order) does. When traces show in the running time, the reduction there plays $`\mathsf{G}^{\rm tr}`$, with an advantage for one key as in Corollary 2. For this, five premises must hold.

1. The seed $`\xi`$ is uniform and serves this key alone, and the reduction can compute each hedge without the key.
2. $`Q_s`$ counts all calls of the signer, those of clones included, and $`h`$ all other calls of SHAKE256 in the run.
3. Time shows only functions of the trace, the request, the public key and the refused places (limit 1). The premise means functions that the adversary can compute within its own cost. With no such limit it would be empty, since the public key fixes the secret key.
4. Message and signature count as shown from the call of the signer on. A trace reads key, hedge and message, and the theorem hides no message and no signature that is held back.
5. The hashes inside the signer are random oracles.

[Pingo](../specs/pingo.md#4-the-key) and [Glaze's keys](../specs/glaze-keygen.md) both sign the public string kid ‖ $`i`$, under a key and a hedge derived from one seed. The rounds of Glaze's keys also serve runs of [Rime with earned responses on small groups](../specs/rime-earned.md#the-five-rounds). Signing from one seed gives premise 1 once values from this seed are uniform. Their crates sign before the host's last test and write. The events on forgery count a message from the call of the signer on, as (B5) does, so this order keeps premise 4. Only the order of write and signature, which serves progress, lies outside it. Their specifications require premise 3, with hints tested after the low bits, and the crate's signer meets it in the builds that [its README](../code/common/mldsa/README.md) names.

Earned responses on [a fixed set](../specs/rime-earned.md#5-keys-of-a-fixed-set) and on [replicated pieces](../specs/rime-earned.md#6-keys-on-replicated-pieces) sign entries that leave only once a mark has been written. [Their specification](../specs/rime-earned.md#10-what-the-caller-must-ensure) imposes premise 3, and premise 1 holds because key and hedges are taken from one seed. The proof of [Lemma W7](rime-earned-premises.md#departures-of-the-specifications) regards such an entry as sent from the moment the signer is called, which maintains premise 4. How a deal is counted is set out in [the file on the dealer's link](rime-earned-deal.md).

In [Rime](../specs/rime.md#10-what-the-caller-must-ensure), key and hedges are drawn from the seed or from fresh bytes, which secures premise 1, and premise 3 is imposed by the specification. A message is counted as [made from the moment the signer is called](rime.md#appendix-a-proof-of-lemma-1). This maintains premise 4 if the count of runs includes each run that signs in round 2. Otherwise a run rejected at the cap after signing would reveal a trace without being counted. To this end, the host tests the cap and raises the count in one atomic step before handing over reply 1, and a failure at a later reply leaves the count ([forms of the count](rime.md#the-count-of-runs)).

The proofs for Pingo and for Glaze's keys, and the classical ones for Rime and for earned responses, have 5 in their models. [Theorem 1 on shared oracles](rime-carried.md#1-shared-oracles) gives it to those of [Rime's quantum theorems](rime-quantum.md) that it names, on the two oracles that design and signer share in the code. The others, and [those for earned responses](rime-earned-properties.md#7-quantum-queries), take ML-DSA-87 as a fixed function. They join if its hashes are read as oracles apart from those of the design, which all solvers get and whose queries $`Q`$ and $`D`$ count too. Such a theorem holds for each value of these oracles. Where its bound is concave in the advantages, as sums, powers below 1 and squares of sums of roots are, it holds for their means, if each advantage is that of a named solver, with its sign for a decision problem, and the largest is taken after the mean. Code that shares one SHAKE256 between design and signer lies outside this reading, as it lies outside those theorems.

- *Hedges.* Nothing more is asked of them. Fresh, derived, known and constant bytes are all requests of the game.
- *State reset or cloning.* A clone that signs again on an equal hedge and message repeats its trace and signature, and $`\mathcal{B}`$ asks nothing more. Another hedge or another message is another request.
- *Adaptive corruption.* A forgery under the key of a party that is still honest is [a local event](adaptive-tools.md#2-partition-exact-and-ratio-steps-are-free). The reduction halts when this party is corrupted, so no rejected try is explained.
- *Later games* hold the identity keys and hedges and run the signer, so they compute its traces. By premise 4 these read no other secret, and their calls of $`H`$ are among the honest calls that the design counts.

## 5. Limits

1. *Values that must stay hidden.* The theorem gives no guarantee for the values of a rejected try, whether $`\mathbf{z}`$, $`\mathbf{w}_1`$ or the low bits. Two more values, each of which can depend on the key, must also be kept hidden.
   - Which side a coefficient fails on. A failing coefficient of $`\mathbf{z}`$ is on the upper side with chance $`(\beta + 1 + v)/(2\beta + 1)`$, with $`v`$ its coefficient in $`c\mathbf{s}_1`$.
   - The verdict on hints for a try whose low bits fail. A build tests hints last to keep this verdict hidden.

   A build may form hints from $`\mathbf{w}_0 - c\mathbf{s}_2 + c\mathbf{t}_0`$ without changing the signatures. Its verdict on hints then tracks $`c\mathbf{s}_2`$ until the low bits have passed. If, on ML-DSA-87, a coefficient of $`c\mathbf{t}_0`$ is 15,000, this form sets a hint on 241,920, 240,000 and 238,080 of the $`q`$ values of $`\mathbf{w}`$ for the coefficients $`-120`$, 0 and 120 of $`c\mathbf{s}_2`$. Among the values whose low bits pass, 238,064 get a hint in all three cases. In the form of Algorithm 7 the count is 240,000 for each shift, but the pattern has no entry there.<sup>[computed](../code/calc/security/signer-tries.py)</sup>
2. *Random oracles.* Although $`\mathcal{B}`$ programs no value, steps 4 and 5 need $`H`$ to be random at the points. Nothing is claimed for fixed functions.
3. *Extra signatures.* Corollary 2 evaluates the standard's game at $`Q_s + Q_0`$ signatures and adds [the solver's time](low-bits.md#games-and-results), which that file puts for ML-DSA-65 at about $`2^{99}`$ or $`2^{58}`$ bit operations, also for a key that signs once.
4. *Loop bounds.* At 221 bytes, the least bound of FIPS 204 on SampleInBall, the term for each request is $`2^{-244}`$. A signer that bounds neither its tries nor SampleInBall behaves differently from the signer of $`\mathsf{G}^{\rm tr}`$ at $`L = L^\ast`$ only if a call there finishes without an answer. We count this as a win up to $`\mathsf{M}`$, where it adds $`Q_s2^{-317}`$, as it does for a call of the standard's signer. When $`\mathsf{G}_{\mathbf{t}}`$ and $`\mathsf{G}_1`$ have no bound, the forgers win at least as often. Faults are out of scope.
