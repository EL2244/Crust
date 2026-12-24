# Lower bounds on aggregates: size, signer sets and salted merges

ML-DSA-65 signatures, exactly as FIPS 204 produces them, are gathered into one string, and the verifier checks that string through calls to the hash already specified in the standard. If the verifier calls the hash once per signer, the string must contain at least 767 bytes for each signer; allowing as many as $`2^{64}`$ calls per signer lowers this only to 759 (Theorem 2, for a scheme that resists framing and whose honest runs usually succeed). The commitments $`\mathbf{w}_1`$ account for 768 bytes per signer on their own, which leaves such an aggregate room to compress a few bits at most (section 7). The bound holds for the FIPS 204 signer run as specified, in hedged mode or in deterministic mode with a key seed kept private. It covers messages that are fixed before these signatures are made and, in deterministic mode, are new to their signers, with a cap of at most 13,107 attempts where a history picks them. It makes no hardness assumption on lattice problems and puts no limit on running time. The hash is a classical random oracle, and calls to it are the only thing counted. The bound can be sidestepped chiefly by a proof that evaluates SHAKE, by trusting the aggregator, or by changing the signer.

This file gives proofs of four bounds in the classical random oracle model. Theorem 12, the quantum counterpart of the first, brings the size bound to calls in superposition. The page [what an aggregate must carry](../../ideas/walls/aggregation-bounds.md) explains the bounds. [One script](../../code/calc/bounds/aggregate.py) computes most of the numbers, and [one folder](../../lean/LowerBounds/Aggregate) gathers most of the Lean files.

## 1. Results

| Result | Says | Evidence |
|-|-|-|
| Theorem 1 | size of an aggregate, for any Fiat-Shamir signer with aborts and private nonces | Lean |
| Lemmas 5 and 5.1 | the hedged signer of FIPS 204 has private nonces, and so has the deterministic one, for one signature per key, while its key seed stays private | Lean |
| Theorem 2 | ML-DSA-65: 6,140 bits, or 767 bytes, per signer, with a cap on attempts or with none | Lean |
| Theorems 2.1 and 2.2 | the same, with a cap, on messages that a history picks, such as votes on a chain: for hedged signers, and for deterministic ones on messages new to them | Lean |
| Proposition 11 | the sharper constant 6,142.5 | Lean |
| Theorem 3, Corollary 3.1 | signer sets chosen late | Lean |
| Theorem 4 | salted merges | Lean |
| Theorem 13 | certificates that check a sample: a weight gap fixes a number $`k`$ of points that the verifier must call, and each costs 767 bytes at $`Q_V = k`$ | proof |
| Theorem 12 | the size bound for calls in superposition: 750 bytes per signer of ML-DSA-65 for a verifier with up to $`2^{64}`$ calls | Lean |

No result assumes that a lattice problem is hard, and no algorithm is bounded in time. Only oracle calls are counted.

## 2. The model

**The signer.** A key fixes three maps. A nonce $`\mathbf{y}`$ gives a *value* $`x = \mathsf{com}(\mathbf{y})`$, which for ML-DSA is $`\mathbf{w}_1`$. A nonce and a hash answer $`\tilde{c}`$ give a signature or a rejection. From a signature and the public key anyone recomputes $`x`$ and $`\tilde{c}`$. To sign a digest $`\mu`$, the signer takes nonces $`\mathbf{y}_1, \dots, \mathbf{y}_L`$, puts $`x_i = \mathsf{com}(\mathbf{y}_i)`$ and $`\tilde{c}_i = H(\mu, x_i)`$, and returns the first attempt that passes. It returns nothing if all $`L`$ fail. The *point* of a signature is $`(\mu, x)`$.

**The coins.** Five parts are uniform and independent.

1. The *world* holds all keys, all hash functions other than $`H`$, and the coins of set-up and verifier.
2. The oracle $`H`$ on points $`(\mu, x)`$.
3. The aggregator's coins.
4. The nonces of all signers. They reach the signers alone, which is what *private nonces* means.
5. The coins by which the framing party picks its message.

**The scheme.** There are $`N`$ signers, and signer $`j`$ signs one message $`M_j`$ with digest $`\mu_j`$. The list may depend on the world. Set-up reads the whole world, the secret keys too, and hands a state to the verifier. A public part of the state goes to the aggregator, with the $`N`$ signatures. It may hold the tables of the world's hashes, so the aggregator can call them too. An aggregate *names* a set of signers, which state and string determine. The aggregator may choose this set once it has seen the signatures, as for a quorum certificate, and the bits that name it count in the length. A scheme for a fixed list names all $`N`$.

**Two games.** Fix limits $`T \ge 1`$, $`Q`$, $`Q_V`$ and $`B`$. An honest run *succeeds* if four things hold.

- The verifier accepts.
- The aggregate names at least $`T`$ signers, and all named signers signed.
- The aggregate has at most $`B`$ bits.
- Set-up, aggregator and verifier make at most $`Q`$ calls to $`H`$ in all, at most $`Q_V`$ of them by the verifier.

A run that exceeds a limit fails, so the scheme itself need keep none. The honest run fails with chance at most $`\varepsilon_{\mathrm{c}}`$. The *framing party* for $`j`$ acts as follows.

1. It holds the list, the public part of the state and the other signers' signatures. It picks a random message $`M^\ast`$ with digest $`\mu^\ast`$, and gets the signature of $`j`$ on it. Signer $`j`$ signs nothing else.
2. It recomputes $`x`$ and $`\tilde{c}`$ from this signature.
3. It runs the aggregator once, with this signature in place $`j`$. It passes all calls on to $`H`$, but answers the call at $`(\mu_j, x)`$ by $`\tilde{c}`$.
4. It wins if $`M^\ast \ne M_j`$ and the verifier, on the true $`H`$, accepts an aggregate that names $`j`$.

For each $`j`$, the framing party wins with chance at most $`\varepsilon_{\mathrm{f}}`$. Its work is one run of the aggregator and one verification. So for an efficient aggregator, $`\varepsilon_{\mathrm{f}}`$ is small under any notion of unforgeability that holds each named signer to account and gives the forger the list, the public part of the state, one signature of $`j`$ and the other signatures or keys.

**Properties of digests and signer.**

- *Distinct digests.* Two listed digests agree with chance at most $`\kappa`$.
- *Fresh digests.* No guess made from the world equals $`\mu^\ast`$ with chance above $`\nu`$.
- *Spread.* Call $`x`$ *heavy* for a key if a uniform nonce gives it with chance above $`m`$, and *light* otherwise. Over key and nonce, $`x`$ is heavy with chance at most $`\varepsilon_{\mathrm{h}}`$.
- *Returned values.* Except with chance $`\varepsilon_{\mathrm{r}}`$ over key, oracle and nonces, the signer returns nothing, or a value that it returns with chance at most $`u`$, given key and oracle.

The last property follows from the third in two ways. With the cap alone, $`u = Lm`$ by a union over attempts. If attempts pass at a rate of at least $`p_0`$, given key and oracle, except with chance $`\varepsilon_{\mathrm{r}}`$, then $`u = \sum_i (1 - p_0)^{i-1} m \le m/p_0`$.

## 3. The size of an aggregate

**Theorem 1.** Put

```math
a = 1 - \varepsilon_{\mathrm{c}} - \kappa - N\left(\varepsilon_{\mathrm{f}} + L\varepsilon_{\mathrm{h}} + \varepsilon_{\mathrm{r}} + LQm + (Q + N)\nu\right).
```

If $`a \gt 0`$, then $`Q_V \ge T`$ and

```math
B + 1 \ge T\left(\log_2 \frac{1}{u} - \log_2 \frac{Q_V}{T}\right) - \log_2 \frac{1}{a}.
```

With $`u = Lm`$ the term $`\varepsilon_{\mathrm{r}}`$ drops out, and with $`u = m/p_0`$ it pays for the rate alone.

## 4. Proof of Theorem 1

The central step is due to [Chalkias et al., 2021](https://eprint.iacr.org/2021/350) (Theorem 9). They showed that for any aggregate of Schnorr signatures the verifier must query the oracle at each signer's commitment, by a forger that answers the aggregator's call there. Lemma 1.2 is this step, and Lemma 1.3 proves the count that they argue informally. [Barbara, Chiesa and Guan, 2024](https://eprint.iacr.org/2024/728) and [Doerner, Kondi and Rosenbloom, 2024](https://eprint.iacr.org/2023/1381) change or omit unqueried points in the same way.

Draw all coins at once, and play the honest run. Three rare events are defined for each signer $`j`$, whose attempts have values $`x_1, \dots, x_L`$. All $`L`$ nonces are drawn, whether the signer reaches them or not.

- *Heavy*: some $`x_i`$ is heavy.
- *Guessed*: for some $`i`$, the point $`(\mu_j, x_i)`$ is among the first $`Q`$ calls of the run in which $`j`$ leaves out attempt $`i`$.
- *Stale*: $`\mu^\ast`$ is a listed digest, or begins one of the first $`Q`$ points that are called in the honest run.

**Lemma 1.1 (rare events).** Heavy has chance at most $`L\varepsilon_{\mathrm{h}}`$. Guessed with a light $`x_i`$ has chance at most $`LQm`$. Stale has chance at most $`(Q + N)\nu`$.

*Proof.* The first is a union over $`i`$. For the second fix $`i`$ and all coins but $`\mathbf{y}_i`$. The run that leaves out attempt $`i`$ does not read $`\mathbf{y}_i`$, so its first $`Q`$ calls are fixed, and a light $`x_i`$ meets each with chance at most $`m`$. For the third fix $`H`$, the nonces and the aggregator's coins. Then each of the $`Q`$ called digests and $`N`$ listed digests is a guess made from the world. ∎

**Lemma 1.2 (a skipped point frames).** The chance is at most $`\varepsilon_{\mathrm{f}}`$ that the honest run succeeds and names $`j`$, the listed digests are distinct, neither Guessed nor Stale holds for $`j`$, and the verifier does not call the point of $`j`$.

*Proof.* Let $`H'`$ be $`H`$ with its values at $`(\mu_j, x_i)`$ and $`(\mu^\ast, x_i)`$ exchanged, for all $`i \le L`$. The exchanged places depend on the world, the nonces and $`M^\ast`$, and not on $`H`$. So the exchange undoes itself, and it is a bijection of the coins. It suffices to show that on the lemma's event the framing party wins on $`H'`$. The run succeeds, so it has at most $`Q`$ calls.

1. Signer $`j`$, on $`\mu^\ast`$ and $`H'`$, gets at each attempt the answer that it got on $`\mu_j`$ and $`H`$. It returns the same signature.
2. The other digests are neither $`\mu_j`$ nor $`\mu^\ast`$, so the other signatures stay.
3. Set-up calls no exchanged place. A call at $`(\mu_j, x_i)`$ would also be a call of the run without attempt $`i`$, and a call under $`\mu^\ast`$ would be Stale.
4. Suppose that aggregator or verifier calls $`(\mu_j, x_i)`$ in the honest run. Leaving out attempt $`i`$ either changes nothing, and then Guessed holds, or attempt $`i`$ gave the signature, and then this is the point of $`j`$. So the point of $`j`$ is the only exchanged place that they can call.
5. At that point the party answers $`\tilde{c}`$, as $`H`$ does. So the aggregator returns the honest aggregate, which names $`j`$. The verifier skips the point, sees no change and accepts. Also $`\mu^\ast \ne \mu_j`$, so $`M^\ast \ne M_j`$. ∎

**Lemma 1.3 (the count).** The chance is at most $`2^{B+1}(uQ_V/T)^T`$, and is 0 if $`Q_V \lt T`$, that the run succeeds, the digests are distinct and the verifier calls the points of all named signers, each with a value that is returned with chance at most $`u`$.

*Proof.* Fix all coins but the nonces. For a string $`s`$ of at most $`B`$ bits let $`X_j(s)`$ hold each $`x`$ for which the verifier, run on $`s`$, calls $`(\mu_j, x)`$. These sets are fixed. So is the set that $`s`$ names. Only strings that name at least $`T`$ signers, and on which the verifier makes at most $`Q_V`$ calls, can be the aggregate. Take $`T`$ of the named signers. The sizes of their sets sum to at most $`Q_V`$, since the digests differ. The signers are independent, and $`j`$ returns such a value in $`X_j(s)`$ with chance at most $`u\lvert X_j(s)\rvert`$. The product is at most $`(uQ_V/T)^T`$ by the inequality of means, and it is 0 if some set is empty. There are fewer than $`2^{B+1}`$ strings. ∎

A successful run has two equal digests, or a rare event, or a returned value above $`u`$, or a skipped point as in Lemma 1.2, or lies in the event of Lemma 1.3. So $`a \le 2^{B+1}(uQ_V/T)^T`$, and logarithms give the theorem. ∎

## 5. Hedged nonces

FIPS 204 draws no nonces. Its hedged signer puts $`\rho'' = H_1(K, \mathit{rnd}, \mu)`$ for a stored seed $`K`$ and 32 fresh bytes $`\mathit{rnd}`$, and expands $`\mathbf{y}_i = H_2(\rho'', i)`$. Give $`H_1`$ and $`H_2`$ to all parties as random oracles, and let $`R`$ bound the calls of set-up, aggregator and verifier to them, whatever signatures and answers the aggregator gets. From here on the tables of $`H_1`$ and $`H_2`$ are no part of the world. Keys, digests and the list do not depend on them, and nobody reads them for free. The seed $`K`$ lies in the world, so it need not be secret.

**Lemma 5.** If the two games have errors $`\varepsilon_{\mathrm{c}}`$ and $`\varepsilon_{\mathrm{f}}`$ with hedged signers, they have errors at most $`\varepsilon_{\mathrm{c}} + \zeta`$ and $`\varepsilon_{\mathrm{f}} + \zeta`$ with private nonces, where $`\zeta = N(N + R)(2^{-256} + 2^{-512})`$.

*Proof.* Take a game with private nonces. Draw $`\mathit{rnd}_j`$ and a seed $`\rho''_j`$ for each signer, apart from all else. Write $`\rho''_j`$ into the table of $`H_1`$ at $`(K_j, \mathit{rnd}_j, \mu)`$ for the digest that $`j`$ signs, write $`\mathbf{y}_i`$ into the table of $`H_2`$ at $`(\rho''_j, i)`$, and keep the overwritten values. The game does not depend on $`\mathit{rnd}_j`$ or $`\rho''_j`$. So with chance at most $`\zeta`$ one of them equals another signer's or occurs in one of the $`R`$ calls. Outside this event the outcome is unchanged, and the new tables give a game with hedged signers. The map from old to new coins has a left inverse there, so it loses no probability. Apply this to the events "the run fails" and "the party wins". ∎

**Keys from seeds.** The fields $`K`$ and $`\mathit{rnd}`$ play the same part: one may be known to all if the other reaches the signer alone. So the deterministic signer ($`\mathit{rnd} = 0`$) has private nonces too, for one signature a key, as long as $`K`$ stays with it. The standard derives $`K`$ and the public $`\rho`$ from one 32-byte seed $`\xi`$ by a hash $`H_0`$, and whoever reads $`H_0`$ for free finds $`\xi`$ from $`\rho`$. So we take $`H_0`$ out of the world as well, and count its calls in $`R`$. The world keeps the rest of each key, which is $`\rho`$ and the secret vectors, and $`\mathit{rnd}`$ may be any function of it.

**Lemma 5.1.**<sup>[Lean](../../lean/LowerBounds/Aggregate/Seeded/Statement.lean)</sup> Let each signer draw a uniform seed $`\xi_j`$ that reaches it alone, and derive its key and nonces from it. Then Lemma 5 holds with the same $`\zeta`$.

*Proof.* Draw $`\xi_j`$ and $`K_j`$ in the place of $`\mathit{rnd}_j`$, and also write the key of $`j`$, with $`K_j`$, into the table of $`H_0`$ at $`\xi_j`$. The seeds of a signer need only differ from those of the signers before it. So two equal $`\xi_j`$ or two equal $`K_j`$ have chance at most $`N^2 2^{-256}`$ in all. A call names a value $`\xi`$ or a value $`K`$ and never both, so it finds a seed with chance at most $`N 2^{-256}`$. The rest is as before. ∎

The calls to $`H_0`$ must be counted. With $`2^{256}`$ of them set-up finds $`\xi`$ and signs again by itself, and the verifier compares one hash value, so a sound aggregate for one deterministic signer has 384 bits.<sup>[Lean](../../lean/LowerBounds/Aggregate/Seeded/Control.lean)</sup>

## 6. ML-DSA-65

**The model of the standard.** Each use of a hash is an oracle of its own. For one SHAKE256 this is exact up to three points. The standard's fixed inputs have 34, 48, 66, 128, 832 and 1,952 bytes, so a formatted message must not have 2, 64, 768 or 1,888 bytes, or its digest input meets one of these lengths. This is a limit of our model, and we know no harm at these lengths. Inputs of 66 bytes serve both the expansion of keys and of nonces, which meet only if two 64-byte seeds agree. And keys are independent only while their 32-byte seeds differ. We take $`\mathbf{A}`$ as a uniform table entry at the seed $`\rho`$, and $`\mathbf{s}`$ as uniform on $`[-4, 4]`$. ExpandA, the stream of SampleInBall and the digests $`\mathit{tr}`$ and $`\mu`$ lie in the world, so set-up and verifier read them for free. The list of messages is fixed ahead, the framing party picks its message by 32 random bytes, and $`L \le 13{,}107 = \lfloor 2^{16}/5 \rfloor`$, the range of the nonce counter.

The signer of FIPS 204 may run with no cap (Appendix C). So let a signer go on by any rule once its first $`L`$ attempts have failed. The bound below then holds with $`a`$ lowered by $`N(81/82)^L`$, which is below $`N2^{-14}`$ at $`L = 814`$ and below $`N2^{-232}`$ at $`L = 13{,}107`$.<sup>[Lean](../../lean/LowerBounds/Aggregate/Uncapped/Statement.lean)</sup> Count a run as lost if some signer fails $`L`$ times. For a good key and oracle (section 6.3) a signer does so with chance at most $`(81/82)^L`$. On the other runs the rule plays no part. So apply Lemma 5 to two events: all sign within $`L`$ attempts and the run fails, and the party wins while the other signers sign within $`L`$ attempts. The exchange in Lemma 1.2 keeps each signature, so it leads from a run that is not lost to the second event. One such rule is the loop of the standard, whose two-byte counter wraps in attempt 13,108, and whose attempts repeat after 65,536.<sup>[Lean](../../lean/LowerBounds/Aggregate/Uncapped/Standard.lean)</sup> Another stops at a cap and signs again on fresh bytes $`\mathit{rnd}`$.

**Theorem 2.** Let the two games be played with hedged signers. Put

```math
a = 1 - \varepsilon_{\mathrm{c}} - N\left(\varepsilon_{\mathrm{f}} + 2^{-54}\right) - N(N + 3)(N + Q + R)\, 2^{-255}.
```

If $`a \gt 0`$, then $`Q_V \ge T`$ and $`B + 1 \ge T(6140 - \log_2(Q_V/T)) - \log_2(1/a)`$. If $`a \ge 1/8`$, then $`B \ge 8 \cdot 767 T`$ for $`Q_V = T`$, and $`B \ge 8 \cdot 759 T`$ for $`Q_V \le 2^{64} T`$. By Lemma 5.1 the same holds for keys from seeds that sign once and any $`\mathit{rnd}`$ that the world fixes, with the cap or without.<sup>[Lean](../../lean/LowerBounds/Aggregate/Seeded/Statement.lean)</sup>

The proof bounds, for each value $`x`$, the chance that an attempt gives $`x`$ and passes. This chance is nearly the same for all $`x`$, and the pass rate is its sum. So the tests on $`\mathbf{z}`$ and on the low bits cancel, and only the limit on hints costs entropy.

### 6.1 Boxes

A *cell* is the set of residues with given high bits. It is an interval of $`2\gamma_2`$ or $`2\gamma_2 + 1 = 523{,}777`$ values. Once $`c`$ is fixed, the signer's tests cut the range of a nonce coefficient into two *pieces* (the test on $`\mathbf{z}`$ passes or fails), and a cell into three (the test on low bits fails, passes with no hint, or passes with a hint). Put $`\Gamma = (523777/q)^{1536}`$.

**Lemma 6 (boxes).** There is a function $`\varphi(\mathbf{A}) \ge 0`$ with mean at most $`2^{-395}`$ over a uniform matrix, such that the following holds. Take a union of pieces $`Y_i`$ for each coefficient of $`\mathbf{y}`$, and a union of pieces $`Z_k`$ of one cell for each coefficient of $`\mathbf{A}\mathbf{y}`$. Then

```math
\left\lvert \Pr_{\mathbf{y}}\left[\mathbf{y} \in \prod_i Y_i,\ \mathbf{A}\mathbf{y} \in \prod_k Z_k\right] - \prod_i \frac{\lvert Y_i\rvert}{2^{20}} \prod_k \frac{\lvert Z_k\rvert}{q} \right\rvert \le \Gamma\, \varphi(\mathbf{A}).
```

The proof expands the chance as a Fourier sum over $`R_q^6`$. The zero frequency gives the product, and the other terms are bounded by envelopes of the pieces' character sums. Their mean over $`\mathbf{A}`$ is small, since a nonzero frequency is mapped to a uniform element of an ideal, and an element that lies in few slots has many large coefficients ([the full step](../exact-tests.md#5-the-mean-over-a-uniform-matrix)). The page on [exact tests](../../ideas/test-hidden/exact-tests.md) uses the same lemma. Lean proves [its parts](../../lean/Common/Regularity/Statement.lean) and [this form](../../lean/LowerBounds/Aggregate/Proof/Box.lean). By Markov's inequality, $`\varphi(\mathbf{A}) \le 2^{-100}`$ except with chance $`2^{-295}`$.

**Lemma 7 (spread).** If $`\varphi(\mathbf{A}) \le 2^{-100}`$, each $`x`$ has chance at most $`m = \Gamma(1 + 2^{-100})`$, and $`\log_2(1/m) \gt 6143.996`$.

*Proof.* Take whole ranges and whole cells in Lemma 6. ∎

So no value is heavy except with chance $`\varepsilon_{\mathrm{h}} = 2^{-295}`$. The cap alone now gives 6,134.3 bits per signer at $`L = 814`$, the least cap in the text of FIPS 204 (821 in [NIST's list of potential updates](../../references.md#fips204-updates)), and 6,130.3 at $`L = 13{,}107`$. That is 766 bytes, and it uses nothing about the pass rate.

### 6.2 One value

Fix a key, an oracle and a value $`x`$. This fixes $`\tilde{c}`$ and $`c`$. Put $`W = 2(\gamma_2 - \beta) - 1 = 523{,}383`$, $`\mathbf{e} = c\mathbf{t}_0`$ over the integers, and call $`V(c) = \lVert\mathbf{e}\rVert_2^2/W^2`$ the *load*. Put $`\Lambda = (1048183/2^{20})^{1280} (W/q)^{1536}`$. Then $`16^{1536}\Lambda \ge 0.1953`$ and $`\Gamma \le 8\Lambda`$.

**Lemma 8.** The chance that an attempt gives $`x`$ and passes is at most $`\Lambda + \Gamma\varphi`$, and at least $`\Lambda(1 - \frac{1536}{3080} V(c)) - 768\Gamma\varphi`$.

*Proof.* As $`\lVert c\mathbf{s}_1\rVert_\infty`$ and $`\lVert c\mathbf{s}_2\rVert_\infty`$ are at most $`\beta`$, the test on $`\mathbf{z}`$ leaves 1,048,183 values of each coefficient, and the test on low bits leaves $`W`$ values of each cell. This *box* has share $`\Lambda`$, whatever $`c`$ is. The test on $`c\mathbf{t}_0`$ always passes, since $`49 \cdot 4096 \lt \gamma_2`$. Lemma 6 gives the upper bound. In the box, coefficient $`k`$ needs a hint on at most $`\lvert e_k\rvert`$ of its $`W`$ values. If there are more than 55 hints, there are at least $`56 \cdot 55 = 3080`$ ordered pairs of hints. By Lemma 6, a pair $`k \ne l`$ has chance at most $`\Lambda\lvert e_k\rvert\lvert e_l\rvert/W^2 + \Gamma\varphi`$. The sum over pairs is at most $`\Lambda(\sum_k \lvert e_k\rvert/W)^2 + 1536^2\Gamma\varphi`$, and the square is at most $`1536V(c)`$ by the Cauchy-Schwarz inequality. Divide by 3,080. ∎

### 6.3 Good keys and oracles

Call key and oracle *good* if $`\varphi(\mathbf{A}) \le 2^{-100}`$ and the mean load of the challenge at $`x`$, over all $`16^{1536}`$ values $`x`$, is at most 1.879.

**Lemma 9.** Key and oracle are good except with chance $`2^{-55.3} + 2^{-56} + 2^{-294}`$.

*Proof.* (1) *The public vector is uniform.* Evaluation at the 256 roots of $`X^{256} + 1`$ splits $`R_q`$ into 256 fields. If $`\mathbf{s}_1`$ vanishes at no root, then $`\mathbf{A} \mapsto \mathbf{A}\mathbf{s}_1`$ is onto, and $`\mathbf{t}`$ is uniform. Fix one root and all coefficients of a polynomial but those at 0, 64, 128 and 192. Two choices with one value give a nonzero element of $`\mathbb{Z}[X]/(X^4 + 1)`$ with coefficients in $`[-8, 8]`$ whose norm is a multiple of $`q`$. But its norm lies between 1 and $`256^2 \lt q`$. So all five polynomials vanish at this root with chance at most $`9^{-20}`$, and $`256 \cdot 9^{-20} \lt 2^{-55.3}`$.

(2) *The low part is not long.* For a uniform $`\mathbf{t}`$ the coefficients of $`\mathbf{t}_0`$ are independent. From $`\exp(s) \le 1 + s + s^2/2 + 2s^3/9`$ on $`[0, 1]`$ and the exact moments, each coefficient $`\chi`$ has $`\mathbb{E}\exp(0.7(\chi/4096)^2) \le 1.2933`$. So $`\lVert\mathbf{t}_0\rVert_2^2 \ge 0.407 \cdot 1536 \cdot 4096^2`$ has chance at most $`(1.2933e^{-0.2849})^{1536} \le 2^{-56}`$.

(3) *The mean load.* For a uniform challenge, distinct coefficients of $`c`$ are uncorrelated, and a product with $`X^i`$ keeps the norm. So $`\mathbb{E}\lVert c\mathbf{t}_0\rVert_2^2 = 49\lVert\mathbf{t}_0\rVert_2^2`$, and the mean load is at most 1.8762.

(4) *From the mean to the tables.* The load lies in $`[0, 256]`$. Its mean over the $`2^{384}`$ entries of SampleInBall's table passes its true mean by 0.001 with chance at most $`2^{36 - 384}`$, by Chebyshev's inequality. The same holds for the $`2^{6144}`$ entries of $`H(\mu, \cdot)`$. ∎

**Lemma 10 (digests).** $`\kappa \le N^2 2^{-255}`$ and $`\nu \le 2^{-255}`$.

*Proof.* Two equal digests need equal seeds $`\rho`$, or a collision of $`\mathit{tr}`$ or of $`\mu`$ on distinct inputs. A guess hits $`\mu^\ast`$ in two ways. If no other of the $`2^{256}`$ messages shares the digest, the chance is $`2^{-256}`$. And another message shares it with chance at most $`2^{256} \cdot 2^{-512}`$. ∎

*Proof of Theorem 2.* For a good key and oracle, sum the lower bound of Lemma 8 over $`x`$. The pass rate is at least $`16^{1536}\Lambda \cdot 0.0629 \ge 1/82`$. A value $`x`$ is returned with chance at most the upper bound over the rate, so $`u \le (1 + 2^{-97}) 16^{-1536}/0.0629 \le 2^{-6140}`$. Apply Lemma 5 and Theorem 1, with $`m = 2^{-6000}`$ in the error term, and add the errors. For the bytes, $`B \ge 6140T - 4 \ge 6136T`$, and likewise with 64 bits less. ∎

**Keys under a common matrix.**<sup>[Lean](../../lean/LowerBounds/Aggregate/Shared/Statement.lean)</sup> Theorem 2 also holds for hedged signers that share the seed $`\rho`$, and for one key that signs several distinct messages of the list, if the sharing is fixed ahead as the list is. Read signers as places of the list. The framing party for a place gets the signatures of all other places, those of the same key among them, so a small $`\varepsilon_{\mathrm{f}}`$ rests on unforgeability with these signing queries too. Theorem 1 reads one key at a time, except in $`\kappa`$, so only Lemma 10 changes. For a key with two messages, equal digests need a collision of $`\mu`$. Two keys under one matrix have the same $`\mathbf{t}_1`$ only if each coefficient of $`\mathbf{A}\mathbf{d}_1 + \mathbf{d}_2`$ takes one of $`2^{14}`$ small values, where $`\mathbf{d}_1`$ and $`\mathbf{d}_2`$ are the differences of their key parts. Let $`\delta`$ be the first polynomial of $`\mathbf{d}_1`$. If $`g\delta \ne 0`$ for each nonzero $`g`$ of degree at most 4, then no nonzero combination of the lowest five coefficients vanishes on all multiples of $`\delta`$. So these five coefficients in each row of $`\mathbf{A}\mathbf{d}_1`$ are uniform and independent, and all 30 are small with chance at most $`(2^{14}/q)^{30} \lt 2^{-269}`$. Such a $`g`$ vanishes at no more than four of the 256 roots, so $`\delta`$ vanishes at the others and takes at most $`q^4`$ values for each of the $`q^5`$ choices of $`g`$. Each value has chance at most $`9^{-256}`$, which gives less than $`2^{-604}`$ in all. So a common matrix alone does not pass the bound, for independent keys under a uniform seed that set-up does not choose. Sums and shifts of keys are not covered. If one message of a key vouches for its others, as the root of a batch does, framing a place is easy and the theorem is silent.

### 6.4 A sharper constant

**Proposition 11.**<sup>[Lean](../../lean/LowerBounds/Aggregate/Sharp/Statement.lean)</sup> Theorem 2 holds with 6,142.5 in place of 6,140, and the pass rate of a good key and oracle is at least 1/15. So the term for a cap becomes $`N(14/15)^L`$, which is below $`N2^{-81}`$ at $`L = 814`$.

*Proof.* Only the lower bound on the rate changes. The statistical form of Lemma 6 ([`Pieces`](../../lean/Common/Regularity/Statement.lean) in Lean) says that all pieces of an attempt, seen together, lie within $`\varphi/2`$ of those for a uniform $`\mathbf{w}`$, also when $`c`$ depends on the cells. For a uniform $`\mathbf{w}`$ in the box, the hints are independent bits with means at most $`p_k = \lvert e_k\rvert/W \le 0.3835`$. Each is dominated by a Poisson variable of mean $`-\ln(1 - p_k) \le p_k + 0.7p_k^2`$. So more than 55 hints have chance at most $`g(V) = \Pr[\mathrm{Poisson}(\sqrt{1536V} + 0.7V) \ge 56]`$. We have $`g(V) \le 0.341V`$. For $`1536V \le 400`$ twice the first term of the tail is below the line, and for $`V \ge 2.94`$ the claim is trivial. Between, $`g`$ rises, so it is enough to compare its value at the right end of a short interval with the line at the left end. Lean does so in exact arithmetic on 472 intervals of length 0.1 in $`\sqrt{1536V}`$. Then $`1 - 0.341 \cdot 1.879 \ge 0.359`$, and $`\log_2(1/0.359) \lt 1.5`$. ∎

Sampling puts the true chance of at most 55 hints near 0.996. With that value the constant would be 6,143.99 bits.<sup>[computed](../../code/calc/bounds/aggregate.py)</sup> All these constants give 767 bytes. The plain form $`u = m/p_0`$ pays for all three tests and gives only 6,140.0 bits at $`p_0 = 1/15`$.

### 6.5 Messages that a history picks

A vote signs a block, and a block carries earlier certificates, through which its digest depends on earlier signatures and on what the hashes answered. Set-up has all keys and calls all hashes, and that lets it play, within the limits $`Q`$ and $`R`$, a history of that kind made of earlier signatures under the same keys, earlier aggregates, and a leader that picks the block from them.

**Theorem 2.1.**<sup>[Lean](../../lean/LowerBounds/Aggregate/History/Statement.lean)</sup> Let the list of messages be any function of the state after set-up, and let two listed digests agree with chance at most $`\kappa`$. Let the signers be hedged, each with a matrix of its own and $`L \le 13{,}107`$. Then the bounds of Theorem 2 on $`Q_V`$ and $`B`$ hold with

```math
a = 1 - \varepsilon_{\mathrm{c}} - \kappa - N\left(\varepsilon_{\mathrm{f}} + 2^{-54}\right) - N(2N + 4)(N + Q + R)\, 2^{-255}.
```

*Proof.* (1) Apply Lemma 5. Its exchange stands, since the signed digests read $`H_1`$ and $`H_2`$ only through set-up's counted calls, which the exchange leaves alone outside its event. Then put the tables of $`H_1`$ and $`H_2`$ in the world.

(2) Draw a second table $`H'`$ with the world, and run set-up on it. Aggregator and verifier read $`H'`$, with no call, at the points that set-up called, and $`H`$ elsewhere. The new verifier refuses if set-up made more than $`Q`$ calls, since the framing game has no limit on calls.

(3) Swap $`H`$ and $`H'`$ off these points. Set-up makes the same calls, so the swap undoes itself, and the mixed table is uniform. The list now depends on the world alone, $`\nu`$ stays as in Lemma 10, and no count of calls grows.

(4) Unless one of set-up's $`Q`$ calls holds a value that a signer draws, the signatures are the same on $`H`$ and on the mixed table, and the point that the framing party answers lies off set-up's points. The exception has chance at most $`N(L\varepsilon_{\mathrm{h}} + LQm)`$, which is added to both errors. Apply Theorem 1 as in the proof of Theorem 2, and add the terms. ∎

Set-up reads the table of $`\mu`$ for free, which is why the chance $`\kappa`$ enters as a premise. For SHAKE256, digests can coincide only through equal keys or through a collision on 64 bytes. When the framing party wins, that is a forgery only if the listed message is new to its signer, as it is for votes that name height and round. Here the party's own message comes from a set fixed before the keys, so $`\varepsilon_{\mathrm{f}}`$ is small under unforgeability for freely chosen messages. The verifier's state is fixed before the signers sign. A verifier that holds later blocks falls outside for that reason, as does one aggregate over heights that build on each other. The plain list of signatures fulfils all premises after any history of up to $`2^{64}`$ calls that chooses one of $`2^{384}`$ lists fixed beforehand, such as messages that vary in one digest of 48 bytes, at $`L = 13{,}107`$ and with all signers named.<sup>[Lean](../../lean/LowerBounds/Aggregate/History/Witness.lean)</sup> The forms for no cap, for a common matrix, for whole signatures and for calls in superposition all keep the messages fixed beforehand.

**Deterministic votes.** The [votes of a list](../../ideas/chain/vote-lists.md#deterministic-signing) are signed deterministically under keys that sign many times. Set-up must then play the history without the seed $`K`$, since whoever holds it can sign again. Take keys from private seeds $`\xi_j`$ as in Lemma 5.1, with one value $`\mathit{rnd}_j`$ for all messages of a key, and give set-up one more call: for a signer $`j`$ and a digest $`\mu`$ it gets $`H_1(K_j, \mathit{rnd}_j, \mu)`$. Set-up knows the secret vectors, so this answer lets it form the signature of $`j`$ on $`\mu`$. These calls count in $`R`$, and aggregator and verifier do not have them.

**Theorem 2.2.**<sup>[Lean](../../lean/LowerBounds/Aggregate/Lasting/Statement.lean)</sup> Let the list of messages be any function of the state after set-up. Let $`\kappa`$ bound the chance that two listed digests agree or that set-up has asked a signer for its listed digest. Let the framing party draw its message from one of at most $`2^{1024}`$ families of $`2^{256}`$ messages, where the state names the family for each signer. For votes, a family fixes the domain, index, kind, epoch, view and parent (616 bits) and leaves the payload free. Let each signer have a matrix of its own and $`L \le 13{,}107`$. Then the bounds of Theorem 2 on $`Q_V`$ and $`B`$ hold with

```math
a = 1 - \varepsilon_{\mathrm{c}} - (N + 2)\kappa - N\left(\varepsilon_{\mathrm{f}} + 2^{-54}\right) - N(4N + 8)(N + Q + R)\, 2^{-253}.
```

*Proof.* Two exchanges replace step (1) of the proof of Theorem 2.1. Start from a game with uniform keys, private nonces and a table $`P`$ of its own that answers the calls $`(j, \mu)`$.

(a) For the digest $`\mu_j`$ that $`j`$ signs, write a fresh seed into $`P`$ at $`(j, \mu_j)`$ and the nonces into $`H_2`$ at this seed. The outcome is unchanged unless set-up has called $`(j, \mu_j)`$, or a seed repeats or occurs in a call, which has chance at most $`N(N + R)2^{-512}`$. Eight messages of one family share a digest under one key with chance at most $`2^{1024} \cdot 2^{8 \cdot 256} \cdot 2^{-7 \cdot 512} = 2^{-512}`$ over all families. So no guess made from the world and $`H`$ hits the framing party's digest with chance above $`\nu = 2^{-253}`$, and set-up has made the call for it with chance at most $`R\nu`$.

(b) Draw $`\xi_j`$ and $`K_j`$, write the key of $`j`$ into $`H_0`$ at $`\xi_j`$, and write the whole row $`P(j, \cdot)`$ into $`H_1`$ at $`(K_j, \mathit{rnd}_j, \cdot)`$. The outcome is unchanged unless a seed repeats or occurs in a call, which has chance at most $`u = N(N + R)2^{-255}`$, and the new tables give the game with deterministic signers. The same exchange shows that a listed digest fails to be new in the first game with chance at most $`\kappa + u`$.

Both maps have left inverses outside these events. Add the terms to both errors, and go on with steps (2) to (4). After step (3) the families depend on the world alone, and the framing party draws the listed message itself with chance at most $`\nu`$, which is added to its error. ∎

The plain list of up to 1,024 signers, all named, with a cap of 1,000 attempts or more, fulfils all premises after any history of up to $`2^{64}`$ calls that also reads the table of $`\mu`$ by counted calls and asks no signer for its listed message. Two of the messages that it meets then share a digest with chance below $`2^{-200}`$.<sup>[Lean](../../lean/LowerBounds/Aggregate/Lasting/Witness/List.lean)</sup> Any sequence of signing requests is such a history, where each request and the list may depend on the keys and on all earlier signatures. One example has all signers vote under a domain that reads the keys, and then vote again in another kind on a payload taken from these signatures.<sup>[Lean](../../lean/LowerBounds/Aggregate/Lasting/Witness/Signing.lean)</sup> A digest that is not new voids the bound: set-up forms the signature itself, and 384 bits suffice.<sup>[Lean](../../lean/LowerBounds/Aggregate/Lasting/Control.lean)</sup> So a vote that is sent again counts from the time before it was first signed. The exchanges of both proofs serve any event of a run, so Theorem 13 carries over to lists that a history picks, with the same terms added to both errors and the term $`(R + 1)\nu`$ counted for each framed signer.<sup>proof</sup>

## 7. Conditions, ways out and tightness

**Necessity of the conditions.** Each example below drops a single condition; in none of them does the bound hold.<sup>sketch</sup> Lean controls cover the false answer, in a form without a puzzle ([`trusting_fails`](../../lean/LowerBounds/Aggregate/Witness/Trusted.lean)), the premise on framing ([`idle_fails`](../../lean/LowerBounds/Aggregate/Witness/List.lean)), counted calls at key seeds ([`searching_fails`](../../lean/LowerBounds/Aggregate/Seeded/Control.lean)) and digests new to a deterministic signer ([`resent_fails`](../../lean/LowerBounds/Aggregate/Lasting/Control.lean)).

- *Private nonces.* Let the signer be deterministic and the verifier hold its whole key. The verifier signs again by itself, and compares a 32-byte hash of all signatures.
- *Counted calls.* Let the verifier read all hashes of a hedged signer for free. It runs the signer on all $`2^{256}`$ values $`\mathit{rnd}`$, and accepts a 512-bit hash of any signature so found. It makes no counted call.
- *Messages fixed before these signatures are made.* A message that may depend on other signatures of the aggregate, such as a later height that holds the votes of an earlier one, carries their $`\mathbf{w}_1`$ for free.
- *No secret at the aggregator.* A trusted aggregator checks the signatures and signs the list.
- *The party answers the aggregator's calls.* Otherwise the aggregator checks the signatures on the true $`H`$ and solves a puzzle beyond the party's means, and the verifier checks the solution alone.

If framing is easy, as for a verifier that names signers but checks only a sample of them, then $`a \le 0`$ and the theorem says nothing. Theorem 13 below treats that case.

**Ways out.** Evaluate SHAKE inside a proof ([aggregation](../../ideas/aggregate/aggregate.md)). Trust the aggregator. Let a committee sign jointly under a new key. Publish commitments before the message. Prove a smaller weight from a sample. Change the signer.

**How near can one come?** The [half-aggregate](../aggregate-limits.md#6-the-exact-half-aggregate) sends each $`\mathbf{w}_1`$ and proves the rest over an oracle of its own. It has 6,144 bits per signer plus one proof. It is secure if ML-DSA is unforgeable for many keys, the proof has an efficient straight-line extractor, and the proof's oracle is independent of SHAKE.<sup>[proof](../aggregate-limits.md#6-the-exact-half-aggregate)</sup> A PCP with an extractor, compiled with a Merkle tree, gives such a proof in $`O(\lambda\lambda_{\mathrm{dig}}\log T)`$ bits, for $`\lambda`$ runs of its test and digests of $`\lambda_{\mathrm{dig}}`$ bits. So the cost of a signer tends to 6,144 bits, 4 above Theorem 2 and 1.5 above Proposition 11.<sup>[proof](merge-trees.md#3-three-corollaries-of-the-bound-on-size)</sup> The result is asymptotic and gives no concrete size, and proofs that each serve a bounded count of signers add a fixed share to each signer. The [half form of the lattice aggregate](../../ideas/aggregate/lattice-aggregate.md#assumptions-limitations-and-variants) works on registered keys, but its extractor rewinds.

Against the framing party of section 2 alone, no proof is needed: send each $`\mathbf{w}_1`$ and the sum of the $`\tilde{c}`$, in $`6144N + 384`$ bits.<sup>[Lean](../../lean/LowerBounds/Aggregate/Witness/Tight.lean)</sup> This scheme is no secure aggregate, and it shows that the constant of Theorem 2 can gain at most 4 bits, and that of Proposition 11 at most 1.5. An aggregator that picks $`T`$ of the $`N`$ signers, by any rule on the signatures, adds their indices and sends $`T(6144 + \lceil\log_2 N\rceil) + 384`$ bits.<sup>[Lean](../../lean/LowerBounds/Aggregate/Witness/Subset.lean)</sup>

We know no secure aggregate without a proof system that comes near. If the verifier can recover each signer's own signature, the count of Lemma 1.3 applies to whole signatures. Key and signature fix the nonce, so a good key and oracle return each signature with chance at most $`82 \cdot 2^{-25600}`$, and a signer costs 25,593 bits, or 3,199 bytes, by Lemma 5 also for hedged signers.<sup>[Lean](../../lean/LowerBounds/Aggregate/Whole/Statement.lean)</sup> The rate of Proposition 11 gives 25,596 bits.<sup>[Lean](../../lean/LowerBounds/Aggregate/Sharp/Statement.lean)</sup> Aggregates of whole signatures are taken up under [recoding](../aggregate-limits.md#1-responses-under-independent-matrices-do-not-add).

The term $`\log_2(Q_V/T)`$ is also attained. The aggregate sends each $`\mathbf{w}_1`$ without $`k`$ of its bits, and the verifier hashes all $`2^k`$ candidates. For $`k \le 128`$, $`N \le 2^{40}`$ and $`L = 13{,}107`$, sending the sum of all these hash values suffices against the framing party, for a total of $`(6144 - k)N + 384`$ bits.<sup>[Lean](../../lean/LowerBounds/Aggregate/Witness/Dropped.lean)</sup> For a secure aggregate, the half-aggregate's proof adds the index of the true candidate to its witness.<sup>[proof, Proposition 6](merge-trees.md#3-three-corollaries-of-the-bound-on-size)</sup> The upshot is that doubling the verifier's hashing saves one bit per signer, in the bound as well as in a scheme.

Changing the signer under a stock key buys bits.<sup>sketch</sup> Theorem 1 covers a changed signer of the form of section 2, whose nonces and tests do not read the message, at the min-entropy $`\log_2(1/u)`$ of the value that it returns. We do not know how low this can go. A value that the verifier can predict in full must reach it ahead: two short nonces with one $`\mathbf{w}_1`$ solve MSIS, so the signer knows one nonce for each value and can use it once. But the signer can fix digits of $`\mathbf{w}_1`$. Grinding costs a factor of 16 in attempts per digit. Solving scalar equations of $`\mathbf{A}\mathbf{y} = \mathbf{w}`$ for as many coefficients of $`\mathbf{y}`$ costs a factor of about 8 per digit, since a solved coefficient lies in the nonce's range with chance $`2^{20}/q`$. Chalkias et al. (section 6) name both dropped bits and ground bits for Schnorr signatures.

A signer that reads the message leaves the class, and the bound fails for it.<sup>sketch</sup> It can write a MAC of the message into the digits that it fixes, under a key that the verifier holds. The aggregator sends the XOR of the tags, and the verifier checks it with no call to $`H`$.

**What is not shown.** In Theorem 1 messages may depend on the world, and $`\kappa`$ pays for it. Theorem 2 takes them fixed ahead. Its proof also allows messages that depend on the keys, but not on $`H`$, $`H_1`$, $`H_2`$, the table of $`\mu`$ or earlier signatures. Theorems 2.1 and 2.2 let a history pick them, for classical calls and under a cap: the first for hedged signers, the second for deterministic ones on messages new to them. With private or hedged nonces a key may have signed before, since set-up holds the keys and can make these signatures itself, at $`L`$ calls each. A small $`\varepsilon_{\mathrm{f}}`$ then rests on unforgeability with these signing queries too. On time, the bound gives only the $`T`$ calls of 832 bytes. Theorems 3, 4 and 13 hold for classical calls.

### Certificates that check a sample

A [compact certificate](../../ideas/published/published-aggregation.md) shows that more than $`n_{\mathrm{f}}`$ of $`N`$ signers signed, and its verifier checks a sample. Theorem 1 prices the signers that such a certificate names and checks, but does not say how many there must be. The same exchange gives that number, with a set of signers framed at once.

Keep the signer, the coins, the limits and the honest run of section 2, and drop the naming: the verifier accepts or rejects. Here $`N`$ counts the signatures that the aggregator holds, and listed keys that stay silent lie in the world. Fix $`n_{\mathrm{f}} \lt N`$. The *framing party for a set* $`F`$ of $`N - n_{\mathrm{f}}`$ signers holds the list and the public state. It picks a random message $`M^\ast_j`$ for each $`j \in F`$, gets the signature of $`j`$ on it, and holds the other signers' signatures on their listed messages. It runs the aggregator once with these signatures in place, answers the calls at the points $`(\mu_j, x)`$ of $`j \in F`$ by their $`\tilde{c}`$ and passes all other calls on to $`H`$. It wins if each $`M^\ast_j`$ differs from $`M_j`$ and the verifier, on the true $`H`$, accepts. Let $`\varepsilon_F`$ bound its chance for a uniform $`F`$. It holds valid signatures on listed messages from only $`n_{\mathrm{f}}`$ signers, so for an efficient aggregator soundness for a weight above $`n_{\mathrm{f}}`$ asks that $`\varepsilon_F`$ be small. Put $`\rho(i) = \binom{n_{\mathrm{f}}}{i}/\binom{N}{i}`$, the chance that $`i`$ given signers all lie outside a uniform $`F`$.

**Theorem 13 (sampled certificates).**<sup>proof</sup> Put $`a' = 1 - \varepsilon_{\mathrm{c}} - \kappa - N\left(L\varepsilon_{\mathrm{h}} + \varepsilon_{\mathrm{r}} + LQm + (Q + 2N)\nu\right)`$. For $`1 \le k \le n_{\mathrm{f}} + 1`$,

```math
a' \le \frac{\varepsilon_F}{\rho(k - 1)} + 2^{B + 1}\, u^k \binom{Q_V}{k}.
```

So if $`a' \gt 0`$ and $`\varepsilon_F \le \rho(k - 1)\,a'/2`$, then $`Q_V \ge k`$ and $`B + 1 \ge k\log_2(1/u) - \log_2\binom{Q_V}{k} - \log_2(2/a')`$.

*Proof.* Draw independent messages $`M^\ast_j`$ for all $`N`$ signers, and draw $`F`$ apart from all coins. Let Stale for $`j`$ also hold if $`\mu^\ast_j`$ meets another $`\mu^\ast_{j'}`$, and call a returned value above $`u`$ a fourth rare event. Call a run *good* if it succeeds, the digests are distinct and no rare event holds for any signer. It is good with chance at least $`a'`$, and this does not depend on $`F`$. Let $`K`$ hold the signers whose point the verifier calls in the honest run. Exchange the values of $`H`$ at $`(\mu_j, x_i)`$ and $`(\mu^\ast_j, x_i)`$ for all $`j \in F`$ and $`i \le L`$, in the order of $`j`$. For a fixed $`F`$ this product of swaps is a bijection of the coins, and on good runs steps 1 to 5 of Lemma 1.2 go through for all $`j \in F`$ at once. So if the run is good and $`F \cap K = \emptyset`$, the framing party wins on the exchanged coins. Given the coins, $`F`$ misses $`K`$ with chance $`\rho(\lvert K\rvert)`$, which falls with $`\lvert K\rvert`$. So the run is good with $`\lvert K\rvert \lt k`$ with chance at most $`\varepsilon_F/\rho(k - 1)`$. For $`\lvert K\rvert \ge k`$ take the count of Lemma 1.3. Fix all coins but the nonces, and a string $`s`$. The chance that some $`k`$ signers all return values in their sets $`X_j(s)`$ is at most the sum over $`k`$-sets of the products $`\prod u\lvert X_j(s)\rvert`$. One value from each of $`k`$ sets picks $`k`$ of at most $`Q_V`$ calls, so the sum is at most $`u^k\binom{Q_V}{k}`$. Sum over the fewer than $`2^{B + 1}`$ strings. ∎

For the hedged signers of ML-DSA-65, count one more rare event of the honest run: a seed of Lemma 5 meets another or occurs in one of the $`R`$ calls. It does not depend on $`F`$, and the exchanged run makes the same calls, so $`a'`$ falls by $`2\zeta`$ and $`\varepsilon_F`$ stays. Then $`\log_2(1/u) = 6{,}140`$ and $`a' \ge 1 - \varepsilon_{\mathrm{c}} - N2^{-54} - N(N + 4)(N + Q + R)2^{-255}`$, less $`N(81/82)^L`$ past a cap.

Take signers of equal weight, $`\varepsilon_F = 2^{-128}`$ and $`a' \ge 1/2`$. The theorem asks $`k = 116`$ at 512 of 1,024 signers and $`k = 126`$ at half of a million. A certificate then has at least 89 kB and 96 kB at $`Q_V = k`$, and 88 kB and 95 kB at $`Q_V \le 2^{64}k`$. The party's work is one run of the aggregator, so a prover that grinds $`g`$ bits may have $`\varepsilon_F = 2^{g - 128}`$ at the same level, and $`g = 20`$ gives $`k = 99`$ and 75 kB. At this gap $`k`$ passes 100 from about 400 signers on. With 17 held and 8 bad, $`k = 9 = n_{\mathrm{f}} + 1`$, so a sample saves no signer over nine plain signatures.<sup>[computed](../../code/calc/bounds/aggregate.py)</sup> Against the framing party alone, the $`\mathbf{w}_1`$ of 118 fixed signers and the sum of their $`\tilde{c}`$ come near, in 91 kB.<sup>sketch</sup>

The uniform set $`F`$ is the step of [Chaidos et al., 2024](https://eprint.iacr.org/2023/1655) (Theorem 15). They count the elements that a black-box scheme reveals, $`(\lambda - 3)/\log_2(N/n_{\mathrm{f}})`$ with chance at least 1/4, for large $`n_{\mathrm{f}}`$ and for schemes in which no accepting proof exists over a small set. The exchange carries this step to one run of the aggregator, and Theorem 13 prices each element in bits for ML-DSA. Unique signatures, which the main form of their scheme asks for, do not enter here.

## 8. Signer sets chosen late

**The model.** Parties run any key generation and any protocol. At the end of a session on a message $`M`$, a public combiner outputs strings, each for a set $`S`$ of signers, and the stock verifier must accept them. Key and signed string of $`S`$ enter the verifier through the digest $`\mu(S, M)`$, and distinct pairs $`(S, M)`$ give distinct inputs of the digest hash. So the string names the set, or the keys differ. The key of a set is fixed before the session and does not depend on the message. The digest hash and $`H`$ are random oracles, and calls to both are counted. All sets hold one honest party $`h`$. The *honest side* is $`h`$ with each further party that stays honest, such as a coordinator, and all other parties are corrupt and may choose the sets at any time. The combiner and the calls that verify an output count on the corrupt side. As in section 6, a signed string must not have 768 bytes.

The message $`M`$ is drawn from $`n_1`$ values at the start of the session. There are at most $`Q_0`$ calls before the session and $`Q`$ in it, the two calls that verify each output included. At most $`Q_{\mathrm{c}}`$ of these are calls of the corrupt side to $`H`$, and $`h`$ joins at most $`J`$ sessions. Digests take $`n_3`$ values.

**The forger** with guess $`i`$ draws $`M^\ast`$ from $`n_2`$ values, and runs the corrupt side on $`M`$. It logs each $`S`$ whose digest $`\mu(S, M)`$ this side computes. At the $`i`$-th call of this side to $`H`$, say at $`(\mu, x)`$, it looks $`\mu`$ up in the log. If it finds $`S`$, it answers this call and each repeat by $`H(\mu(S, M^\ast), x)`$. It wins if the output for $`S`$ verifies on $`M^\ast`$ and $`h`$ joined no session on $`M^\ast`$. It wins with chance at most $`\varepsilon_{\mathrm{f}}`$, for each $`i`$, which is small if the scheme is unforgeable with all parties outside the honest side corrupt: the forger is an adversary of that game, with one call more than the corrupt side.<sup>[Lean](../../lean/LowerBounds/Aggregate/Sets/Statement/Game.lean)</sup>

**Theorem 3.** Call a set *completed* if its output verifies, and *served* if in the session the honest side called the point of this output or the digest of the set. Except with chance

```math
Q_{\mathrm{c}}\,\varepsilon_{\mathrm{f}} + \frac{Q_0}{n_1} + \frac{Q_0 + Q + J}{n_2} + \frac{2Q(Q_0 + Q)}{n_3},
```

each completed set is served, and no more sets are completed than the honest side makes calls in the session. With 32 random bytes in the messages, 64-byte digests and $`2^{100}`$ calls and sessions, the last three terms are below $`2^{-152}`$.

The first term needs $`\varepsilon_{\mathrm{f}}`$ far below $`1/Q_{\mathrm{c}}`$. Where unforgeability prices it, it grows with the product of two counts of calls. Let work $`W`$ forge with chance at most $`W/2^{181}`$, the [level of one ML-DSA-65 key](../../security/margins.md#five-cost-models) in the model in which a call costs 1, and count the work in calls and sessions. The term is then at most $`Q_{\mathrm{c}}(Q_0 + Q + J + 1)/2^{181}`$. The whole error is below $`2^{-27}`$ for $`Q_{\mathrm{c}} \le 2^{64}`$ and $`Q_0, Q, J \le 2^{88}`$. At this price the bound is void once the product reaches $`2^{181}`$: from $`Q_{\mathrm{c}} = 2^{81}`$ at $`2^{100}`$ calls in all, and from $`2^{91}`$ at the latest.<sup>[Lean](../../lean/LowerBounds/Aggregate/Sets/Priced.lean "small, void")</sup> For a scheme of a lower level, read that level for 181.

*Proof.* The last three terms pay for rare events: a call before the session names $`M`$; a call or a session names $`M^\ast`$; for the sets whose digest the session computes, a call begins with such a digest before it is computed, or with their digest under $`M^\ast`$, or two of these digests collide. Outside them, take a completed set $`S`$ that is not served. The corrupt side computes $`\mu(S, M)`$ in the session, before anyone calls a point under it. So $`S`$ is in the log when the point $`(\mu, x)`$ of the output is first called, as the $`i`$-th call of the corrupt side for some $`i`$. Exchange the values of $`H`$ at $`(\mu, x)`$ and $`(\mu(S, M^\ast), x)`$. The choice of these places reads neither value, so the exchange is injective. On the new oracle forger $`i`$ repeats the run, since the honest side calls neither place, and the output verifies on $`M^\ast`$, which has the same key. A sum over $`i`$ gives the first term. Finally, distinct sets have distinct digest inputs and distinct digests, so one call serves one set. ∎

A toy signer, which withstands only the forger above, meets the count with equality for two sets and one honest call for each.<sup>[Lean](../../lean/LowerBounds/Aggregate/Sets/Pair.lean)</sup>

**Corollary 3.1 (a late choice).**<sup>[Lean](../../lean/LowerBounds/Aggregate/Sets/Statement/Chosen.lean)</sup> Let some coins choose one of $`n_S`$ sets, each with chance at most $`p_S`$ given all other coins, and let the honest side make at most $`Q_{\mathrm{h}}`$ calls in the session, which do not depend on these coins. This is so if the set is chosen after the last honest call. Lean proves the corollary for coins that read neither the oracles nor the message. A choice that also reads the session rests on the proof below. Then the chosen set is completed with chance at most $`Q_{\mathrm{h}}p_S + n_S^2/n_3`$ plus the error of Theorem 3.

*Proof.* Outside the event of Theorem 3 a completed set is served. If the digests of the $`n_S`$ sets differ, the honest calls serve at most $`Q_{\mathrm{h}}`$ sets, and these do not depend on the choice. ∎

Here the run completes one set, so the limits on calls do not grow with $`n_S`$, and $`Q_{\mathrm{c}}`$ can stay small. A uniform choice has $`p_S = 1/n_S`$, and a skewed one, such as the first votes to arrive, lets the honest side serve the likeliest sets. For a uniform choice at 67 of 100 and $`Q_{\mathrm{h}} \le 2^{64}`$ the two new terms are below $`2^{-23}`$.<sup>[Lean](../../lean/LowerBounds/Aggregate/Sets/Statement/Chosen.lean)</sup> The first term is met too. With one honest call and a uniform choice between two sets, the chosen set is completed with chance one half, and always if the call depends on the choice.<sup>[Lean](../../lean/LowerBounds/Aggregate/Sets/Choice.lean)</sup>

A BLS signer serves all $`2^{N-1}`$ sets that hold it with one message and one hash call. Here a party that is to serve each quorum that others may choose after its last message needs a call for each: 735,471 at 17 of 25, $`2^{41.6}`$ at 34 of 50 and $`2^{87.3}`$ at 67 of 100.<sup>[computed](../../code/calc/bounds/aggregate.py)</sup> So the count bars a late choice only for large groups, and an honest party that acts later can serve sets too. The theorem counts digest inputs. For keys that are summed at random, read $`S`$ as the summed key: sets with distinct keys count apart, and sets that share key and string count once. For this reading take the hash that gives $`\mathit{tr}`$ as a third random oracle (so a signed string must not have 1,888 bytes either), and count its calls among $`Q_0`$ and $`Q`$, with one more call for each output that is verified. Read $`S`$ as the pair of $`\mathit{tr}`$ and the rest of the string: the forger logs digest inputs, puts $`M^\ast`$ in the place of $`M`$, and at the end takes an output that verified at the redirected point. The theorem then counts these pairs. Two completed sets with distinct keys share a value of $`\mathit{tr}`$ with chance at most $`(Q_0 + Q)^2 2^{-513}`$, one more rare event, below $`2^{-310}`$ at $`2^{100}`$ calls.<sup>proof</sup> **Ways out:** fix the set before the last message, let all sets share one key and message (a threshold key), let the key depend on the challenge, which leaves FIPS 204, assume an honest majority, or output a list or a proof. Or let the key depend on the message. Each party publishes a one-time vector $`\mathbf{t}`$ for each bit position and value, under one matrix $`\mathbf{A}`$. The key of $`(S, M)`$ is the sum of the vectors that $`M`$ picks, and a vote reveals the party's summed secret. Anyone then signs for any set under the stock verifier, and the party makes no hash call.<sup>sketch</sup> Each key serves one message, and the vectors need proofs of possession.

## 9. Salted merges

**The model.** A tree of provers merges signatures on one message, with access to a random oracle $`G`$ of the proof system. The signatures do not depend on $`G`$, so $`G`$ is not the hash of ML-DSA, which Theorem 2 treats. Each node draws fresh coins and makes a proof. Its *challenge points* are its own Fiat-Shamir inputs, without those of the nodes below it. The final verifier reads a string of at most $`B`$ bits and makes at most $`Q_V`$ calls. The honest tree is accepted except with chance $`\varepsilon_{\mathrm{c}}`$. Count $`U`$ nodes below the root with three properties.

- *A private signer.* Some signer occurs only below this node.
- *Simulation.* A simulator with no child and no signature of the private signer outputs the node's object and values for its challenge points. Let the nodes outside its subtree and the final verifier run on $`G`$ changed at these points. Then the event "the final verifier accepts and calls none of the node's points" loses at most $`\varepsilon_{\mathrm{z}}`$ of its chance.
- *Salt.* Fix $`G`$ and all other coins. Then a given input is a challenge point of the node with chance at most $`2^{-\lambda}`$ over the node's own coins. This may fail at some counted node for a share $`\varepsilon_{\mathrm{s}}`$ of oracles, keys and signatures, one share for all nodes together. Fresh coins of $`\lambda`$ bits that stand in each challenge point give $`\varepsilon_{\mathrm{s}} = 0`$.

Let $`\varepsilon_{\mathrm{f}}`$ bound the chance of the forger that simulates one counted node, runs the nodes outside its subtree, and has the result accepted on the true $`G`$. Put $`\gamma = \varepsilon_{\mathrm{f}} + \varepsilon_{\mathrm{z}}`$.

**Theorem 4.** (a) For each counted node, the final verifier accepts and calls none of its points with chance at most $`\gamma`$. (b) For each $`k \le U`$,

```math
1 - \varepsilon_{\mathrm{c}} - \varepsilon_{\mathrm{s}} - \frac{U\gamma}{k + 1} \le 2^{B+1} \binom{U}{k} \left(Q_V 2^{-\lambda}\right)^{U - k}.
```

At $`k = 0`$ each node needs $`\lambda - \log_2 Q_V`$ bits if $`U\gamma`$ and $`\varepsilon_{\mathrm{c}} + \varepsilon_{\mathrm{s}}`$ are small. For $`\lambda = 256`$ and $`Q_V = 2^{30}`$ that comes to 226 bits. Taking $`k = \lfloor U/128 \rfloor`$ gives 224.1 bits, or 28 bytes, when $`128\gamma`$ and $`\varepsilon_{\mathrm{c}} + \varepsilon_{\mathrm{s}}`$ are small. The bound reflects what hiding the nodes costs. At 28 bytes per node, it overtakes a proof of 100 kB only once there are more than 3,600 or so nodes.

These figures are for 256 bits of salt that stand in each challenge point.<sup>[Lean](../../lean/LowerBounds/Aggregate/Salt/Hashed.lean "clear")</sup> If the salt enters through a digest under $`G`$, then $`\lambda = 256`$ asks that no two salts of a node share a digest. With digests of 32 bytes this holds for at most $`2^{-256}`$ of the oracles.<sup>[Lean](../../lean/LowerBounds/Aggregate/Salt/Hashed.lean "control")</sup> With 64 bytes it holds with chance 0.61 at each node whose digests name it, so $`\varepsilon_{\mathrm{s}}`$ is near 1 in a large tree. A smaller $`\lambda`$ allows several salts a digest. A union over nodes, digests and sets of salts gives $`\varepsilon_{\mathrm{s}} \le 2^{-128}`$ for up to $`2^{30}`$ nodes at $`\lambda = 249`$ for 32 bytes<sup>[Lean](../../lean/LowerBounds/Aggregate/Salt/Hashed.lean "kept")</sup> and 255 for 64, or at 248 and 253 if the digest also reads two digests of children. At 249 the two figures are 219 and 217.2 bits.<sup>[computed](../../code/calc/bounds/aggregate.py)</sup> A chain of digests over several rounds needs a count of its own.

*Proof.* (a) The forger answers the changed points itself. If the verifier on the changed oracle accepts and calls none of them, the verifier on $`G`$ accepts too, and the forger wins. So in the simulated world this event has chance at most $`\varepsilon_{\mathrm{f}}`$, and in the honest world at most $`\gamma`$. (b) By Markov's inequality, the verifier accepts and misses more than $`k`$ nodes with chance at most $`U\gamma/(k + 1)`$. So the left side is a lower bound on the chance that the salt holds and some $`U - k`$ nodes are all hit. Fix $`G`$, all coins but those of the counted nodes, a string and a set of $`U - k`$ nodes. The verifier's calls on the string are fixed. Take a node of the set with no ancestor in the set. The other nodes' points do not depend on its coins, so it is hit with chance at most $`Q_V 2^{-\lambda}`$ given the rest. Induction gives the power, and a union over strings and sets gives the bound. For the figures, $`\log_2\binom{U}{k}`$ is at most $`U`$ times the binary entropy of $`1/128`$. ∎

Take a flat toy tree in which each signer shares a table of tags with the verifier and answers its challenge by a tag, and the simulator knows one tag for each salt. A root that lists the salts and the sum of the tags meets the bound up to $`\log_2 U`$ bits per node, one tag and $`1 + \log_2(1/(1 - U\gamma))`$ bits, if $`U\gamma \lt 1`$. The salt is needed: with none, the same tree has a root of 128 bits for up to $`2^{64}`$ nodes, and meets all other premises.<sup>[Lean](../../lean/LowerBounds/Aggregate/Salt/Control.lean)</sup>

The argument adapts Theorem 1 of [Hall-Andersen and Nielsen, 2023](https://eprint.iacr.org/2022/542). **Ways out:** evaluate the hash inside the next proof, or use nodes that draw no salt or cannot be simulated. The [merging](../../ideas/aggregate/merging.md) aggregates do both: their salt belongs to the key list and is no coin of a node.

## 10. Calls in superposition

The size bound survives the move to calls in superposition, with $`Q_V^2`$ substituted for $`Q_V`$.

**The model.** Set-up, aggregator and verifier may be quantum and call $`H`$ in superposition. A call adds to a register any fixed function of the answer at the point that its input names. The usual call, which adds the answer itself, is a case of it. On every input they make at most $`Q`$ calls in all, and the verifier at most $`Q_V`$. Set-up outputs a classical string, its *outcome*. The aggregator gets a public part of it. The verifier gets all of it and any quantum state, which coins and outcome fix as a mixed state. The aggregate is a classical string, and the set that it names depends only on it and the outcome. Signers are classical. The framing party answers the aggregator's calls in superposition, by $`H`$ with one value replaced. All else is as in section 2, and a small $`\varepsilon_{\mathrm{f}}`$ now follows from unforgeability against quantum forgers. That the aggregate is classical matters: if it were made of qubits and set-up shared entangled pairs with the aggregator, superdense coding would halve it.<sup>sketch</sup> The theorem needs $`\varepsilon_{\mathrm{c}}`$ and $`N\varepsilon_{\mathrm{f}}`$ below $`1/4`$, so a verifier of error $`1/3`$ must be rerun in parallel, and one that cannot be rerun lies outside.

**Theorem 12.**<sup>[Lean](../../lean/LowerBounds/Aggregate/Quantum/Statement.lean)</sup> Put

```math
a = 1 - 4\varepsilon_{\mathrm{c}} - \kappa - N\left(4\varepsilon_{\mathrm{f}} + L\varepsilon_{\mathrm{h}} + \varepsilon_{\mathrm{r}} + N\nu + 8Q\sqrt{Lm + \nu}\right).
```

If $`a \gt 0`$, then $`16Q_V^2 \ge T`$ and $`B + 1 \ge T(\log_2(1/u) - \log_2(16Q_V^2/T)) - \log_2(1/a)`$. If the verifier makes $`Q'`$ calls in superposition, in $`D'`$ layers of parallel calls, and $`Q''`$ classical calls, then $`16D'Q' + 4Q''`$ takes the place of $`16Q_V^2`$.

The *weight* of a run on a set of points is the sum, over its calls, of the chance that a measurement of the call's input gives a point of the set. We use one fact ([Ambainis, Hamburg and Unruh, 2019](https://eprint.iacr.org/2018/904), Theorem 3). If two oracles differ only on a set whose mean weight is $`w`$ in the run on one of them, then the chance of an event of a run with $`Q^\ast`$ calls changes by at most $`2\sqrt{Q^\ast w}`$.

*Proof.* Draw one more uniform table $`H''`$ of hash answers, indexed by the values $`x`$. For a signer $`j`$ with point $`(\mu_j, x)`$ let $`H_j`$ be $`H`$ with the value $`H''(x)`$ at this point. Fix all coins, the outcome of set-up and the aggregate. Let $`\alpha`$ and $`\alpha_j`$ be the chances that the verifier accepts on $`H`$ and on $`H_j`$.

1. *On $`H_j`$ the verifier rarely accepts.* Let $`H'`$ answer $`(\mu^\ast, x_i)`$ by $`H(\mu_j, x_i)`$ and $`(\mu_j, x_i)`$ by $`H''(x_i)`$ for all $`i \le L`$, and agree with $`H`$ elsewhere. If $`\mu^\ast \ne \mu_j`$, then $`H'`$ is uniform given world, nonces and $`M^\ast`$, so the game on $`H'`$ is the framing game. If the listed digests and $`\mu^\ast`$ are distinct, all signatures in it are those of the honest run. Compare it with the run $`R_j`$, in which set-up and aggregator call $`H`$ and the verifier calls $`H_j`$. Read the three oracles as one, with a tag for the caller, and count a run as lost if digests agree or Heavy holds. The oracles of set-up differ only at the points $`(\mu^\ast, x_i)`$ and $`(\mu_j, x_i)`$. Those of aggregator and verifier differ there too, but agree at the point of $`j`$. The run $`R_j`$ does not read $`M^\ast`$, so a measured call is a guess made from the world and independent coins, and the mean weight under $`\mu^\ast`$ is at most $`Q\nu`$. The run $`R_j`$ without attempt $`i`$ does not read $`\mathbf{y}_i`$, so its mean weight at a light $`(\mu_j, x_i)`$ is at most $`Qm`$. It agrees with $`R_j`$ in set-up, and in all parts if $`x_i \ne x`$. So outside Heavy the mean weight on all differing points is at most $`Q(Lm + \nu)`$. Hence the mean of $`\alpha_j`$, taken as 0 on lost runs and unless the run names $`j`$ and $`j`$ signed, is at most $`\varepsilon_{\mathrm{f}} + 2Q\sqrt{Lm + \nu}`$.
2. *So the point of $`j`$ has weight.* Call the fixed data *good* if no run $`R_j`$ is lost, the aggregate keeps the limits and names only signers that signed, $`\alpha \ge 3/4`$, and each named $`j`$ has $`\alpha_j \le 1/4`$ and a value that it returns with chance at most $`u`$. Lost runs and values above $`u`$ have chance at most $`\kappa + N(N\nu + L\varepsilon_{\mathrm{h}} + \varepsilon_{\mathrm{r}})`$, and Markov's inequality bounds the rest, so the data is good with chance at least $`a`$. With all else fixed the verifier's state is part of the algorithm, so the fact applies. On good data $`1/2 \le \alpha - \alpha_j \le 2\sqrt{Q_V w_j}`$, where $`w_j`$ is the weight of the verifier's run on $`H`$ at the point of $`j`$. So $`w_j \ge 1/(16Q_V)`$.
3. *The count.* Fix all coins but the nonces, and the outcome of set-up, which does not depend on them. For a string $`s`$ let $`X_j(s)`$ hold each $`x`$ for which $`(\mu_j, x)`$ has weight at least $`1/(16Q_V)`$ in the verifier's run on $`s`$. The whole weight is at most $`Q_V`$, so these sets hold at most $`16Q_V^2`$ values in all. Lemma 1.3 goes through with $`16Q_V^2`$ for $`Q_V`$. For layers, the cited theorem gives $`2\sqrt{D'w'}`$ for the weight $`w'`$ of the calls in superposition, and classical calls add their weight $`w''`$.<sup>[Lean](../../lean/Quantum/Textbook/Statement.lean)</sup> As $`2\sqrt{x} \le 1/4 + 4x`$, the gap of $`1/2`$ gives $`16D'w' + 4w'' \ge 1`$ at the point of $`j`$, and these values sum to at most $`16D'Q' + 4Q''`$. ∎

The same fact carries Lemma 5.<sup>[Lean](../../lean/LowerBounds/Aggregate/Quantum/Statement/Hedged.lean)</sup> The written places have mean weight at most $`RN(2^{-256} + 2^{-512})`$, so $`\zeta`$ becomes $`N^2(2^{-256} + 2^{-512}) + 2R\sqrt{N(2^{-256} + 2^{-512})}`$. For ML-DSA-65 with $`N \le 2^{20}`$ and $`Q, R \le 2^{80}`$ all error terms sum to less than $`2^{-14}`$. With $`a \ge 1/8`$ the bound is 765 bytes per signer at $`Q_V = T = 1{,}024`$, and 750 bytes if $`Q_V \le 2^{64}`$.<sup>[computed](../../code/calc/bounds/aggregate.py)</sup> A verifier that makes its $`T`$ calls in one layer needs 766 bytes.<sup>[Lean](../../lean/LowerBounds/Aggregate/Quantum/Statement/Hedged.lean)</sup> Lemma 5.1 carries over in the same way, and with keys from seeds and a cap the error terms stay below $`2^{-14}`$. Past a cap, for keys from seeds, a signer that fails $`L`$ times counts against both games, so they sum to less than $`2^{-11} + 4(N + 1)N(14/15)^L`$, at the rate of Proposition 11.<sup>[Lean](../../lean/LowerBounds/Aggregate/Quantum/Statement/Seeded.lean)</sup> The step from $`2^{-14}`$ to $`2^{-11}`$ covers bad keys, which now count in both games, and the last term is below $`2^{-38}`$ from $`L = 814`$ on.

The square is needed in the first claim.<sup>sketch</sup> Give the verifier each $`\mathbf{w}_1`$ and $`\tilde{c}`$. The party changes one point, and the exact form of Grover's search for one marked item ([Brassard et al., 2002](https://arxiv.org/abs/quant-ph/0005055), Theorem 4) finds it with certainty in $`O(\sqrt{T})`$ calls. In the smallest case one call checks two signers, if it adds the bit that says whether the answer is wrong.<sup>[Lean](../../lean/LowerBounds/Aggregate/Quantum/Witness/Deutsch.lean)</sup> Such a call costs two of the usual kind. One usual call on both points lets a wrong value pass with chance near $`1/4`$, which already breaks the claim $`Q_V \ge T`$ of Theorem 1.<sup>sketch</sup>

For the size, the theorem allows a gain of $`2\log_2(Q_V/\sqrt{T}) + 4`$ bits per signer, and about half of it can be had against the framing party.<sup>sketch</sup> Drop $`k`$ bits of each $`\mathbf{w}_1`$, and put the signers into groups of $`\tau' = \log_2 N + 5`$. For each group send $`\tau'`$ bits of the sum of the hash values at all its candidates, which costs one bit per signer. The party's group has a wrong sum but for a chance of $`1/(32N)`$, and the exact search finds it in $`O(\sqrt{T/\tau'})`$ checks of $`\tau' 2^k`$ calls each. So $`k = \log_2(Q_V/\sqrt{T}) - \frac{1}{2}\log_2 \tau' - O(1)`$, which passes the classical $`\log_2(Q_V/T)`$ for large $`T`$. Whether the size needs the other half is open.

## 11. Lean coverage

| Claim | Statement | Theorem |
|-|-|-|
| Theorem 1, three forms | [Statement.lean](../../lean/LowerBounds/Aggregate/Statement.lean) | `size`, `size_capped`, `size_returned` |
| Lemma 6 | [Proof/Box.lean](../../lean/LowerBounds/Aggregate/Proof/Box.lean), [Regularity](../../lean/Common/Regularity/Statement.lean) | `box`, `hat_range`, `hat_cell`; `meanFine` |
| Lemma 5 | [Statement/Hedged.lean](../../lean/LowerBounds/Aggregate/Statement/Hedged.lean) | `hedging` |
| Lemma 5.1, and Theorem 2 for keys from seeds | [Seeded/Statement.lean](../../lean/LowerBounds/Aggregate/Seeded/Statement.lean) | `seeding`, `size65_seeded`, `size65_seeded_uncapped` |
| Lemmas 1.1 and 1.2 together | [Statement.lean](../../lean/LowerBounds/Aggregate/Statement.lean) | `must_call` |
| Theorem 2; Lemma 7; rate 1/82 and $`2^{-6140}`$ | [Statement/MLDSA.lean](../../lean/LowerBounds/Aggregate/Statement/MLDSA.lean) | `size65`; `spread65`; `passes65` |
| Theorem 2 for keys under a common matrix, with hedged signers and a cap | [Shared/Statement.lean](../../lean/LowerBounds/Aggregate/Shared/Statement.lean) | `size65_shared` |
| Proposition 11 | [Sharp/Statement.lean](../../lean/LowerBounds/Aggregate/Sharp/Statement.lean) | `passes65_sharp`, `size65_sharp` and its forms |
| Theorem 2 past a cap | [Uncapped/Statement.lean](../../lean/LowerBounds/Aggregate/Uncapped/Statement.lean) | `size65_uncapped` |
| The premises of Theorem 2 can be met, at 6,144 bits per signer plus 384, for $`N \le 2^{40}`$ and $`L = 13{,}107`$; without the premise on framing the bound fails | [Witness/Tight.lean](../../lean/LowerBounds/Aggregate/Witness/Tight.lean) | `points_meets`; `blind_fails` |
| They can be met by an aggregator that picks $`T`$ of $`N`$, and, for $`N \le 2^{20}`$, past a cap and with keys from seeds | [Witness/Subset.lean](../../lean/LowerBounds/Aggregate/Witness/Subset.lean), [Uncapped/Witness.lean](../../lean/LowerBounds/Aggregate/Uncapped/Witness.lean), [Seeded/Witness.lean](../../lean/LowerBounds/Aggregate/Seeded/Witness.lean) | `quorum_meets`, `points_meets_uncapped`, `pointsS_meets` |
| They are met by the plain list in the standard's encoding, and 6,145 bits a signer would be too many | [Witness/List.lean](../../lean/LowerBounds/Aggregate/Witness/List.lean) | `plain_meets`, `verifyAll_iff`; `not_6145` |
| Theorem 2.1, its form for Theorem 1, and the plain list after a history | [History/Statement.lean](../../lean/LowerBounds/Aggregate/History/Statement.lean), [History/Witness.lean](../../lean/LowerBounds/Aggregate/History/Witness.lean) | `size65_history`, `size_history`; `later_meets` |
| Theorem 2.2, the plain list after a history that signs, and a digest that is not new | [Lasting/Statement.lean](../../lean/LowerBounds/Aggregate/Lasting/Statement.lean), [Lasting/Witness](../../lean/LowerBounds/Aggregate/Lasting/Witness), [Lasting/Control.lean](../../lean/LowerBounds/Aggregate/Lasting/Control.lean) | `size65_lasting`; `voted_meets`, `story_within`, `twice_keeps`; `resent_fails` |
| The attempt and the recomputed value are those of the shared model of FIPS 204 | [Witness/Tie.lean](../../lean/LowerBounds/Aggregate/Witness/Tie.lean) | `attempt_eq`, `recompute_eq` |
| Aggregates that carry whole signatures | [Whole/Statement.lean](../../lean/LowerBounds/Aggregate/Whole/Statement.lean) | `whole65` |
| Theorem 3 | [Sets/Statement.lean](../../lean/LowerBounds/Aggregate/Sets/Statement.lean) | `late`, `numbers` |
| The forger of Theorem 3 plays the game of unforgeability; Corollary 3.1 | [Game.lean](../../lean/LowerBounds/Aggregate/Sets/Statement/Game.lean), [Chosen.lean](../../lean/LowerBounds/Aggregate/Sets/Statement/Chosen.lean) | `tied`, `cheap`, `inGame`; `chosen` |
| Theorem 4 | [Salt/Statement.lean](../../lean/LowerBounds/Aggregate/Salt/Statement.lean) | `hit`, `size`, `bits` |
| Theorem 12; Lemmas 5 and 5.1 and Theorem 2 in superposition, past a cap only for keys from private seeds | [Quantum/Statement.lean](../../lean/LowerBounds/Aggregate/Quantum/Statement.lean), [Hedged.lean](../../lean/LowerBounds/Aggregate/Quantum/Statement/Hedged.lean), [Seeded.lean](../../lean/LowerBounds/Aggregate/Quantum/Statement/Seeded.lean) | `size`; `hedging`, `size65`, `seeding`, `size65_seeded_capped`, `size65_seeded` |

The witnesses and controls for Theorems 3 and 4 are [one set](../../lean/LowerBounds/Aggregate/Sets/Witness.lean), [two sets](../../lean/LowerBounds/Aggregate/Sets/Pair.lean) and [the ML-DSA-65 signer with uniform nonces](../../lean/LowerBounds/Aggregate/Sets/Stock.lean), along with [a flat](../../lean/LowerBounds/Aggregate/Salt/Witness.lean), [a nested](../../lean/LowerBounds/Aggregate/Salt/Chain.lean), [a summed](../../lean/LowerBounds/Aggregate/Salt/Control.lean) and [a hashed](../../lean/LowerBounds/Aggregate/Salt/Hashed.lean) tree. These toy trees fulfil the premise about the named forger, but not one of them is a secure scheme. Theorem 3 admits as verifier any map to a point and a hash answer. In Corollary 3.1 the set is chosen without looking at the oracles or the message. In Theorem 4 the private signer is whatever stays hidden from the forger.

In a few respects the Lean model departs from the text. Classical programs are deterministic query trees, coins are all uniform on finite sets, and each oracle is a table drawn in one piece. The split of one SHAKE256 into separate oracles, the rejection sampling inside ExpandA and ExpandS, and the examples opening section 7, apart from the controls named there, are not in Lean. With keys from seeds, Lean folds $`H_0`$ and ExpandS into one oracle. When there is no cap, the nonce counter goes through one more value before it wraps, and its table belongs to the world. In superposition the limit is set party by party, and the individual limits total $`Q`$. There, for Lemmas 5 and 5.1 and for ML-DSA-65, the limits take in calls to all hashes, so Lean's $`\zeta`$ uses $`Q`$ instead of $`R`$, $`Q_V`$ also counts these calls, and $`2^{80}`$ is a joint bound on them. In Lean, SampleInBall works from 256 bytes, which run out with chance below $`2^{-256}`$. Running time is absent from the model: whether the framing party is cheap is judged from its definition. For Theorem 13 the proof is on paper.
