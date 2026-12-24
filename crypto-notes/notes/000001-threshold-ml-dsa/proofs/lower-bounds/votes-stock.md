# The bytes of a view under the signers of FIPS 204

Theorem 2 and Lemma 3 of [the bounds on votes](votes.md) are stated for uniform nonces and ideal votes. This file lifts them to the deterministic and the hedged signer of FIPS 204, with SHAKE256 modelled as a random oracle. We adopt the model and notation of that file.

A node of [the lists](../../specs/simplex-lists.md) cannot move on until it holds the votes of a quorum. [The bounds on votes](votes.md) count the bytes it must receive to get them, in one hop if nonces are uniform and as a starved node if votes are ideal. In FIPS 204, nonces come instead from SHAKE256: the deterministic signer derives them from its secret key and the message, and the hedged signer uses 32 fresh bytes as well. We show that the one-hop count is still valid for both signers, and that starved nodes get a slightly smaller count.

The argument turns on one fact: the nonce bytes read by a fresh signing call are read by nothing else. With SHAKE256 as a random oracle, the calls that produce a fresh call's nonces have inputs shared with nothing but a repeat of that call, except with a small probability $`\zeta`$. Each attempt therefore has a uniform nonce, and the counting argument of votes.md goes through.

The analysis takes place in the random-oracle model for SHAKE256, with classical queries, and the end of section 2 gives the term for queries in superposition. For the deterministic signer, key generation runs on an independent uniform seed for each key, and that seed never leaves the signer. In the hedged case the fresh bytes do not leave the signer, and for Theorem 3 all of the secret key may be public. Theorem 3 lifts the byte counts tabulated in Theorem 2 of votes.md to both signers whenever $`sa \le 2^{26}`$, where $`s`$ bounds the fresh calls of each peer and $`a`$ the attempts within each call. The table holds except with probability $`2^{-40} + \zeta`$, over and above the errors of Theorem 1 and its corollary there. At $`2^{128}`$ queries, $`2^{10}`$ keys and $`2^{26}`$ fresh calls, $`\zeta`$ is smaller than $`2^{-101}`$. Proposition 4 is the analogue for Lemma 3 of votes.md, in which wrappers see nothing but public keys and signatures. It comes with its own count, and three terms make up its bound: that count, $`\zeta`$ and the strong unforgeability advantage against ML-DSA-65.

## 1. The model

SHAKE256 is a random oracle $`H`$: each input has a uniform stream of bytes, and a call reads a prefix of it. SHAKE128 is any function. A signer for ML-DSA-65 derives its nonces by three kinds of call ([Algorithms 6, 7 and 34](../../lean/Fips204/Statement/Algorithms.lean)), whose inputs have three different lengths. It forms $`\mu`$ itself, by a call of $`H`$ on the hash of its public key and the formatted message.

| Kind | Input | Bytes | Output |
|-|-|-|-|
| key | $`\xi \Vert 6 \Vert 5`$ | 34 | $`\rho, \rho', K_{\mathrm{sk}}`$ |
| seed | $`K_{\mathrm{sk}} \Vert \mathit{rnd} \Vert \mu`$ | 128 | $`\rho''`$ |
| mask | $`\rho'' \Vert (5i + \ell \bmod 2^{16})`$, for attempt $`i`$ and $`\ell \lt 5`$ | 66 | polynomial $`\ell`$ of the nonce |

The peers hold $`n`$ keys in all, each key at one peer. A signing call takes no time and runs to its end. We treat two cases.

- **(D) A hidden seed.** The signer is deterministic ($`\mathit{rnd} = 0`$). The seeds $`\xi`$ are independent and uniform, and $`\xi`$ and $`K_{\mathrm{sk}}`$ serve only as inputs of the signer's calls of the first two kinds. A signing call is *fresh* if it comes after the peer's proposal and no earlier call under its key had its $`\mu`$. A signature is *new* if a signing call of the peer returns it after the proposal, on a formatted message that was not signed under this key before the proposal. The *hidden* calls of $`H`$ are all calls of the kinds key and seed by these signers, and the calls of the kind mask on the $`\rho''`$ of a fresh call, also when its message is signed again.
- **(R) Hidden fresh bytes.** The signer is hedged, and the whole secret key may be known to all. Each signing call after the proposal is fresh, and the new signatures are the outputs of these calls. Its $`\mathit{rnd}`$ is uniform, independent of all else, and serves only as an input of its call of the kind seed. The hidden calls are those of the kinds seed and mask in fresh calls.

In both cases the $`\rho''`$ of a fresh call serves only as an input of hidden calls. All else that a signer computes may reach the wrappers of its own party. Its other calls of $`H`$, such as those of ExpandS, $`\mu`$ and the challenge, are not hidden, whatever their lengths. Let $`Q`$ bound the calls that are not hidden, by all parties, from before the keys are drawn up to the fixed time, and let $`S`$ bound the fresh calls, both whatever the answers. Calls are classical. Put

```math
\zeta_{\mathrm{D}} = (Q + n)\, n\, 2^{-256} + (Q + S)\, S\, 2^{-512} + Q^2 2^{-513}, \qquad \zeta_{\mathrm{R}} = (Q + S)\, S\, (2^{-256} + 2^{-512}),
```

and let $`\zeta`$ be the value of the case at hand. At $`Q = 2^{128}`$, $`n \le 2^{10}`$ and $`S \le 2^{26}`$ both lie under $`2^{-101}`$.

## 2. Fresh calls have private nonces

In the *ideal run* hidden calls do not reach $`H`$. In case D each key has 128 uniform bytes of its own, and each pair of key and $`\mu`$ a uniform $`\rho''`$. In case R each fresh call has a uniform $`\rho''`$ of its own. In both cases each fresh call has $`2^{16}`$ uniform strings of 640 bytes, one for each value of the counter. These *owners* answer the hidden calls, and repeat an answer on an input that they have seen.

**Lemma 1.**<sup>proof</sup> Take an event that is fixed by what the parties send, receive and output up to the fixed time, and by the time, key, message and output of each signing call. Its chance in the real run is at most $`\zeta`$ plus the chance that, in the ideal run, it occurs and each new signature is the output of a fresh call of the same peer on the same key and message.

*Proof.* Draw each answer at the first use of its input. The two runs then agree until an input of a hidden call is also the input of a call that is not hidden, or of a hidden call of another owner. We bound this event in the ideal run. That run reads neither $`\xi`$ nor $`K_{\mathrm{sk}}`$ in case D, no $`\mathit{rnd}`$ of a fresh call in case R, and no $`\rho''`$ of a fresh call, since the owners are found by key, $`\mu`$ and call. So these values can be drawn after the run.

*Case D.* A call that is not hidden has one length, so it names one value of $`\xi`$, of $`K_{\mathrm{sk}}`$ or of $`\rho''`$ at most. It hits with chance at most $`n 2^{-256} + S 2^{-512}`$. Hidden calls of two owners share an input only if two keys share $`\xi`$ or $`K_{\mathrm{sk}}`$, a chance of at most $`n^2 2^{-256}`$, or two fresh calls share $`\rho''`$, at most $`S^2 2^{-512}`$. The calls that give $`\mu`$ are not hidden, so two messages share $`\mu`$ with chance at most $`Q^2 2^{-513}`$. Otherwise the first call on a message that was not signed before the proposal is fresh, and later calls on it return the same bytes.

*Case R.* A call hits some $`\mathit{rnd}`$ or $`\rho''`$ with chance at most $`S(2^{-256} + 2^{-512})`$, and two fresh calls share one of them with chance at most $`S^2(2^{-256} + 2^{-512})`$. $`\square`$

**Lemma 2.**<sup>proof</sup> Fix $`H`$, the key, the message and all strings but those of one fresh call. In the ideal run this call returns each signature with chance at most $`a \cdot 2^{-25{,}600}`$, if it makes at most $`a`$ attempts. With no bound on attempts this holds at $`a = 2^{16}`$, whatever the rate at which attempts pass.

*Proof.* The five counters of an attempt differ, and unpacking maps 640 bytes one to one onto polynomials with coefficients in $`(-\gamma_1, \gamma_1]`$. So the nonce of each attempt is uniform, and [the proof for uniform nonces](trapdoor.md#3-a-signature-carries-its-nonce) reads nothing else: it sums over the attempts the chance of one value. Attempt $`i + 2^{16}`$ has the counters of attempt $`i`$ and repeats it, so a call returns within $`2^{16}`$ attempts or never. $`\square`$

**Calls in superposition.**<sup>proof</sup> Let the $`Q`$ calls that are not hidden be made in superposition as well, while signers and messages stay classical and no two parties share an entangled state. Then Lemma 1 holds with twice the chance in the ideal run, and with these values in place of $`\zeta`$:

```math
\zeta'_{\mathrm{D}} = 24Q^2(n 2^{-256} + S 2^{-512}) + n^2 2^{-256} + 6S^2 2^{-512} + 16Q^3 2^{-512}, \qquad \zeta'_{\mathrm{R}} = 24Q^2S(2^{-256} + 2^{-512}) + S^2(2^{-256} + 6 \cdot 2^{-512}).
```

*Proof.* Take all parties as one player with $`Q`$ layers of width one, let the game make the hidden calls, and use [the rule Hide](../quantum-lift.md#52-hide-and-search) twice. First draw ahead all $`\xi`$ and $`K_{\mathrm{sk}}`$ in case D, and a list of $`S`$ values of $`\mathit{rnd}`$ in case R. An oracle that carries the owners' answers on the inputs of 34 and 128 bytes that hold these values is a random oracle, unless two values are equal, a chance $`c_1`$ of at most $`n^2 2^{-256}`$ or $`S^2 2^{-256}`$. Without these answers the run reads none of the values, so a name hits with chance at most $`\varepsilon_1 = n 2^{-256}`$ or $`S 2^{-256}`$. Now only the signers read the table of $`\rho''`$, so fresh call $`k`$ may take entry $`k`$ of a list drawn ahead. The same step on inputs of 66 bytes has $`c_2 \le S^2 2^{-512}`$ and $`\varepsilon_2 = S 2^{-512}`$. For the chance $`p_0`$ in the ideal run the root forms give $`c_1 + (\sqrt{p_0} + 2Q\sqrt{\varepsilon_1} + 2Q\sqrt{\varepsilon_2} + \sqrt{c_2})^2 \le 2p_0 + 24Q^2(\varepsilon_1 + \varepsilon_2) + c_1 + 6c_2`$. In case D the signers' calls for $`\mu`$ are classical, and [Theorem 7 on collisions](../quantum-lift.md#54-databases-by-quarter-turns-and-collisions) adds at most $`8Q^3 2^{-512}`$ to $`p_0`$ for two messages with one $`\mu`$. $`\square`$

Given $`H`$, the quantum steps of a party act as coins of its own, so Lemma 2 and the counts of sections 3 and 4 stand. Their first terms double, $`\zeta'`$ takes the place of $`\zeta`$, and the forgers of Proposition 4 are quantum. With $`n \le 2^{10}`$ and $`S \le 2^{26}`$, the two values lie under $`2^{-113}`$ and $`2^{-97}`$ at $`Q = 2^{64}`$, and under $`2^{-61}`$ and $`2^{-45}`$ at $`Q = 2^{90}`$. At $`Q = 2^{128}`$ both are void, and in case D Grover's search finds $`\xi`$ from $`\rho`$ with about that many calls in sequence. If all parties together make their calls in superposition in $`D`$ layers and the others classically, the root form of Hide puts $`6(4D + 1)Q`$ in place of $`24Q^2`$. At $`Q = 2^{128}`$ and $`D = 2^{64}`$ the two values then lie under $`2^{-49}`$ and $`2^{-33}`$.<sup>[computed](../../code/calc/terms/votes.py)</sup>

## 3. One hop

**Theorem 3.**<sup>proof</sup> Let each peer make at most $`s`$ fresh calls before the fixed time, with $`a`$ as in Lemma 2. In the calm run, the chance that $`P`$ recovers new signatures of $`r`$ peers from at most $`B`$ bits in all is at most

```math
\binom{N-2}{r} \cdot 2^{B+1} \binom{B + r}{r} \cdot \left(s a \cdot 2^{-25{,}600}\right)^{r} + \zeta .
```

*Proof.* By Lemma 1 we pass to the ideal run, where each new signature is the output of a fresh call. Let fresh call $`k`$ of a peer read entry $`k`$ of a list of its own. These lists are independent of each other, of $`H`$ and of the keys, and a peer reads its list only after its proposal. Take the chosen calls in the order in which they are made. Each reads strings that nothing has read before, so a tuple of outputs has at most the product of the bounds of Lemma 2. The rest is [the proof of Theorem 2](votes.md#in-bytes), with $`H`$ among the fixed values. $`\square`$

[Theorem 1 and its corollary](votes.md#the-model) are independent of the signer, and hold for any meaning of *new* if the class is read to match. In Theorem 3 the first term depends on nothing but the product $`sa`$. For both signers, then, [the table of bytes](votes.md#in-bytes) holds whenever $`sa \le 2^{26}`$, say with $`2^{16}`$ fresh calls of at most $`2^{10}`$ attempts, or with $`2^{10}`$ fresh calls and any number of attempts. It holds except with probability $`2^{-40} + \zeta`$, on top of the errors of Theorem 1 and its corollary.

The signer of [lists](../../specs/simplex-lists.md#3-signed-messages) is an instance of case D once [premise S on terms](../simplex-terms.md#1-the-model) is granted, under which a seed acts only via its public half, its signatures and the later draws of its key store. Lemma 0 (a) there replaces each draw by uniform bytes, at one PRF term for each draw, which is added to the bound. After this step the seeds are independent and uniform and no draw reads one, so the signer meets case D. It is deterministic and gets no $`\mu`$ from outside (duty 1); the second run of `SignBody` is a repeat of a call; and [Table B](../simplex-lists.md#8-inputs-of-the-parts-with-no-code) requires each seed to be fresh for one place and other uses of the key to sign in the same way. The vote is new: a peer signs its notarize vote only after the proposal. For a notarization, a node gets $`N - 2`$ signatures from its peers at 3,309 bytes apiece, and in each row they exceed the right half of the table by 3.6%.

## 4. Starved nodes

Take the network of [Lemma 3](votes.md#starved-nodes-lose-a-hop), in which corrupt parties run the honest code and only withhold. Here a vote of party $`j`$ is any signature that verifies under its key on one message $`m_j`$, which the proposal fixes and which no party but the leader signs before time $`-1`$. Each key comes from key generation on an independent uniform seed, and wrappers see only public keys and signatures. The $`n`$ keys are those of all parties, calls from time $`-1`$ on count as after the proposal, and time 2 is the fixed time.

**Proposition 4.**<sup>proof</sup> Let each party make at most $`s`$ fresh calls on its $`m_j`$, which is one in case D. The chance that a fixed victim is on time while the holders send it at most $`B`$ bits between times 0 and 1 is at most

```math
\binom{2f}{f-1} \cdot 2^{B+1} \left(s a \cdot 2^{-25{,}600}\right)^{f-1} + \zeta + \sum_{j} \mathsf{Adv}^{\mathrm{suf\text{-}cma}}_{\text{ML-DSA-65}}(\mathcal{F}_j),
```

where $`j`$ runs over the $`2f`$ slow and corrupt parties, and $`\mathcal{F}_j`$ plays the run once with the challenge key at $`j`$, against the signer of the case at hand, under any context strings and with $`H`$ as its oracle. Its time is that of all parties up to time 2, and it makes at most their $`Q`$ calls and the hidden calls under the other keys. Only this term limits time, and it is needed: a victim that finds a signing key from its public key signs for itself, with few calls of $`H`$ and no bits from the holders.

*Proof.* A victim that is on time outputs votes of $`f - 1`$ slow or corrupt parties other than the leader. If one of them is no output of a call on $`m_j`$, it is the forgery of $`\mathcal{F}_j`$. Else pass to the ideal run, and let fresh call $`k`$ of party $`j`$ on $`m_j`$ read strings that are drawn ahead for the pair $`(j, k)`$. Take the union over the $`f - 1`$ parties and one such call of each, and fix all but their strings. What each call returns, if it is made, is a function of its own strings, so each tuple has chance at most $`(a 2^{-25{,}600})^{f-1}`$. The strings are read from time $`-1`$ on. What slow parties send from then on lands too late. Corrupt parties reach only each other and the holders, from time 0 on. What a holder sends from time 1 on, or through another party, lands from time 2 on. A check of a signature reads only public values and $`H`$. So before time 2 the victim depends on the strings only through what holders send it between times 0 and 1, and each of at most $`2^{B+1}`$ contents fixes one tuple. $`\square`$

With $`sa \le 2^{26}`$, the first term is at most $`2^{-64}`$ for $`B`$ under 22,367 bytes at $`N = 25`$ and under 102,280 bytes at $`N = 100`$.<sup>[computed](../../code/calc/bounds/votes.py)</sup> That includes the deterministic signer with no limit on attempts. Holders send the same bits when nobody withholds, as in [Lemma 3 there](votes.md#starved-nodes-lose-a-hop).

## 5. What the premises are for

- *The bound on calls.* With $`2^{256}`$ calls $`P`$ finds $`\xi`$ from the public $`\rho`$, and computes each deterministic signature from no bits ([keys from seeds](aggregate.md#5-hedged-nonces)).
- *The hidden values.* A node that holds a peer's secret key computes its deterministic signatures, and its hedged ones from the 32 bytes of $`\mathit{rnd}`$ if a wrapper can send them. Signatures that a holder of $`\mathbf{s}_1`$ makes outside the signer are not counted as new.
- *One peer for each key.* Peers that share a seed return the same signature on one message, so one string serves for all.
- *New messages.* The deterministic signer repeats the bytes of an old message, which $`P`$ may hold already.

## 6. Lean and credit

[Fips204/Statement/Algorithms.lean](../../lean/Fips204/Statement/Algorithms.lean) states in Lean the FIPS 204 algorithms that section 1 cites. The random oracle, the ideal run and the results of this file are treated on paper only, and nothing in Lean corresponds to them.

FIPS 204 specifies the signers, how they derive nonces and the algorithms cited in section 1. [The bounds on votes](votes.md) is the source of the counts extended here.
