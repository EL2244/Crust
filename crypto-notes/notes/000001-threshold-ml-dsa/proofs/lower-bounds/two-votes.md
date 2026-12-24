# What a signature from the two votes of a view cannot avoid

What follows are lower bounds on turning the two votes of a consensus view into one stock ML-DSA-65 signature, accepted by the unmodified FIPS 204 verifier, without adding delay. Under a straight-line proof, each view that can open uses up a nonce. Locking the voters' keys adds $`(f+1)\lambda`$ bits per vote. Checking each vote is impossible without [a pin](seeds.md#when-every-share-needs-a-pin) or $`f\log(1/\varepsilon)`$ bits in the vote. With a long-term key, release must be gated by a test that no voter decides from its Shamir shares, and there must be a fallback.

Six such bounds follow, each paired with ways to circumvent it, and after them come three approaches to a long-term key. The design that meets the bounds is [Freshet](../../ideas/chain/freshet.md). Unless a mark links another file, computed figures are the output of [the script](../../code/calc/bounds/two-votes.py) and measured ones of [the toy](../../code/calc/bounds/two-votes-toy.py).

Throughout, a long-term key is called *lasting*.

## Model and results

$`N = 3f+1`$, $`T = 2f+1`$, $`f \ge 1`$. The adversary corrupts $`f`$ validators from the start and runs the network. Any $`T`$ notarize votes on one block form a *notarization*, and $`T`$ nullify votes a *nullification*, which skips the view. Honest validators keep the rules of [Simplex](../../references.md#chan-pass23) as Commonware runs it with rotating leaders, its default.

- **(R1)** One notarize vote per view, and none after a nullify vote.
- **(R2)** A finalize vote needs a notarization of its block, and follows no nullify vote and no sight of a second block.
- **(R3)** No nullify vote follows a finalize vote.
- **(R4)** Votes in a view follow a notarization or nullification of the view before.

Commonware's optimistic validation and pipelined handoffs, which a deployment can turn on, let notarize votes run ahead of the parent's certificate, and (R4) leaves them out. Votes may carry fields. A finalization is a stock signature on block and view, and voters call $`H`$ at its *point* $`(\mu, \mathbf{w}_1)`$. The *opening* of a view is the first moment at which the adversary can compute a point. $`\bar{\mathbf{A}} = [\mathbf{A} \mid \mathbf{I}]`$, and $`p`$ is the chance that an *attempt*, one nonce meeting one challenge, passes. Other letters are local to their section.

| | Claim | Mark |
|-|-|-|
| Theorem 1 | an opening that is not bound to the block bars straight-line proofs once $`p(f+1) \gt 1`$ | proof |
| Proposition 2 | it has a rewinding proof if $`\mathbf{w}`$ itself opens there and no rejection occurs | sketch |
| Theorem 3 | under a straight-line proof each view that can open spends one nonce, and about one is enough | proof; sketch |
| Theorem 4 | $`\mathbf{z}`$ stays closed below $`f+1`$ honest finalize votes; a lock on keys costs $`(f+1)\lambda`$ bits per vote | proof; the count in (b) estimated, at generic points |
| Theorem 5 | a check of each vote needs pins, or $`f\log(1/\varepsilon)`$ bits in the vote and twice that at each receiver; to assemble from $`T`$ payloads with $`f`$ false, by a short list of candidates from the payloads alone, a payload carries about the entropy of $`\mathbf{z}`$ | proof |
| Theorem 6 | $`f+1`$ whole states give the key if a view that one of them leads has one nonce, at any degree | proof |
| Theorem 7 | a lasting key needs a release on a test, which no voter decides from its Shamir shares, and then a fallback | proof from cited bounds |

[Lean](../../lean/Freshet/Main.lean) proves the following:

- Theorem 4(c), for values that are linear in the secrets;
- Theorem 5(b), where $`h`$ is the min-entropy of a vote conditioned on every value of the public data, $`f`$ states and $`2f`$ other votes;
- Theorem 7(c);
- the counting steps inside Theorems 1 and 3(a).

These proofs do not model a simulator. In Lean, the many-view statement of Theorem 1 assumes that $`\varepsilon`$ bounds the fork given each history of counts, and it also adds $`(J-1)\varepsilon/\delta`$ to the coin's chance.

## 1. An opening that is not bound to the block

Call the opening *unbound* if $`f+1`$ honest notarize votes bring it about, whatever blocks they name. Let the first attempt of the view have one nonce for all blocks: its commitment for block $`B`$ is $`\mathbf{W}_B = \mathbf{w} + \bar{\mathbf{A}}\mathbf{u}_B`$ with public $`\lVert\mathbf{u}_B\rVert_\infty \le \nu`$. This covers a padded $`\mathbf{w}`$, a coin that shifts $`\mathbf{w}`$, and a salt in the message.

**The watcher.** In each of $`V`$ views that it leads, this adversary shows $`J \le f+1`$ blocks to $`f+1`$ honest validators. It computes the $`J`$ points, and stops if two challenges agree. It draws $`j`$ uniformly and shows $`B_j`$ to the other $`f`$. With the corrupt votes $`B_j`$ is notarized, and the $`f+1`$ or more honest validators that saw $`B_j`$ alone finalize it. The view *counts* if the first attempt is answered with $`\bar{\mathbf{A}}\bar{\mathbf{z}} = \mathbf{W}_{B_j} + c_j\mathbf{t}`$ and $`\lVert\bar{\mathbf{z}}\rVert_\infty \le \gamma_1 - \beta`$. In the protocol each view counts with chance $`p`$.

**Theorem 1.** Let a classical simulator play the honest side from $`(\mathbf{A}, \mathbf{t})`$ alone, program any oracle, run the watcher once and not read its coins. Let $`\varepsilon`$ bound the chance that a program which runs it with one fork finds $`\mathbf{x} \ne 0`$ with $`[\bar{\mathbf{A}} \mid \mathbf{t}]\mathbf{x} = 0`$ and $`\lVert\mathbf{x}\rVert_\infty \le 2(\gamma_1-\beta+\nu)`$. For any $`\delta \gt 0`$ and $`a \gt 1/J + \delta`$, at least $`aV`$ views count with chance at most

```math
2^{-V D(a \Vert 1/J + \delta)} + V(J-1)\varepsilon/\delta,
```

where $`D`$ is the relative entropy of two coins in bits.

*Proof.* Fix a view and the simulator's state at the draw. Let $`p_j`$ be the chance that the view counts given $`j`$, and $`S = \sum p_j`$. Copy the state and go on with a uniform pair $`j \ne j'`$. If both count, the difference of the two equations is such an $`\mathbf{x}`$, with last entry $`c_{j'} - c_j \ne 0`$. So $`\mathbb{E}\sum_{j\ne j'}p_jp_{j'} \le J(J-1)\varepsilon`$, and the sum is at least $`S(S-1)`$. By Markov's inequality $`S \gt 1 + J\delta`$ has chance at most $`(J-1)\varepsilon/\delta`$. Otherwise the view counts with chance at most $`1/J + \delta`$ given the past, and the Chernoff bound applies. $`\square`$

When $`\mathbf{t}`$ is uniform, $`\varepsilon`$ is MSIS with one extra column, at the same bound as in ML-DSA-65, widened by $`2\nu`$. Replacing the uniform $`\mathbf{t}`$ with the true one brings in one MLWE term. If only $`\mathbf{w}_1`$ opens, the bound is 1,448,962, matching the instance that forking produces from SelfTargetMSIS. A reduction to the stock signer that does not program $`H`$ fares no better. The signatures it shows are answers of its signer ([shown signatures](reductions.md#shown-signatures)). Under a regular matrix, answers like these share or hit a given $`\mathbf{w}_1`$ with chance at most $`2^{-6142}`$ in each attempt of the signer's loop ([Lemma E](reductions.md#a-fresh-point)). Up to small terms, $`S \le 1`$ once more. A straight-line proof for quantum queries must serve the watcher too, whose calls are classical. So the theorem bars it, with $`\varepsilon`$ read for quantum programs, if its simulator keeps a classical state on such calls, as one that samples and reprograms a table does. A quantum state at the draw cannot be copied, and neither this theorem nor Theorem 3(a) covers a simulator that holds one.

**Table 1.** Bits that a straight-line proof loses in each view of the watcher at $`J = f+1`$, and the number of views that lose 128 bits <sup>[computed](../../code/calc/bounds/two-votes.py)</sup>.

| $`p`$ | $`N = 4`$ | 10 | 25 | 100 |
|-|-|-|-|-|
| 0.99 (no rejection) | 0.9; 140 | 1.9; 68 | 3.1; 42 | 5.0; 26 |
| 0.59 (one scalar test) | 0.02; 5,447 | 0.4; 343 | 1.0; 133 | 2.0; 63 |
| 0.186 (public tests) | none | none | 0.03; 3,668 | 0.3; 444 |

The table reads the first term of Theorem 1 at $`a = p`$ and $`\delta \to 0`$. At $`\delta = 2^{-10}`$ the counts of views rise by under 4%, and the second term is $`2^{17}\varepsilon`$ to $`2^{25}\varepsilon`$. At this $`\delta`$ it stays under $`2^{-128}`$ in every cell for $`\varepsilon \le 2^{-153}`$, where the program does up to twice the simulator's work. A larger $`\varepsilon`$ caps the proved loss at $`\log_2(\delta/(V(J-1)\varepsilon))`$ bits. In the protocol at least $`pV`$ views count with chance 0.47 to 0.77, which takes up to 1.1 bits off the loss. <sup>[computed](../../code/calc/bounds/two-votes.py)</sup>

No attack we know of exploits the unbound opening. The ROS attack ([Benhamouda et al., 2021](https://eprint.iacr.org/2020/945)) works only when many choices are open at the same time. Honest validators here have two ways of leaving a view. A notarization makes the choice. After a nullification, (R2) and (R3) guarantee that the view never collects $`f+1`$ honest finalize votes, and so it is never answered.

Under (R4), the gain from [sums of open sessions](open-sessions.md) is small. Assume that a view opens at no fewer than $`f+1`$ honest notarize votes, and that until then nobody queries its points. A notarization holds $`f+1`$ of the $`2f+1`$ honest votes. Together with (R1) and (R2), this means that only the $`J \le f+1`$ blocks named by the first $`f+1`$ honest votes can be notarized and answered.

Let $`m`$ views be open concurrently. Querying $`H`$ at a summed commitment fixes the views in the sum, their signs and the sum's public shift. The chance that such a query succeeds is at most $`J^m2^{-225.34}`$ <sup>proof, for this attack</sup>, because no challenge in the set $`B_\tau`$ of challenges has chance above $`1.001/\lvert B_\tau\rvert`$ ([the model of rounds](rounds.md#1-the-model)). If the query comes before the last view of the sum opens, the challenges of that view are fresh for it. If it comes later, it is fresh against at most $`J^m`$ sums.

(R4) gives $`m = 1`$, and the chance is then $`2^{-220}`$ at $`N = 100`$. It is below $`2^{-192}`$ while at most six views are open at $`N = 100`$, or at most ten at $`N = 25`$. A counting estimate points the opposite way. If the target is shifted by $`\mathbf{t}`$ times the mean of the lists, lists of $`J`$ entries contain a solution within $`2^{192}`$ queries from about 150 views at $`N = 100`$ and 265 at $`N = 25`$ <sup>[estimated](../../code/calc/variants/freshet_open_views.py)</sup>. No bound of ours covers more than six or ten open views. Early votes spanning 256 or 1,024 views would exceed both counts.

Choosing among blocks raises the leakage of an unrejected key at one root, and which root is up to the leader. If the $`J`$ values $`\lvert c(\zeta)\rvert^2`$ at a complex root $`\zeta`$ of $`X^{256}+1`$ are taken to be independent exponentials, the largest is $`1 + 1/2 + \dots + 1/J`$ times their mean: 2.83 at $`N = 25`$ and 4.12 at $`N = 100`$. With sampled challenges the ratios are 2.81 and 4.05 <sup>[measured](../../code/calc/security/attacks-bounds-averaging.py)</sup>. Summed over all roots the powers are fixed, so the other roots leak 1 to 2% less. A proof that bounds the worst root suffers from this choice. Recovery of the whole key by rounding is no quicker.

*Ways round.* There are four.

- Use [a salt behind a lock that only a quorum of votes on one block opens](../freshet.md#3-unforgeability) to bind the opening to the block, so that the opening stops being unbound.
- Lower $`p`$ to $`1/(f+1)`$ through a hidden coin, which needs $`p(f+1)`$ times as many attempts. The condition $`p(f+1) \gt 1`$ no longer holds, and as with [Rime](../../ideas/test-split/stretching-local-rejection.md#private-choice-among-several-challenges), the bound is met.
- Mix in hidden nonces through a *binder* (hashed digits that move the commitment as a binding factor does), after which the blocks no longer share one nonce.
- Rely on a rewinding proof, which is not in the class of straight-line proofs.

**Proposition 2 (rewinding; sketch).** Let $`\mathbf{w}`$ lie under a hashed pad whose seeds the opening shows, and let no rejection occur. Then a classical proof exists for an unbound opening.

*Argument.* At the $`(f+1)`$-th honest notarize vote the simulator knows the $`J \le f+1`$ blocks named so far, and any block that is notarized later is among them. It guesses $`j^\ast`$, draws $`(c, \bar{\mathbf{z}})`$, sets the pad to fit $`\mathbf{w} = \bar{\mathbf{A}}\bar{\mathbf{z}} - c\mathbf{t}`$ and programs the point of $`B_{j^\ast}`$. It runs until an honest validator first holds a notarization or a nullification. It keeps the run if $`B_{j^\ast}`$ was notarized, keeps it with chance $`1/J`$ after a nullification, and else rewinds. With the true key each run is kept with chance exactly $`1/J`$, so kept runs have the real distribution. Windows do not nest: by (R4) no later view opens inside one, and an earlier view that opens inside it was nullified, so it needs no answer.

The key's leakage budget must cover all runs, and so must the work at which the assumptions are taken. In the mean the simulator's time and calls of $`H`$ are up to $`f+1`$ times the adversary's, 5.1 bits at $`N = 100`$. A cap of $`89J`$ runs on a view adds $`2^{-128}`$ for each view and bounds them by $`89(f+1)`$ times, 11.6 bits.<sup>[computed](../../code/calc/terms/sums.py)</sup> Under rotating leaders, a view uses $`(N - f + f(f+1))/N`$ runs on average: 1.9, 3.6 and 11.9 at $`N = 10`$, 25 and 100 <sup>[computed](../../code/calc/bounds/two-votes.py)</sup>. In return, a plain [Varve](../../ideas/seeds/varve.md) suffices, with:

- 32 bytes per vote;
- a public check of each vote;
- $`T`$ short keys in the notarization.

The proof is limited in three ways. Quantum queries are outside its reach. Early votes in a span of views are not covered. And it fails if $`\mathbf{w}`$ is public in advance, because the planted challenge then cannot be drawn a second time.

## 2. Skipped views spend nonces

**Theorem 3.** (a) Let $`R`$ views in a row draw their attempts from $`n`$ nonces in all, each with commitments that differ by public short shifts as in section 1. A watcher draws $`j \le R`$, lets each view open, has the first $`j - 1`$ nullified and finalizes view $`j`$. It stops if a nonce meets one challenge twice. For a simulator as in Theorem 1, view $`j`$ is answered with chance at most $`n(1/R + \delta)`$, outside an event of chance $`n(R-1)\varepsilon/\delta`$. In (b) and (c) let a view open at $`f+1`$ honest notarize votes on one block and at no fewer honest votes. (b) For $`f \ge 2`$, a corrupt leader makes its view open and end in a nullification on timely links, with no evidence. (c) If $`T`$ nullify votes each sign "I cast no notarize vote", the view never opens. (d) (sketch) With an opening that is bound to the block, lists of $`K`$ attempts, and all fields of the finalize vote behind a lock of the view, a simulation exists in which a skipped view spends its first attempt alone. It does not bound forgeries on skipped blocks (see below).

*Proof.* (a) Follow the run that skips every view. Let $`q_{i}`$ be the chance, at the state after view $`i`$ opens, that finalizing it gives an answer on a fixed nonce. For $`i \lt i'`$ fork there: one copy finalizes $`i`$, and the other skips to $`i'`$. Two answers on one nonce have distinct challenges, so $`\mathbb{E}q_iq_{i'} \le \varepsilon`$. Let $`m`$ be the mean of $`S = \sum_iq_i`$ given the start. Then $`m(m-1) \le \mathbb{E}S(S-1)`$, so $`m \le 1 + R\delta`$ outside the stated event. The run with index $`j`$ agrees with this run until view $`j`$ opens, so the nonce answers with chance $`m/R`$. Sum over nonces.

(b) It shows a block to $`f+1`$ honest validators, and the other corrupt ones keep their votes back. Honest validators see $`f + 2 \lt T`$ votes at $`f \ge 2`$, the leader's among them, and time out, while the adversary holds $`T`$.

(c) $`f+1`$ of the signers are honest, and by (R1) they never notarize. So at most $`f`$ honest notarize votes exist.

(d) Let the list move on by one place after a skipped view. The simulator draws one position $`I`$ of the first pass for a whole run of skipped views, and plants a challenge on place $`I`$ of each list. These nonces are distinct, and $`I`$ has the right distribution in the view that ends the run. Skipped views show only programmed hash values and closed locks. All planted nonces lie at or before the one that is answered, and leave with it. Rejections before place $`I`$ are simulated as in the signer's own proof. A commitment that was fitted to the challenge of a skipped view comes back among them, and once MLWE has removed the key it looks like a fresh one, by smoothing or by MLWE on its mask. $`\square`$

This means that lists signing with chance $`1 - (1-p)^K`$ need about one new nonce for each view that can open, and (d) is close to that. In its stated form, (d) makes the last view reveal $`I`$, which allows a forger to aim at a planted point of a skipped view. [Swapping positions between neighbouring views](../freshet-lasting.md#5-a-variant-a-skipped-view-spends-one-attempt) fixes this if the chance of a pass barely varies across views. Doing so loses about 4 bits in the reduction and adds one attempt after a run of skips.<sup>sketch</sup>

When leaders rotate, (b) uses $`N/(N-f) \approx 1.5`$ nonces per final block. As long as no block becomes final, a slow network spends a nonce on every view, and no supply of nonces lasts. The scheme therefore needs the fallback certificate of Theorem 7(d) for this case.

Part (c) puts the nonces of silent leaders back into use if a later block carries the certificate and in doing so fixes the index for everyone. Since up to $`f`$ honest votes may already have been sent, the opening must belong to the view, and a nonce that comes back receives the fresh opening of its new view.

Theorem 3(a) also admits a reading as an attack. With $`R`$ listings, a forger that holds a table of hashed messages has $`R`$ tries at a match among $`2^{225.35}`$ challenges. Up to $`R = 2^{33}`$, the attack costs more than $`2^{192}`$. (a) rules out straight-line proofs, then, but exhibits no break. The answers that a supply of nonces can give are bounded in [Linear votes](linear-votes.md) (Theorem 1).

## 3. The response stays closed, and what a lock costs

**Theorem 4.** (a) If $`f`$ states and $`f`$ honest finalize votes give the signature, a skipped block gets a finalization. (b) Let votes show points of polynomials of degree $`2f`$ that hold $`k`$ coefficients of $`\mathbf{z}`$ each. Then $`2f`$ points leave one free value per polynomial, and a search over $`q`$ values keeps about $`q(2b/q)^k`$ false candidates at generic points, for $`\lvert z\rvert \le b`$ (the count is heuristic). (c) Let each voter hide its payload under a key that it knows. Let any $`T`$ votes and the public data give these voters' keys, and let $`f`$ states and $`f`$ further votes leave each other key $`\lambda`$ bits of entropy. Then a vote has entropy $`(f+1)\lambda`$ given the public data and $`2f`$ other votes, or $`f\lambda`$ if the receiver uses its state.

*Proof.* (a) Show the notarization to $`f`$ honest validators, who finalize. The other $`f+1`$ time out and nullify with the corrupt ones, and a sibling becomes final. (b) Interpolate. (c) Let $`S`$ be $`2f`$ voters and $`i_1, \dots, i_{f+1} \in S`$. For each $`a`$ take $`f`$ parties of $`S`$ that include $`i_1, \dots, i_{a-1}`$ and not $`i_a`$. Their states give their votes and keys, so key $`i_a`$ has entropy $`\lambda`$ given the votes of $`S`$ and the earlier keys. By the chain rule the $`f+1`$ keys have $`(f+1)\lambda`$, and one more vote removes it. A receiver in $`S`$ takes one place among the $`f`$. $`\square`$

For a Gaussian $`\mathbf{z}`$ with standard deviation 39,000, truncated at six standard deviations, the count in (b) is:

| $`k`$ | 5 | 7 | 9 |
|-|-|-|-|
| six deviations | 4.6 | 0.014 | $`2^{-14.5}`$ |
| the verifier's own bound | 257 | 4 | 0.06 |

<sup>[computed](../../code/calc/bounds/two-votes.py)</sup>

When $`k`$ is smaller, publishing $`\mathbf{w}`$ leaves an LWE instance of dimension $`1280/k`$ with small noise. That instance is not estimated here, so only $`k = 1`$ is counted as closed. At lower degrees, $`\mathbf{z}`$ can be read off directly.

The [quorum lock](../../specs/quorum-lock.md) has key size $`\lambda = 207`$, and at that value its rows meet (c) with equality. A vote that is a short key, which a hash then expands, escapes (c). If every voter draws its key independently, the lock hashes no other secret, and such votes reveal all $`N`$ keys, then the public data has to carry $`f`$ times that entropy ([the set-up pays](seeds.md#the-set-up-pays-for-each-view), read for the vector of keys).

Payloads are bounded from below separately. Assume no rejection, and a proof that adds up the leakage of 1,024 views, view by view, to one bit in all. The $`f+1`$ honest votes then carry 2,019 bytes between them. With exact key-free simulation at $`p = 0.59`$, the figure is 2,278 bytes ([signer bytes](../../ideas/walls/signer-bytes.md#exact-key-free-simulation)). The bound does not cover proofs that bound the joint leakage of an unrejected key, or assemblers that read $`\mathbf{t}`$ or $`\mathbf{w}`$, so its row in Table 2 is a reference figure that does not constrain any design here.

**Table 2.** Bytes per view, at $`\lambda = 207`$, $`\varepsilon = 2^{-46}`$ (two values mod $`q`$) and no rejection <sup>[computed](../../code/calc/bounds/two-votes.py)</sup>.

| | $`N = 4`$ | 10 | 25 | 37 | 100 |
|-|-|-|-|-|-|
| lock in a vote, or | 52 | 104 | 233 | 337 | 880 |
| lock in a public table | 52 | 311 | 1,863 | 4,037 | 29,032 |
| payload of a vote | 1,010 | 505 | 224 | 155 | 59 |
| private check: vote; each receiver | 6; 12 | 18; 35 | 46; 92 | 69; 138 | 190; 380 |

*Workarounds.* Each of the two options that follow sidesteps the lock on voters' keys from (c).

- Send whole shares of degree $`2f`$ in the clear (3,680 bytes, no spare point). No payload is then hidden under a key.
- Assign one ML-KEM-1024 key to each view, the approach of [Varve keys](../../ideas/seeds/varve-keys.md). The key must be in a form released by finalize votes only, and that form is not given. In this way the payloads lie under one key for the view, not under a key for each voter, and each vote is 1,600 bytes.

## 4. Exactly $`T`$ votes, $`f`$ of them false

Let $`x`$ be what a quorum opens (a salt, keys or $`\mathbf{z}`$), and let $`f`$ states and $`f`$ votes leave it $`h`$ bits of min-entropy.

**Theorem 5.** (a) An assembler that returns $`x`$ from any $`T`$ strings of which $`f`$ are arbitrary opens $`x`$ at the first honest vote. (b) Let receiver $`r`$ judge each vote alone, from public data and its state, pass true votes, and pass a false one with chance at most $`\varepsilon`$ against unbounded cheaters. Put $`\varepsilon' = \varepsilon + 2^{-h}`$. Then its state holds $`2f\log(1/\varepsilon')`$ bits for the view, and a vote has $`h + f\log(1/\varepsilon')`$ bits. With no state, $`\varepsilon \ge 1 - 2^{-h}`$. (c) Let any $`f`$ payloads be independent of $`\mathbf{z}`$. Let an assembler form $`\ell`$ candidates from $`T`$ payloads alone, with $`\mathbf{z}`$ among them whenever $`f+1`$ of the payloads are true, and pick one by any test. Then $`\ell \ge 2`$, and each payload has at least the entropy of $`\mathbf{z}`$ less $`\log\ell`$ bits. If payloads are linear over $`\mathbb{Z}_q`$ in $`\mathbf{z}`$ and uniform coins, and a linear map gives $`\mathbf{z}`$ from each set of $`f+1`$ true ones, then each payload has 1,280 values.

*Proof.* (a) The adversary adds its $`f`$ true votes and $`f`$ strings of zeros, and runs the assembler with a corrupt receiver's state. This is the efficient form of [the bound on pins](seeds.md#when-every-share-needs-a-pin).

(b) Let $`i`$ be corrupt with a set $`D`$ of at most $`f-1`$ others, and let $`S \ni r`$ be at most $`2f`$ other voters, $`D \subset S`$. It draws a vote from the distribution of its true vote $`V_i`$ given public data, the states of $`D`$ and the votes of $`S`$, apart from its true state. By the log-sum and Jensen inequalities ([Simmons's bound](https://doi.org/10.1007/3-540-39568-7_32)) this passes with chance at least $`2^{-I}`$, where $`I`$ is the information between $`V_i`$ and the state of $`r`$ under these conditions. It is true with chance at most $`2^{-h}`$. So $`I \ge \log(1/\varepsilon')`$. The chain rule over $`2f`$ voters with $`D`$ empty gives the state. The chain rule over $`f`$ receivers, each joining $`D`$ in turn, leaves $`h`$ and gives the vote.

(c) Take two disjoint sets $`D_1`$ and $`D_2`$ of $`f`$ voters, and one more voter $`i`$. One value of the payload of $`i`$ occurs with two values of $`\mathbf{z}`$. Take the payloads of $`D_1`$ from a run with the first and those of $`D_2`$ from a run with the second, and both values must be candidates. Now let $`D_2`$ send zeros. The payloads of $`D_1`$ leave $`\mathbf{z}`$ all its entropy, and with that of $`i`$ they leave at most $`\log\ell`$ bits, so the payload of $`i`$ carries the difference. In the linear case the differences of values of $`\mathbf{z}`$ span $`\mathbb{Z}_q^{1280}`$, so both premises extend to any vector $`\mathbf{x}`$ in its place. By independence some coins make the payloads of $`D_1`$ zero for $`\mathbf{x}`$. The linear map then reads $`\mathbf{x}`$ from the payload of $`i`$ alone, so it maps this payload onto 1,280 dimensions. $`\square`$

A row that is checked at a secret point of the receiver meets (b). Such a check is Rabin and Ben-Or's [information checking](../../references.md#pw-check-vectors). Comparable bounds are known in two related settings:

- secret sharing with cheaters ([Carpentieri, De Santis and Vaccaro, 1993](https://doi.org/10.1007/3-540-48285-7_10), EUROCRYPT);
- authentication codes in which each receiver verifies the message independently while the others collude ([Safavi-Naini and Wang, 1999](../../references.md#snw99)).

[Wang, 2008](https://eprint.iacr.org/2008/213) treats commitments based on such codes, where the sender may side with the colluders, and its Theorem 2 (given without proof) bounds the opening and the key of each receiver separately. Part (b) does the same for the vote and the state. Any check of single votes is within its scope, and the state is counted across $`2f`$ voters.

Public checks work only with computational pins, [a separate one for each share](../../ideas/seeds/seeds.md). Hash pins do the job for values that open whole, for example a plain seed or an unbound lock. For a share that is bound to the block, the only option we know of is one pin for each bit of its digest.

Whole shares of degree $`f`$ satisfy the premises of (c), and each set of $`f+1`$ payloads gives one candidate. The Gaussian $`\mathbf{z}`$ from section 3 carries 17.3 bits in each coefficient, equivalent to 963 values mod $`q`$. If a share packs the five polynomials into three or fewer, it holds 768 values at most. An assembler that uses $`\mathbf{t}`$ and $`\mathbf{w}`$ only to test its candidates thus needs $`2^{4{,}000}`$ candidates to assemble from $`T`$ such shares with $`f`$ false <sup>[computed](../../code/calc/bounds/two-votes.py)</sup>.

For fewer than 1,280 values, the gain is due to shortness. According to the count in Theorem 4(b), a search recovers 12 coefficients from 11 shared values, which makes 1,174 values enough. We sampled 1,000 uniform maps taking 12 coefficients to 11 sums. A full search of the kernel showed that 767 of them leave a unique candidate for every $`\mathbf{z}`$ within the verifier's bound. Maps from 10 coefficients to 9 sums give 17 of 1,000, so 1,152 values also suffice. With one value covering two coefficients, the search left about 26,000 false candidates standing at six deviations, and 131,000 at the verifier's bound <sup>[measured](../../code/calc/bounds/two-votes-toy.py)</sup>. Part (c) does not cover an assembler that computes with $`\mathbf{A}`$, $`\mathbf{t}`$ and $`\mathbf{w}`$. Such an assembler could treat the unsent coefficients as an LWE instance with small noise and solve for them, and how many it can recover is not estimated here.

Assembly is not excluded by part (c). For degree $`f \ge 2`$, the votes are unable to identify their cheaters ([linear votes](linear-votes.md), Theorem 3); under MSIS, however, a unique response fits. The receiver tries each of the $`\binom{2f}{f}`$ sets that include its share, and checks every set first on 12 private random rows of $`\mathbf{A}\mathbf{z} \approx \mathbf{w} + c\mathbf{t}`$. At $`N = 25`$ that is 12,870 sets; at 37 it is 2.7 million, and at 100 it is $`2^{62.6}`$.

We ran this search at $`f = 8`$, taking the sets in a private random order and testing each row at the verifier's bound. For each of the following three lies, every one of 200 runs made one full test:

- uniform payloads;
- one moved coefficient;
- a rival polynomial through $`f`$ true points.

Against these rows, liars can do better. One such lie uses multiples of a vector that $`\mathbf{A}`$ maps to zero on 1,279 of its 1,536 rows. Over 400 runs, the search needed 900 ± 110 full tests on average against this lie, and 12,121 at most; over a whole walk, 1,800 ± 200 false sets passed the rows. With 24 private rows drawn jointly from $`\mathbf{z}`$ and $`\mathbf{A}\mathbf{z}`$, this lie and the moved coefficient each needed one full test in every one of 200 runs. These lies are purely linear-algebraic, and the runs are uninformative about other lies. Yet with any lie, a walk ends after 12,870 full tests. A shortness-only test, run 40 times against each lie, did not eliminate 1,550 to 1,720 false sets under the second lie or 6,500 to 7,300 under the third. None of them survived the full test <sup>[measured](../../code/calc/bounds/two-votes-toy.py)</sup>.

*Workaround.* Treat cheaters as silent, which forgoes assembly from exactly $`T`$ votes with $`f`$ false. Following [online error correction](../../references.md#oec), the receiver waits for $`T`$ true votes and identifies the rest at that point. Beyond the delay of $`f`$ silent validators, this adds none. It deviates from [Commonware's written contract](../../specs/commonware-interface.md#3-the-five-demands), which says that a verified quorum assembles.

## 5. Stolen states

**Theorem 6.** An adversary with $`g \lt T`$ whole states, vote keys included, has $`r(g) = \lfloor(N-g)/(T-g)\rfloor`$ blocks finalized in a view that one of these parties leads. So such a view whose material gives the key after $`K+1`$ answers is lost once $`r(g) \gt K`$, at any degree of sharing and behind any lock that opens on agreement. At $`K = 1`$ this is $`g = f+1`$.

*Proof.* Show each of $`r(g)`$ groups of $`T - g`$ honest validators a block of its own, and add $`g`$ votes of each kind. $`\square`$

The largest $`g`$ with $`r(g) \le K`$ is:

| $`N`$ | values of $`K`$ | largest $`g`$ |
|-|-|-|
| 25 | 1, 2, 3, 9 | 8, 12, 14, 16 |
| 100 | 1, 2, 3, 34 | 33, 50, 55, 66 |

<sup>[computed](../../code/calc/bounds/two-votes.py)</sup>

We executed the attack on Freshet's code, which has $`K = 1`$. In one view, the count of finalized blocks agreed with $`r(g)`$:

| $`N`$ | $`g`$ | blocks finalized |
|-|-|-|
| 25 | 8, 9, 12, 13, 14, 15, 16 | 1, 2, 2, 3, 3, 5, 9 |
| 100 | 33, 34, 50, 51, 55, 56, 66 | 1, 2, 2, 3, 3, 4, 34 |

Starting at $`g = f+1`$ a forgery followed, and at $`g = f`$ none did <sup>[measured](../../code/experiments/attacks-varve-freshet/outcomes/freshet-whole-states.txt)</sup> ([test](../../code/experiments/attacks-varve-freshet/tests/stores_records.rs)). From $`f+1`$ onward, BLS forks as well, though only among blocks that carry an honest vote; reconstructing its key takes $`N - f`$ shares.

Several nonces in one view must be mixed, since an attacker can grind a hashed index that selects one of them. Two nonces leak the key [modulo the difference of their hashed weights](../two-nonce-token.md#2-two-answers-on-one-token). With $`K`$ nonces under random monomials, $`r`$ answers leak about $`r(K-1)/(K-r)`$ times as much as one answer, exactly so at $`r = 1`$. A straight-line proof plants them in every view. At $`K = 2(f+1)`$ dealing grows, and the key's lifetime falls by a factor of 17 at $`N = 25`$ and 67 at $`N = 100`$ <sup>[measured at narrower widths](../../code/calc/security/attacks-bounds-averaging.py)</sup>.

Degree $`2f`$ is useful against memory reads that miss the vote keys. Lists then fix one block in each view, and the key withstands up to $`2f`$ reads after the [set-up](../../ideas/seeds/seed-forms.md) when shares are whole and each is checked.

## 6. A lasting key

**Theorem 7.** (a) If $`T`$ valid finalize votes always open $`\mathbf{z}`$, least squares gives the key after about $`2^{29.7}`$ views with $`\mathbf{w}`$ open under noise of width 24,500, and about $`2^{35}`$ with $`\mathbf{w}_1`$ alone and uniform low bits. (b) On Shamir shares with uniform upper coefficients, no voter can decide the test from its shares. (c) Let the votes open $`\xi = \langle\phi(c), \mathbf{e}\rangle`$ for prepared secrets $`\mathbf{e} \in \mathbb{F}^n`$ and any public map $`\phi`$, and release exactly when $`\xi = 0`$. If there are states $`\mathbf{e}_1, \dots, \mathbf{e}_m`$ and challenges $`c_1, \dots, c_m`$ such that $`\mathbf{e}_a`$ releases on $`c_b`$ exactly when $`b \le a`$, then $`n \ge m - 1`$. (d) $`K`$ independent attempts fail together with chance $`(1-p)^K`$, so "any $`T`$ valid votes assemble" holds only with a fallback certificate.

*Proof.* (a) and (b) are Theorem 2 of [linear votes](linear-votes.md), since a lock on agreement filters nothing. (c) $`\phi(c_1), \dots, \phi(c_a)`$ are orthogonal to $`\mathbf{e}_a`$ and $`\phi(c_{a+1})`$ is not, so each of $`c_2, \dots, c_m`$ raises the span. (d) By (a) $`p \lt 1`$. $`\square`$

At five views each second, the bound in (a) works out to 5.6 years. The biggest budget in [Whiteout](../whiteout.md#2-assumptions), which is 5.9 million equations at full noise, covers two weeks. Part (b) does not apply to replicated *pieces* (short parts, each known to its maker) with local rejection, as used in Rime, and these work for $`N = 4`$.

In a threshold test, the sets of accepted challenges are nested. For that reason, part (c) demands one secret fewer than there are thresholds that challenges tell apart. In the case of [the range test](reductions.md#a-linear-lock-is-long), a linear lock for nine values has no fewer than $`3.42q`$ rows, at one error in 10,000. A linear release is possible nonetheless: the [product-form test](../product-form-test.md#1-the-test) has 1,529 prepared values, and its sets are not nested.

The number of attempts $`K`$ that it takes to reach a given chance of failure is:

| $`p`$ | 1% | $`2^{-20}`$ | $`2^{-40}`$ |
|-|-|-|-|
| 0.59 | 6 | 16 | 32 |
| 0.186 | 23 | 68 | 135 |

Every attempt places a share of $`\mathbf{z}`$ in the vote, unless the first pass is selected under encryption or shares move in advance into tables under hashed keys.

Three approaches to a lasting key come next; the first and the third have one step in common.

For a polynomial $`\Psi`$ of degree $`f`$ over $`\mathbb{F}_{P^5}`$, party $`i`$ knows $`\Psi(i)`$ and hides its share of $`\mathbf{z}`$ under it. Two further uniform polynomials of this kind, $`\Xi`$ and $`\Xi'`$, have all their coefficients shared. The votes open $`\xi`$, $`\Psi + \xi\,\Xi`$ and $`\xi\,\Xi'`$, and apart from the verdict $`\xi`$ must reveal nothing. If a binder is used, $`\xi`$ is a bit. In the product form, $`\xi`$ equals the value of the test multiplied by a fresh shared factor, which is uniform in $`\mathbb{F}_{P^5}`$ and hence zero with chance $`P^{-5}`$. The bare value depends on the key, which is why the factor cannot be omitted.

On a pass ($`\xi = 0`$), $`\Psi`$ is revealed; on a rejection, $`\Xi'`$ is revealed, and its points open the next attempt. In the quorum lock, a voter's row is tested against the columns of the others. Here that test cannot be used, because a column would reveal the secrets behind $`\xi`$; the products of each secret with $`\Xi`$ and $`\Xi'`$ are prepared in advance at low degree instead, and they decode behind the view's lock in the same way as $`\mathbf{z}`$.

- **Binder.** A token of narrow dealt columns for each view gives $`c`$ at the notarize vote, which opens $`v`$ under a lock bound to the block. Here $`v`$ is the masked value of [the scalar test](../../ideas/test-hidden/one-scalar-test.md#computing-the-accept-bit-with-one-masked-opening), $`P`$ its prime and $`b`$ its accept bit. A notarization holds $`T`$ signed points of $`v`$ that fit degree $`f`$. Then $`\xi = 1 - b`$ is linear in the cells of the mask. The proof is open: it would guess one of $`Q_h`$ offers and be classical, and it has no proved margin. Gyre's masks cannot ride here: a binder moves $`\mathbf{w}`$ after the message, and [rounding becomes public](reductions.md#a-binding-factor-that-the-proof-sets).
- **Encryption.** After the salt each validator computes $`b`$ and selects the first pass on ciphertexts, and votes a share of the decryption under dealt noise, as in robust Graupel. On Graupel's evaluator, which does not bootstrap, [the bit](../../security/generator-lock.md#4-alternatives) takes 40 to 43 more levels and some 330 products for one ciphertext of test values. The modulus would pass 2,150 bits, where the largest ring with its slots bears about 1,860 at the bits per dimension of Graupel's ring, and the products would take about half a minute of one core.<sup>estimated: [levels and time](../../code/calc/security/generator-lock-budget.py), [the ring](../../code/calc/security/generator-forms.py)</sup> A scheme that bootstraps avoids the depth, but needs keys of its own and an exact bit, since an error in the bit depends on the key of the encryption.<sup>sketch</sup> Selection adds further levels. This work lies between notarization and finalize vote, so it delays finality by several views.
- **Product form.** A bound salt, then one linear opening. On Moulin's key, with an exact Gaussian nonce at the widths of its small parameter set, it passes with 0.25 at a tail cut of $`2^{-130}`$ and 0.31 at $`2^{-70}`$ ([Table 1 on the test](../product-form-test.md#4-what-the-test-costs)).<sup>[computed](../../code/calc/obstacles/product_form.py)</sup> Its preprocessing is an ideal step, for which no protocol is written.

Under encryption the preparation is that of robust Graupel. It therefore stands on rung 4b of the [map's ladder](../../map.md), a premise with no known reduction to a studied problem. The binder and the product form can take their nonces from [robust packed batches](../../ideas/test-hidden/robust-packed.md). With $`f`$ validators absent, such a batch costs 3.8, 5.0 and 8.5 times as much as with all present, at $`N = 25`$, 37 and 100 <sup>[computed](../../code/calc/variants/robust_packed_costs.py)</sup>.

## 7. Remarks, credit and open points

*Consent at the finalize vote.* A forgery may occur at a programmed point whose view never opened $`\mathbf{z}`$. If the simulator knows a short preimage of the whole of $`\mathbf{w} + c\mathbf{t}`$, as it does when nonce and key come from MPC, the forgery is either a second preimage (MSIS) or the planted one (MLWE on the nonce). Under that assumption, guessing the view is no longer necessary for the reduction to SelfTargetMSIS <sup>sketch</sup>. When pieces are dealt, a cheater may hold a preimage of its part that it never shared, and the guess cannot be dropped.

These bounds build on earlier work.

- FROST has the rule that a preprocessed nonce is never used twice, because reuse can expose the party's share ([Komlo and Goldberg, 2020](https://eprint.iacr.org/2020/852), section 5.2). Theorem 3 widens it to views that may have opened even though nothing was answered. A related result is [Meng, 2026](https://eprint.iacr.org/2026/2566), on signers that use preprocessing twice.
- Theorem 1 adapts to votes the bound from Rime on choice among challenges, and the guessing of tokens. Its fork, two answers from one state of the simulator, is the step of [meta-reductions for one-more problems](coset-samples.md#2-the-idea-rewinding-the-simulator).
- Proposition 2 is the sequential simulation of zero-knowledge proofs whose challenge sets are small.
- The fact that $`f+1`$ blocks are still in play is the [release point](../../ideas/seeds/seeds.md) of seeds.
- Theorems 4(c) and 5(c) apply the entropy argument with which [Karnin, Greene and Hellman, 1983](https://doi.org/10.1109/TIT.1983.1056621) bound the size of a share.
- Theorem 6 applies Theorem 1(a) of [linear votes](linear-votes.md) to any signer, alongside [two thresholds](../../ideas/walls/two-thresholds.md).

The following points are open:

- a quantum proof for the unbound opening, or an attack on it;
- a short public pin for a share that is bound to the block;
- polynomial-time assembly of $`T`$ payloads, of which $`f`$ are false, at $`N = 100`$;
- a joint bound on vote and preparation for a long-term key.
