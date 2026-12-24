# An aimed key check, and openings that ride on votes

Here we give attacks on two variants: published estimates of the share, which allow corrupt parties to aim Rime's key check, and openings that ride on the votes of a chain, which lose the key or the signatures. For the first variant we also bound how much the corrupt parties gain, both with the specified rule and without it. Section 1 extends [the proof for estimates](rime-variants.md#5-estimates-of-the-share) and section 2 extends [a group key beside consensus](../ideas/chain/group-key-on-a-chain.md); neither section depends on the other.

The first variant has parties post noisy sums of their pieces, and from these each signer forms the estimate it subtracts from its share. Because the corrupt parties post last, they can steer the range test of the key check so that a key arrives only if the honest piece falls in a small set that they know. The precise statement is Theorem 2, whose premises section 1.2 confirms for the first part of parameter set 7. Theorem 3, together with the game that follows it, bounds the gain by the factor $`R`$ that restarts already impose. Under the specified rule, every estimate is drawn from committed seeds, and Proposition 4 proves that an adversary not reading $`\mathbf{t}_\ast`$ then wins with probability at most $`(1 + R\varepsilon)P`$ plus a hash term of $`Q_{\rm run} Q_h 2^{-511}`$.

The second variant shares the seed that opens a view's nonces in such a way that the notarize votes themselves open it. The resulting lock is stated in Lemma 5. Six moves expose where the variant fails, namely one forged vote, one read of an honest memory, two flaws in two forms of the batch-making protocol, burnt nonces and a lost supply. For the moves on these two forms we also give the rules that block them.

## 1. Published estimates aim the key check

### 1.1. The form

Take Rime [with estimates of the share](../specs/rime-variants.md#5-estimates-of-the-share), and let the noisy sums be sent. A *group* $`G`$ is a pair of parties or one party, for each estimate of the row. Its least party *posts* $`\mathbf{g}_G`$, the sum of the pieces that all parties of $`G`$ hold plus Gaussian noise, in its entry of [round 4](../specs/rime.md#5-key-generation). The string public of step 19 there lists the posts, so gid, which hashes it, covers them. A run stops at a post whose coefficients leave a public *range*. In (V9) party $`i`$ runs [KeyCheck](../specs/rime.md#4-pieces-shares-and-the-key-check) on

```math
\mathbf{r}_{i,S} = \hat{\mathbf{s}}^{(i)} - \Big\lfloor 2^{-16} \sum_G \omega_{i,S,G}\, \mathbf{g}_G \Big\rfloor
```

for each signer set $`S \ni i`$, where the public integers $`\omega`$ give the best linear estimate from all posts, at the variances of the first part. The noise is secret, so a party outside $`G`$ can test no more than the range. A key *arrives* if all parties certify one gid.

The adversary is the coordinator with a set $`C`$ of $`T - 1`$ parties. It holds all pieces but $`\mathbf{s}_\ast = \mathbf{s}_C`$, which each honest party holds, and it reads the honest posts before it makes its own. A *key generation* is one of the views that [step 3 of Appendix A](rime.md#appendix-a-proof-of-lemma-1) numbers, and there are at most $`R = Q_g`$. All chances are those of the game that aborts at the events B1 to B6 there, with the seed identifiers in B1, and that replaces $`F`$ under hidden keys by random functions. [Lemma 1](rime.md#61-games-1-to-3-reach-an-ideal-key) and [Lemma S1](rime-variants.md#4-keys-from-seeds-and-repair) price these steps. Two premises come on top: samplers are exact, and outside Theorem 3 the adversary does not read the image $`\mathbf{t}_\ast`$ beyond the hashes that form gid.

Then $`\mathbf{s}_\ast`$ shows through posts and verdicts alone. Only the posts of groups with no party of $`C`$ hold it. Their noises come from independent random functions, and each group posts once, since an honest party has one run on a view. So the square completes as in [Lemma E1](rime-variants.md#5-estimates-of-the-share): given these posts, the coefficients of $`\mathbf{s}_\ast`$ are independent discrete Gaussians of variance $`\sigma_\ast^2`$ around known centres. *Mass* is chance under this distribution, and $`m`$ is the largest mass of one value, about $`0.4/\sigma_\ast`$.

### 1.2. The attack

**Lemma 1 (the range test reads an interval).** Fix all posts and a place $`j`$, and put $`s = \mathbf{s}_\ast[j]`$. All honest residuals pass line 1 of KeyCheck at $`j`$ exactly if $`s`$ lies in an interval $`I_j`$ that the adversary can compute. If one post changes by one at $`j`$, each end of $`I_j`$ moves by at most

```math
d = \max_{i \notin C,\, S,\, G} \big\lceil \lceil 2^{-16} \lvert \omega_{i,S,G} \rvert \rceil / \alpha_S \big\rceil, \qquad \alpha_S = \iota L / \lvert S \setminus C \rvert ,
```

with $`\iota = 1`$ in the first part and 4 in the second, and no other interval moves.<sup>proof</sup>

*Proof.* The honest signers of $`S`$ split $`\mathbf{s}_\ast`$ evenly, so $`\mathbf{r}_{i,S}[j] = \alpha_S s + \beta_{i,S}`$, where $`\beta_{i,S}`$ reads known pieces and posts alone. The upper end is the least $`\lfloor (2^{\mathrm{nb}} - 1 - \beta_{i,S})/\alpha_S \rfloor`$, and the lower end is the largest $`\lceil (-2^{\mathrm{nb}} - \beta_{i,S})/\alpha_S \rceil`$. A step moves $`\beta_{i,S}`$ by at most $`\lceil 2^{-16} \lvert \omega \rvert \rceil`$, and a least or largest term moves no further than its terms do. The weights are scalars, so places do not mix. ∎

**Theorem 2 (the aimed check).** Take places in one part, with its $`d`$ and $`m`$. Let $`4dm \lt 1`$, put $`\xi = \min(1/2, 1 - 4dm)`$ and fix $`P \lt 1`$. Call a place *open* if the true posts lie in the range and give $`I_j`$ a mass above $`1/2`$ and some corrupt posts within the range give it at most $`1/2`$. Let each key generation have $`\log_2(1/P)`$ open places or more.<sup>proof</sup>

- (a) The adversary can post so that the key arrives only if $`\mathbf{s}_\ast`$ lies in a known product of intervals $`I_j`$ with a mass in $`(\xi P, P]`$.
- (b) Let the rest of the check pass with chance $`1 - \varepsilon'`$ or more, given this event, for the places and the posts at all other places that the adversary picks. Then a key arrives within $`R`$ key generations with chance at most $`RP`$ and at least $`1 - (1 - (1 - \varepsilon')\xi P)^R`$.

*Proof.* (a) Take open places in turn. At each, walk within the range from the true posts to those of the premise, in steps of one, until the mass of $`I_j`$ is $`1/2`$ or less. Places are independent, so masses multiply. Stop as soon as the product is $`P`$ or less, which $`\log_2(1/P)`$ places ensure. A new place keeps more than half of the product. A step takes at most $`d`$ values off each end of an interval of mass above $`1/2`$, so it keeps a share above $`1 - 4dm`$. (b) Each key generation has new pieces. ∎

Every row of the first part of parameter set 7 has $`d = 1`$ and $`m \approx 0.056`$, which gives $`\xi = 1/2`$. Theorem 2 does not apply to the second part of parameter set 7 or to parameter set 8, where $`4dm`$ exceeds 1.<sup>[computed](../code/calc/rime/aimed_check.py)</sup>

Let the range be $`w`$ deviations of a true post, and put each corrupt post at an end of it, by the sign of its weight in one honest residual and toward the side on which the other terms lie. Once these posts add $`2^{\mathrm{nb}} + \alpha_S + 1`$ or more, an end of $`I_j`$ has passed the centre by one. Each value in $`I_j`$ then has a mirror image beyond this end that lies nearer the centre, so the mass is at most $`1/2`$, at each place. Let $`C`$ hold parties 1 to $`T - 1`$. In the first part of parameter set 7 this takes $`w`$ = 1.1 to 3.9 on six rows, so narrow a range that true posts would miss it in most key generations, and 26 at 4 of 5. If an honest party of a group also tests its post, only the groups inside $`C`$ remain, and it takes 5.2 to 31. Posts of 12 bits hold 17 to 83 deviations, which meets both counts on each row, and true posts gave a mass above $`1/2`$ at each of 3,500 drawn places.<sup>proof; [computed](../code/calc/rime/aimed_check.py)</sup>

We carried out the attack as a *play* against the full check. By the *sign* of a coefficient we mean the side of its centre on which it lies. The corrupt parties shift several posts until one end of $`I_j`$ reaches the centre, so that a pass reveals the sign. A residual sitting at an end of its range has more energy, which lines 2 to 6 bound. For this reason, at every other place the corrupt parties set their posts by least squares, stripping from the residuals the part predicted by known pieces. With 12-bit posts, on four rows ranging from 5 of 7 to 7 of 10 and at six counts spanning 1 to 96, the full check passed for 200 of 200 keys when every sign was right and for none when a single sign was wrong. Restricted to the groups inside $`C`$, it passed for 192 keys at 8 right signs and for 50 at 96.<sup>[computed](../code/calc/security/attacks-rime-published-estimates.py)</sup> The play draws its places at random. At each place, one of the two signs has a mass in $`[1/2 - m, 1/2]`$; hence its posts satisfy (a) with $`\xi`$ replaced by $`1/2 - m`$, and the measured counts yield $`\varepsilon'`$ for this adversary. For a narrower range or for other posts, a small $`\varepsilon'`$ must still be assumed.

### 1.3. The gain of many key generations

**Theorem 3.** Let $`\mathsf{G}_g`$ be the game in which neither (V9) nor a failed draw stops a run on view $`g`$ or a Recover on its data, and a failed draw gives 0. For each adversary and each event $`B`$, the chance that $`B`$ holds and a key over view $`g`$ arrives is at most the chance of $`B`$ in $`\mathsf{G}_g`$.<sup>proof</sup>

*Proof.* This is [step 7 of Appendix A](rime.md#appendix-a-proof-of-lemma-1), since gid covers the posts. ∎

So the verdict costs no more than the factor $`Q_g`$ that [Theorem 1](rime.md#4-the-theorems) has for restarts. In the following game Theorem 2 reaches this factor, up to $`(1 - \varepsilon')\xi`$. The group uses the first key that arrives, and the adversary wins if it then names, before any session, a set of mass $`P`$ or less that holds the hidden piece of this key. No message of $`\mathsf{G}_g`$ reads a verdict on view $`g`$, so there a named set holds the piece of this view with chance at most $`P`$. By Theorem 3, summed over $`g`$, each adversary wins with chance at most $`RP`$. The adversary of Theorem 2 wins whenever a key arrives, so with chance at least $`(1 - \varepsilon')\xi RP(1 - RP/2)`$.<sup>proof</sup>

### 1.4. The gain under the specified rule

In the specified form no message sets an estimate. Seeds have [digests in round 1](../specs/rime.md#5-key-generation), which (V6) tests, and [all keys follow](../specs/rime-variants.md#4-keys-from-seeds-and-repair) from seeds and sid. Give the adversary all estimates, so that mass means what it meant above.

**Proposition 4.** Let $`\varepsilon`$ bound the chance that a draw or (V9) fails at an honest party when keys and labels are uniform. In the specified form, an adversary that does not read $`\mathbf{t}_\ast`$ wins the game above with chance at most $`(1 + R\varepsilon)P + Q_{\rm run} Q_h 2^{-511}`$.<sup>proof</sup>

*Proof.* Abort at a late preimage of the digest of a deal, and at a query that holds sid before its view is numbered. Both strings have 64 bytes, which gives the last term. Honest runs that certify one gid hold the seeds that view_1 binds, by (V6), and one seed for each set, by (V8). Each key of a piece or an estimate is a hash of such seeds, of sid and of its own set, and each label hashes sid. So these inputs are new and distinct, and keys and labels are independent and uniform whatever seeds $`C`$ chose. On these seeds a test fails with chance at most $`\varepsilon`$. Let $`A_g`$ be the event that the first key arrives over view $`g`$. In $`\mathsf{G}_g`$ neither $`A_g`$ nor the named set reads a verdict on view $`g`$, so a win over view $`g`$ has chance at most $`P \Pr_{\mathsf{G}_g}[A_g]`$ by Theorem 3. The games differ only where a test fails, so $`\Pr_{\mathsf{G}_g}[A_g] \le \Pr[A_g] + \varepsilon`$. The events $`A_g`$ of the real game are disjoint. Sum over $`g \le R`$. ∎

The rate $`\varepsilon`$ is about 0.01 in parameter set 7. On its seven rows 1 to 9 of 400 keys failed the check at some party, 34 of 2,800 in all,<sup>[measured](../code/calc/rime/_variant_rates.txt)</sup> and 199 of 200 keys passed in the play's control for this form.<sup>[computed](../code/calc/security/attacks-rime-published-estimates.py)</sup> Up to 100 key generations the gain is at most about 2 at a rate of 0.01, and 3.3 at the largest measured rate of a row, 9 of 400 at 4 of 7. Beyond that the bound grows as $`\varepsilon R`$, which is 6.6 or 5.5 bits under $`R`$.

## 2. Openings that ride on the votes

### 2.1. The form

There are $`N = 3f + 1`$ validators of [Simplex](simplex-lists.md#1-the-model), and a quorum has $`2f + 1`$. The adversary runs the network and holds a set $`C`$ of $`f`$ validators, fixed in advance. An honest validator casts one notarize vote in a view at most. So while no vote is forged, a notarization of a digest $`B`$ holds $`f + 1`$ honest votes on $`B`$. Write $`[a]`$ for a Shamir sharing of degree $`f`$ at the points 1 to $`N`$.

A *batch* serves a range of views. It gives $`[\mathbf{s}_1]`$, and for each view a seed $`\sigma`$ in a large field, its public hash, and three random polynomials: $`W`$ of degree $`2f`$ and $`S`$ of degree $`f`$ with value $`\sigma`$ at 0, and $`Z`$ of degree $`2f`$ with value 0 there. For nonce $`n`$ of the view it gives the public value $`\mathbf{w} + \mathsf{Pad}(\sigma, n)`$, the sharings $`[\mathbf{y} + \mathsf{Pad}(\tau)]`$ and $`[\tau]`$ for a fresh $`\tau`$, and the values of [the scalar test](../ideas/test-hidden/one-scalar-test.md#computing-the-accept-bit-with-one-masked-opening), whose cells also come multiplied by $`\tau`$. Once the masked test value $`v`$ is open, each validator has a point of $`b\tau`$, for the accept bit $`b`$. Let $`\nu`$ map digests injectively into the field. Validator $`j`$ sends to all:

| Step | When | What | What opens |
|-|-|-|-|
| 1 | with its notarize vote on $`B`$ | $`W(j) + \nu(B) Z(j)`$ | $`\sigma`$, from $`2f + 1`$ points on one digest |
| 2 | on a notarization | $`S(j)`$ | $`\sigma`$, from $`f + 1`$ points, so that silent cheaters cannot keep it shut |
| 3 | on a notarization of $`B`$ and $`\sigma`$ | for the challenge $`c`$ on $`\mathbf{w}`$, the view and $`B`$, its points of $`v`$ and of $`\mathbf{y} + \mathsf{Pad}(\tau) + c\mathbf{s}_1`$ | both values |
| 4 | at finality, with $`v`$ | its point of $`b\tau`$ | $`\tau`$ and so $`\mathbf{z}`$, if $`b = 1`$ |

A seed counts if it has the public hash. Points of steps 3 and 4 carry no proof, so a value counts once $`2f + 1`$ points lie on one polynomial of degree $`f`$.

**Lemma 5 (the lock).** Let no honest validator have sent step 2, and let some digest $`B`$ have at most $`f`$ honest votes, beside at most $`f`$ honest votes on other digests. Then $`\sigma`$ is uniform given all points that the adversary holds. So when this state ends, no digest can get a notarization, or one digest has $`f + 1`$ honest votes and no other can get one.<sup>proof</sup>

*Proof.* The polynomials $`\Phi = W + \nu(B)Z`$, $`Z`$ and $`S`$ are independent given $`\sigma`$. A vote on $`B`$ shows $`\Phi(j)`$, so $`\Phi`$ is known at $`2f`$ points at most. A vote on $`B' \ne B`$ shows $`\Phi(j) + (\nu(B') - \nu(B))Z(j)`$. The values of $`Z`$ at $`C`$ and at these voters, $`2f`$ points at most, are uniform and independent, so they mask $`\Phi(j)`$. And $`S`$ is known at $`f`$ points. This holds for each transcript in this state, so the adversary's choices change nothing. A digest can get a notarization only while at most $`f`$ of the $`2f + 1`$ honest votes are on others. When the state ends by a vote, such a digest has $`f + 1`$ honest votes, and when it ends by step 2 the notarized digest has. Two digests cannot both have $`f + 1`$. ∎

**The lag.** Let all follow the protocol, and let each link take one delay. The proposal leaves at time 0, and votes with step 1 at time 1. At time 2 all hold the notarization and $`\sigma`$, and send their finalize votes with step 3. At time 3 the block is final and step 4 leaves. So all hold $`\mathbf{z}`$ one delay after finality, if a nonce of the view passed.<sup>proof</sup>

### 2.2. Four ways to the key

**Lemma 6 (two answers).** If honest validators send step 3 on one nonce under two challenges $`c \ne c'`$, the adversary gets $`\mathbf{s}_1`$. One honest validator that is shown a notarization sends step 3, also if no other is shown it.<sup>proof</sup>

*Proof.* The adversary holds $`f`$ points of $`[\mathbf{y} + \mathsf{Pad}(\tau)]`$ and of $`[\mathbf{s}_1]`$, so it forms its points of step 3 under any challenge. With one honest point they fix the polynomial. The two values at 0 differ by $`(c - c')\mathbf{s}_1`$, with the pad gone and no test passed, and [Theorem 8(b) on one nonce](lower-bounds/copies.md#3-one-nonce-two-challenges) gives the short vector $`\mathbf{s}_1`$. A validator that holds a notarization opens $`\sigma`$ from its own $`S(j)`$ and the $`f`$ corrupt points. ∎

Two messages give one challenge with chance about [2<sup>−225</sup>](lower-bounds/rounds.md#1-the-model).

**Move 1: one forged vote.** A corrupt leader shows $`B`$ to $`f + 1`$ honest validators and $`B'`$ to the other $`f`$, and $`C`$ votes for both. Now $`B`$ has a notarization, and $`B'`$ lacks one vote. One forged vote completes it. One honest validator is shown each notarization, and Lemma 6 applies.<sup>proof</sup> So the key is no stronger than the vote keys, and it stays lost when these are renewed.

**Move 2: memories.** Any $`f + 1`$ points give $`\mathbf{s}_1`$, so one honest memory beside $`C`$ is enough while a batch lives.<sup>proof</sup>

Moves 1, 2 and 5 succeed against any batch, regardless of the protocol that made it. Moves 3 and 4 are flaws in two forms of the batch-making protocol; each is paired with a rule that blocks it. In both forms a coordinator runs the protocol among at least $`2f + 1`$ *holders*, either before the batch's epoch or during it.

**Move 3: two ranges for one batch.** In the first form a *record* in a final block maps a batch to its first view, and ranges have one public length. Consensus does not read records. A validator takes a record if it names the last record that this validator took, starts at or after the end of that range, names a batch that no taken record names, and lies in the batch's epoch. The name of a batch is a hash, so only its holders can test the epoch, and the others skip this test. Let two ranges fit into the rest of the epoch. A corrupt coordinator makes a batch for the next epoch without an honest $`j`$, and a corrupt leader records it in this epoch. Its holders refuse the record and $`j`$ takes it. A batch that all hold is then recorded twice, once on each last record. So $`j`$ spends its nonces in other views than the rest, under true notarizations, and Lemma 6 applies.<sup>proof</sup>

*The rule that stops it.* A record carries its epoch, and the bytes of final blocks alone decide whether it is taken. Honest validators hold one chain of final blocks, so they take the same records, and one at most for each batch.

**Move 4: a short set of entries.** In the second form the long-term key is shared at degree $`2f`$, with the share $`\mathbf{s}_1^{(j)}`$ at point $`j`$, and must enter at degree $`f`$. The batch holds a random $`[\mathbf{r}]`$. Each holder $`j`$ deals a mask $`[\mathbf{m}_j]`$ and publishes the *entry* $`\mathbf{e}_j = \mathbf{s}_1^{(j)} - \mathbf{m}_j`$ with a proof. The coordinator names a set $`E`$ of entries, and each holder sends its point of $`\mathbf{r} - \sum_{j \in E} \lambda_j \mathbf{m}_j`$, for the Lagrange weights of $`E`$ at 0. For $`2f + 1`$ entries this value is $`\mathbf{r} - \mathbf{s}_1 + \sum_{j \in E} \lambda_j \mathbf{e}_j`$, which gives $`[\mathbf{s}_1]`$. A holder tests that each entry of $`E`$ is valid, and a missing entry ends nothing.

A corrupt coordinator names $`E = C`$ to an honest $`a`$. The adversary dealt these masks, so it reads the point of $`\mathbf{r}`$ at $`a`$, and with its own $`f`$ points it has $`\mathbf{r}`$. A full set at another honest holder gives $`\mathbf{s}_1 - \mathbf{r}`$, again from one honest point.<sup>proof</sup>

*The rule that stops it.* A holder answers only on $`2f + 1`$ valid entries of distinct holders. Let the proofs be sound and zero knowledge. Each answer is then fixed by $`\mathbf{s}_1 - \mathbf{r}`$, the entries and the corrupt points. Given the corrupt points, $`\mathbf{r}`$ and each honest $`\mathbf{m}_j`$ are uniform, so the answers show nothing of the key.

Over an ideal dealing, a play on ML-DSA-65's ring recovers $`\mathbf{s}_1`$ with each of the four moves at $`N`$ = 4, 7 and 25. With the true vote in place of the forged one, with $`f`$ memories, or under the two rules, it recovers nothing.<sup>[computed](../code/calc/security/attacks-riding-openings.py)</sup>

### 2.3. Two ways to waste nonces or stop the signatures

**Move 5: burnt nonces.** Let $`f \ge 2`$, and let a validator cast its notarize vote only on a proposal that the leader itself has sent it. A corrupt leader shows its block to $`f + 1`$ honest validators. Their points of step 1 and those of $`C`$ open $`\sigma`$ to the adversary. The other cheaters cast no notarize vote, so the block has under $`2f + 1`$, and timers end the view with a nullification. The adversary knows each $`\mathbf{w}`$ of the view, and a commitment that is known before its message admits [the birthday search](lower-bounds/rounds.md#4-the-birthday-search). So these nonces can serve no later block. Nobody has signed two conflicting votes. With leaders in turn this wastes the nonces of $`f`$ views in each $`N`$, on timely links.<sup>proof</sup>

**Move 6: no supply.** While $`C`$ sends no points, a value needs all $`2f + 1`$ honest points, so a batch signs only if each honest validator holds it. The protocol for a batch ends if one holder is silent, and only its coordinator sees who was. So the coordinator accuses this holder, and all leave out a validator with $`f + 1`$ accusers until the epoch ends. One slow link gives an honest $`a`$ one honest accuser, and $`C`$ adds $`f`$. No later batch of the epoch holds $`a`$, and $`2f`$ points do not count.<sup>proof; [computed](../code/calc/security/attacks-riding-openings.py)</sup> If each coordinator leaves out only those that it found silent itself, one slow link at each honest coordinator does the same.
