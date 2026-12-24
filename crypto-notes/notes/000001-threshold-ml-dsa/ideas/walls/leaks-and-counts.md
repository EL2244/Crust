# Leaks and counts

This page bounds how long a threshold ML-DSA key can live if none of its responses is ever rejected, and explains what is needed to enforce that bound. For notation, see [the tour](../../tour.md).

The cheapest adaptation of FROST to ML-DSA skips the rejection test. In that adaptation the group's signatures are accepted by the unmodified FIPS 204 verifier, at about 6 kB per signer. Without the test, however, an average of the responses recovers the key, so the key must be retired early.

Part one counts how quickly an attack that only averages recovers the key, and the limit is derived from this count. Part two is about enforcing that limit. The leak attaches to the key and to no party in particular. It follows that a cap on the key's lifespan depends on shared state or loses a factor, unless the design never restarts or has no other signer sets to count.

Most results here are counts of responses at which a stated attack recovers the key with a proved probability. One is instead an estimate of where security ends sooner.

## Averaging the responses

Fix one coefficient and a challenge consisting of a single sign, $`c = \pm 1`$. The attacker observes $`x = y + cs`$, where $`y`$ is in the tens of thousands and $`s`$ is between $`-4`$ and 4. After multiplication by the sign, $`cx = cy + s`$. With the nonce chosen before the challenge, $`cy`$ is $`+y`$ as often as it is $`-y`$. Over $`Q`$ such products the mean is $`s`$ plus an error of about $`\sigma/\sqrt{Q}`$, with $`\sigma^2`$ the mean square of $`y`$. The error shrinks as responses accumulate, which is why the leakage builds up over the key's life.

A challenge in the full scheme is a sum of $`\tau = 49`$ signed shifts. Multiplication by its conjugate $`c^\ast(X) = c(1/X)`$ undoes them all in one step, because $`c^\ast c`$ is 49 plus cross terms that average to zero. From each response come 49 estimates of every coefficient:

```math
\frac{1}{\tau Q}\sum_{j=1}^{Q} c_j^\ast(\mathbf{y}_j + c_j\mathbf{s}) = \mathbf{s} + \text{an error of about } \frac{\sigma}{\sqrt{\tau Q}} .
```

The argument is indifferent to how the nonce is generated. The nonce can be Gaussian or not, skewed, correlated, or chosen adaptively in light of all earlier attempts, and the proved bound depends on it only through the mean square of each coefficient, given all earlier attempts. The condition matters: a width that one coin fixes for the life of the key counts at its largest value, not at its mean.<sup>[estimated](../../code/calc/bounds/count-premises.py)</sup>

The attacker faces one complication. The verifier constrains the nonce in attempts that can pass and in no others. That gives a signer an opening: it could swamp the raw mean with a few very large nonces in attempts that fail in any case. A clipped mean, which caps each term at a fixed size, is unaffected by them.

The attack is not new. [Bootle et al., 2018](https://eprint.iacr.org/2018/822) use least squares to solve LWE with no reduction modulo $`q`$. In section 4.1 of [Agrawal, Stehlé and Yadav, 2022](https://eprint.iacr.org/2022/634), the authors average unrejected responses, a step they describe as folklore, and use it to show that flooding noise, drawn wide enough to drown the key, must grow as $`\sqrt{Q}`$. A scheme that specifies its verifier can accommodate this noise through a wider modulus, but nothing of the kind is possible with the stock FIPS 204 verifier. Leaks that are far smaller also pile up: [Brinkmann, Kraus and May, 2026](https://eprint.iacr.org/2026/1366) recover an ML-DSA key from 190,000 signatures in which a side channel leaks the signs of the nonces.

Under MSIS, a design can hardly escape the average by answering in a form other than nonce plus challenge times key. MSIS asks for a short nonzero vector in the kernel of $`[\mathbf{A} \mid \mathbf{I}]`$, and two distinct valid responses to a given commitment and challenge would differ by such a vector. A challenge therefore has one valid response under MSIS.

If the parties together can compute a short key, MSIS at a wider norm (about $`0.17q`$ for a stock key) supports a stronger statement: every valid response is $`\mathbf{y} + c\mathbf{s}_1`$, where $`\mathbf{y}`$ is a nonce fixed before the challenge and $`\mathbf{s}_1`$ a secret that does not change over the key's lifetime (see [one response for each challenge](../ground/definitions.md#strong-unforgeability-and-uniqueness-of-the-response)).<sup>[Lean](../../lean/LowerBounds/Leak/Statement/Affine.lean)</sup>

## Lifetime of a key without rejection

An attempt pairs one nonce with one challenge, and every attempt comes with a freshly drawn challenge. When no response is rejected, the bound on a key's lifetime makes three more hypotheses:

- There is **one long-term key**.
- Some party learns **every response**, whether or not the verifier would accept it.
- Responses are revealed **over the integers**, without wrapping modulo $`q`$.

Rounding the mean recovers the key under these hypotheses once the error of the mean approaches 1/8.<sup>[Lean](../../lean/LowerBounds/Leak/Statement.lean)</sup> The aim is 1/8 since not one of more than a thousand coefficients may stray more than 1/2 from the truth, and that requires 1/2 to be about four standard deviations.

The attacker picks the narrowest nonce among those it can read. If the commitment $`\mathbf{w}`$ is open and $`\mathbf{t}_0`$ is public, the setting of the tour, that nonce is the [second nonce](../../terms.md#second-nonce) $`\mathbf{y}'`$ in $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'`$. Kept narrow by the verifier's limit of 55 hints, it shows up in $`\mathbf{y}' + c\mathbf{s}_2`$. Rounding recovers $`\mathbf{s}_2`$, from which linear algebra produces $`\mathbf{s}_1`$. For a discrete Gaussian $`\mathbf{y}'`$ of width at most 24,500, a matrix of full column rank and coefficients of $`\mathbf{s}_2`$ of size at most 128, the messages $`\mathbf{w}`$, $`c`$ and $`\mathbf{z}`$ collected over $`2^{30}`$ attempts suffice to recover the entire key with probability at least 14/15. If 16 of 17 signers are insiders and miss one piece of width at most 5,943, $`2^{26}`$ attempts are enough.<sup>[Lean](../../lean/LowerBounds/Leak/Open/Main.lean "LowerBounds.Leak.Open.key65")</sup> If $`\mathbf{w}`$ is hidden, the attacker has nothing but the response $`\mathbf{z}`$, which contains the wider nonce $`\mathbf{y}`$.

Corrupt signers outperform an outside observer. If the nonce is a sum of $`T`$ independent local pieces, each known only to the party that drew it and each with the same width throughout, the $`T - 1`$ corrupt parties subtract their pieces and divide the number of attempts by $`T`$. Insiders of this sort figure in the attack by Agrawal, Stehlé and Yadav on partial decryptions (section 3.3). TALUS ([Kao and Chang, 2026](https://arxiv.org/abs/2603.22109v5), appendix D), a threshold ML-DSA scheme that puts a ceiling on the number of signatures under its key, points them out for summed nonces.

The counts are in Table 1, whose last row holds for nonces of any kind that do not wrap. When only a fraction $`g`$ of attempts could pass the verifier, the clipped mean discards the others, and the count increases like $`1/g^2`$.

| What the attacker reads | Attempts until rounding gives the key |
|-|-|
| $`\mathbf{y}' + c\mathbf{s}_2`$ at standard deviation 24,500, a width that seldom passes the hint limit without steering | $`2^{29.7}`$ |
| the same, for 16 insiders of 17 | $`2^{25.6}`$ |
| $`\mathbf{z}`$ alone at standard deviation 124,000 | $`2^{34.3}`$ |
| $`\mathbf{z}`$ alone, with the stock uniform nonce | $`2^{36.9}`$ |
| $`\mathbf{z}`$ alone, any nonces that do not wrap, if a fraction $`g`$ could pass | $`2^{39}/g^2`$ in Lean; $`2^{38.5}/g^2`$ computed |

**Table 1.** Counts at which the proved probability of recovering the key is 1/2, for ML-DSA-65 and a key of the standard's size. The challenge hash $`H`$ is modelled as a random oracle, and the nonces in the first three rows are Gaussian and fresh in each attempt. The counts use no heuristic and no hardness assumption.<sup>[computed](../../proofs/lower-bounds/leak.md#the-counts-for-ml-dsa-65)</sup>

The attack behaves as the counts predict. Our experiment used a FROST-style signer with local Gaussian nonce pieces, Shamir shares and no rejection test. Of its attempts, 89% produce valid signatures, with standard deviations of 124,000 for $`\mathbf{y}`$ and 10,500 for $`\mathbf{y}'`$. In a 17-of-25 setting, sixteen curious parties had the key after $`2^{22.5}`$ responses, and two more runs took $`2^{22.4}`$ and $`2^{22.8}`$. Using the key, they forged a signature that the standard's verifier accepts. Their error never differed from the prediction by more than 6% (Figure 1).

Adding a Gaussian rejection test kept the same mean at 0 up to $`2^{23.2}`$ responses. All this shows is that the test defeats this one statistic.<sup>[measured](../../code/experiments/leak-demo/README.md)</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/bounds-leak-error-dark.svg">
  <img src="../../figures/bounds-leak-error.svg" width="640" alt="The error of the averaged estimate of s2 against the number of responses, on log axes. It reaches the cost of a fresh key near 2^23 and the key itself near 2^30 for an observer, and stays at the size of the key under rejection.">
</picture>

**Figure 1.** As responses accumulate, the error of the averaged estimate of $`\mathbf{s}_2`$ shrinks with the inverse square root of their number. The dots and the flat line each come from one run at 17 of 25. Along the top are the caps that [Nilas](../test-skipped/nilas.md) (which uses a fresh key for exactly $`T`$ signers), at 17 of 25, and TALUS, as published, place on the number of signatures under one key with exactly $`T`$ signers. In amber is the close-estimate heuristic from the next paragraph. Its edge is drawn for the observer's widths.

Security is gone long before rounding succeeds. Once the attacker holds an estimate, the key is a lattice point close to a known target. Finding it is an MLWE instance whose secret is the estimate's error. The close-estimate heuristic reads the cost of that instance off the primal estimate of [Alkim et al., 2016](https://eprint.iacr.org/2015/1092), and supposes that finding the key costs no more.

Compared with a fresh ML-DSA-65 key, a key drawn wider than the standard's is at first harder to recover. By this heuristic, it gives up that head start with probability 1/4 after about $`2^{23}`$ attempts, or $`2^{23}/T`$ for insiders. These figures take $`\mathbf{w}`$ to be open and $`\mathbf{y}`$ and $`\mathbf{y}'`$ to have standard deviations 124,000 and 24,500. A key of the standard width has no head start to lose.<sup>[estimated](../../proofs/lower-bounds/leak.md#long-before-rounding-works)</sup>

An observer of an open commitment is therefore up against two counts, of different kinds. One, about $`2^{30}`$ (the $`2^{29.7}`$ in the first row of Table 1), is proved, and it ends with the key itself recovered. The other, $`2^{23}`$, estimates the point at which the security margin is gone. Neither implies safety at a smaller count.

Keeping $`\mathbf{w}`$ hidden raises the averaging count by about five bits, from $`2^{29.7}`$ in the first row of Table 1 to $`2^{34.3}`$ in the third. TALUS (section 8.1) bounds nonces summed from two uniform pieces at about $`2^{30}`$ signatures, despite each signature having passed the standard's test on $`\mathbf{z}`$. With every response revealed, [our count](../../proofs/lower-bounds/leak.md#the-counts-for-ml-dsa-65) for that nonce comes out at $`2^{35.9}`$.

On our reading, the two counts end at different errors. The $`2^{30.4}`$ signatures that TALUS reports for the best estimator and the $`2^{31.8}`$ it reports for least squares both correspond to an error of 1/2. Our count runs to an error of 1/8, using the mean.

Averaging never fails, but faster attacks may exist, and noise with sharp edges leaks more quickly. Without the standard's test on low bits, each signature reveals $`c\mathbf{s}_2`$ under uniform noise ([Azevedo Oliveira et al., 2025](https://eprint.iacr.org/2025/195), as a fault attack; [Niot, 2026](https://eprint.iacr.org/2026/1386), on a threshold signer). TALUS (section 8.4) finds that in this case about $`2^{16}`$ signatures determine $`\mathbf{s}_2`$, a figure that is not the cost of an attack. For fewer signatures than that, TALUS estimates on a model what a meet-in-the-middle search costs, and its cap of about $`2^{14}`$ attempts comes from that estimate.

Averaging depends on the signs of the challenge being fair coins. A public rule that chooses among challenges breaks this, as the last step of [steering](../test-hidden/open-commitment.md) does in [Whiteout](../test-skipped/flooding.md), our signer that skips the test and floods, and a signer with such a rule lies outside the class of signers the bound handles. Least squares then does the job of the mean, on condition that the nonces are independent, centred and sub-Gaussian given the challenges.<sup>[Lean](../../lean/LowerBounds/Leak/Statement/ReuseGauss.lean) for matrices; the rate [computed](../../proofs/lower-bounds/leak.md#a-public-rule-that-picks-among-challenges), and a [proof](../../proofs/lower-bounds/leak-picked.md#3-gaussian-nonces-and-whiteout) of this premise for discrete Gaussian pieces if the rule reads $`\mathbf{w}`$ and no response</sup>

At a standard deviation of 24,500, with such a rule always choosing one of 256 challenges, $`2^{37.8}`$ attempts reveal $`\mathbf{s}_2`$ with probability 1/2. Another estimate, covering nonces of arbitrary shape with the same mean square, puts the figure at $`2^{48.5}`$.<sup>[proof](../../proofs/lower-bounds/leak-picked.md#3-gaussian-nonces-and-whiteout); [computed](../../proofs/lower-bounds/leak-picked.md#2-nonces-of-any-shape-under-a-public-pick)</sup> Both counts rise with the number of challenges and exceed $`2^{60}`$ at roughly a million and roughly 53,000 challenges respectively. With only $`\mathbf{z}`$ available, they exceed it at roughly 548,000 challenges for Gaussian nonces of deviation 124,000, and at roughly 1,630 for nonces of any shape with root mean square $`2^{19}`$.<sup>[computed](../../code/calc/bounds/leak-picked.py)</sup> If the pick is secret, computed from the nonce and the key, it works like a rejection test and can conceal the key.<sup>[Lean](../../lean/LowerBounds/Leak/Open/Witness.lean "LowerBounds.Leak.Open.Witness.picked_hides") on one coefficient</sup>

The leak disappears if a signer tests its own piece, but the number of attempts then grows ([local nonces](local-nonces.md)). Either the lifetime of the key or the number of attempts thus absorbs the same leak.

### Wider keys

Designs that skip the test draw wider keys, and the proved counts grow with the size $`S`$ of the key, its largest coefficient. For any nonces that do not wrap the count is $`2(2^{19} + 147S + 1)^2/g^2`$ attempts, if a fraction $`g`$ of them could pass. This is at most $`2^{40}/g^2`$ up to $`S = 1{,}477`$, which covers Whiteout's $`\mathbf{s}_1`$, and $`2^{41}/g^2`$ up to 3,500, which covers the summed keys of Nilas at 17 signers and of [Flurry](../test-skipped/flurry.md) at 25 makers.

With $`\mathbf{w}`$ open and a Gaussian second nonce of width $`\sigma`$, the count is $`2(\sigma + 64)^2 + 2(10S + 64)^2`$, where $`S`$ bounds $`\mathbf{s}_2`$, so the key's size matters once it nears a tenth of the width. An observer needs at most $`2^{31}`$ attempts at width 24,500 for $`S`$ up to 2,048. Insiders who hold additive pieces of the key subtract these as well, and $`S`$ then bounds the part that they miss: up to $`S = 500`$, as for one share of Nilas, they need at most $`2^{27}`$ attempts at width 5,943 and $`2^{26}`$ at 2,600, and up to 980, as for nine pieces of Flurry, $`2^{28}`$ at 5,943.<sup>[Lean](../../lean/LowerBounds/Leak/Wide/Main.lean "LowerBounds.Leak.Wide.anyNonce65, key65"), [computed](../../code/calc/bounds/leak.py) for the sizes of these keys</sup>

These counts are for fresh challenges that are all answered. Whiteout picks among challenges and Flurry refuses a few, so their keys meet the sizes, while their challenges lie outside the theorems.

## Enforcing a cap requires a count

A leaking key must be retired before its time, which obliges some party to count its responses. FROST does no counting. A FROST party's state is its share and its unspent nonces, and a backup holding only the share is equivalent to the original. A cap sacrifices this property, and a counter local to each party will not do. The leak attaches to the key. The tally must take in all responses under that key, from any signer set and across restarts. The bounds below establish that a design must either share state or forfeit a factor of the cap.

A small example: 2 of 3, with party 3 corrupt. Party 3 joins party 1 to sign in the morning and joins party 2 to sign in the evening. With parties 1 and 2 never in contact, either counter records half of the leak. A later restore of party 1 from last week's backup makes matters worse, because its counter then forgets the morning's responses. [Gür, Katz and Silde, 2024](https://eprint.iacr.org/2023/1318) (section 7.3) give restored backups as one reason to steer clear of a cap.

The same difficulty arises for stateful hash-based signatures. A one-time key is permitted one signature, yet a signer that has been restored or cloned can use it twice. [Kelsey, Lang and Lucks, 2022](https://eprint.iacr.org/2022/241) (section 4) have the corrupt signers join each honest signer in turn, splitting the one-time keys among the coalitions allowed to sign. [Boneh et al., 2026](https://eprint.iacr.org/2026/2142) (section 1) work out how many signatures this permits under one key. When $`f`$ parties are corrupt and the honest parties sign $`w`$ messages each, the most signatures that can appear is $`w(N-f)/(T-f)`$.

The factor $`\lfloor (N-f)/(T-f) \rfloor`$ reappears in quorum systems, where it bounds how many times one coin can be spent ([Bezerra and Kuznetsov, 2022](https://arxiv.org/abs/2205.14076), Theorem 3.6). On the ML-DSA side, TALUS (section 8.3) insists on one counter common to all signer sets and coordinators.

The next two sections give one bound each. The first says that the clones of a party all feed one leakage budget, and the second says that any $`T`$ parties draw from one shared budget. The two bounds apply to any local rule at all, and they share a model.

A *process* is one execution of an honest party's code, and a restart or a restored clone starts another one. A process may base its decision to sign on any rule over everything it has observed, from counters and the clock to its own nonces and earlier challenges. These hypotheses mark out the class of designs to which the bounds apply.

- **Any fresh challenge that arrives gets its response revealed.**
- **The nonce has a short hidden part**, the portion that the attacker does not know.
- **The network, the clock and the hash function are all that processes share**, and the attacker controls the network and may delay it. On that clock, the attacker's own computation is instantaneous.
- The attacker has $`T - 1`$ **parties** at its disposal, and **corrupt parties can be cloned**.

On top of these, the bound on clones adds that **a process can start from a stored share**, while the bound on the shared budget adds that **any $`T`$ may sign**. Both bounds are expressed in terms of a single budget $`Q`$, the number of revealed responses from which $`T - 1`$ insiders recover the key as the rounded mean. A design stops much earlier, once it reaches the count its proof permits. The pooling is independent of the count. For any $`Q'`$, a key that never exposes $`Q'`$ responses to the attacker shares $`Q'`$ out among its honest processes.<sup>Lean: [sure counts](../../lean/LowerBounds/Copies/Pooled/Main.lean "LowerBounds.Copies.Pooled.sure"), [mean counts](../../lean/LowerBounds/Copies/Pooled/Main.lean "LowerBounds.Copies.Pooled.mean")</sup> A cap that fails with a small probability is shared out as well, for mean counts truncated at some number, up to that number times the probability for each process.<sup>[Lean](../../lean/LowerBounds/Copies/Pooled/Main.lean "LowerBounds.Copies.Pooled.meanBut")</sup>

## Restored copies of one party

Here the attacker launches many processes from a single backup of an honest party. It triggers the restores but never reads the backup. Each process goes into a separate world alongside a clone of the $`T - 1`$ corrupt parties, and no message is allowed to pass between worlds ([cloning the coalition](walls.md#cloning-the-corrupt-coalition); see Figure 2 below). Each process gets precisely the view it would get if it were the only one, and so behaves as a lone process would.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Net.lean)</sup>

Since every response leaks information about the same key, the clones' leakage accumulates. If each clone answers $`X`$ requests, $`Q/X`$ clones suffice to recover the key.<sup>[Lean](../../lean/LowerBounds/Copies/Witness/Clones.lean "LowerBounds.Copies.Clones.falls") for clones with a counter, at $`Q = 2^{26}`$ with the widths of the example below</sup> For 17 of 25 on real messages and a second nonce with standard deviation 60, 81 starts from one backup, each answering 66 requests, produce a forgery. When the count is one that no restore undoes, there is no forgery.<sup>[measured](../../code/calc/security/attacks-bounds-copies.py)</sup>

Refusing at random is no protection. If a restored process answers at least once with probability $`p`$, and $`Q`$ is chosen so that the rounded mean fails much less often than $`p/2`$, then $`2Q/p`$ clones recover the key with probability roughly $`p/2`$.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Budget.lean)</sup> Security is already lost well before that point, as [an overspent budget](../test-skipped/flooding.md) shows.

It is worse if the backup holds a prepared nonce. Two clones use it to answer two challenges, and the difference between their responses is $`(c - c')`$ times the party's share. Provided the share is short or $`c - c'`$ is invertible modulo $`q`$, a single division recovers that share.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Nonce.lean)</sup> [Meng, 2026](https://eprint.iacr.org/2026/2566) produces the same situation through simulated faults; the page on [state](../across/state.md) goes into more detail.

It follows that no capped key can have parties that store their shares, recover from backups, may run concurrently with their clones, and consult no one.

## A budget shared by all quorums

If the key can be used by any $`T`$ of $`N`$ parties, the attack needs no restart. Together with each of the $`N - T + 1`$ honest parties, the $`T - 1`$ corrupt ones make up a quorum. An honest party has no way to tell such a session apart from one in which every other honest party is down, and in that case the design has to sign.

Define $`X_u`$ as the number of responses that honest party $`u`$ would surely give as the only honest party in sessions with the coalition. Because the attacker runs all these worlds simultaneously (Figure 2), any key that survives satisfies

```math
\sum_{u \text{ honest}} X_u \lt Q .
```

Hence the quorums share the budget. When exactly $`T`$ parties are live, they can count on less than a $`1/(N-T+1)`$ share of it on average. For 3 of 5 this is a third, for 17 of 25 a ninth, and for 67 of 100 a 34th. [A count for each set](../test-hidden/glaze-set-counts.md) respects this bound and allows extra live parties to multiply the key's lifetime.

For a numerical example, consider 17 of 25 in the setting of the first row of Table 1. There $`\mathbf{w}`$ is fully opened, $`\mathbf{t}_0`$ is public, and the insiders obtain $`\mathbf{y}' + c\mathbf{s}_2`$. We make these assumptions:

- No decision to sign takes an honest piece or $`\mathbf{w}`$ as input.
- Each attempt draws fresh honest pieces of $`\mathbf{y}'`$, with root mean square 6,000 (close to $`24{,}500/\sqrt{17}`$) and size no more than 48,000.
- The coefficients of $`\mathbf{s}_2`$ are of size at most 68, which accommodates a sum of 17 parts of size 4.

Under these assumptions, $`2^{26}`$ responses recover $`\mathbf{s}_2`$ with probability at least 15/16. That count is made up of a ninth from each of the nine honest parties, so 7.5 million responses per party lose the key, a result that needs no heuristic.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Budget.lean)</sup>

Capped designs widen the key: $`\mathbf{s}_2`$ has deviation 218 in Nilas at 17 signers and 202 in Flurry at 25. Up to size 1,024, which all but 1% of such keys meet, the count is $`2^{28}`$ at the same 15/16, for honest parties and for clones alike.<sup>[Lean](../../lean/LowerBounds/Copies/Wide/Main.lean "LowerBounds.Copies.Wide.share"), [computed](../../code/calc/bounds/copies.py)</sup>

In our experiments, nine worlds produce a forgery at standard deviations 60 and 120, whereas a single world does not. Scaled to 6,000, the median is $`2^{25.1}`$ answers, or 4.0 million per party.<sup>[measured, scaled](../../code/calc/security/attacks-bounds-copies.py)</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/bounds-shared-budget-dark.svg">
  <img src="../../figures/bounds-shared-budget.svg" width="640" alt="At 17 of 25 the attacker runs a clone of its 16 corrupt parties beside each of the nine honest parties, and the nine worlds fill one budget, a ninth each. Clones of one honest party started from one backup fill it without end.">
</picture>

**Figure 2.** Worlds with no communication between them share a single budget. Top: at 17 of 25, the nine honest parties, each in a world with a copy of the 16 corrupt parties. Bottom: clones of a single party.

The bound holds up under two relaxations.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Budget.lean)</sup> It remains valid for expected counts in place of sure ones, up to one additional term, which grows with the longest run and vanishes with the attack's probability of success and the mean's probability of error. In addition, the worlds need not separate when the key is created; they are free to split at any moment.

Before a split, sessions may have involved more honest signers. These leak less, which is why we weight them. The pieces are taken to shrink as the signer set grows, so that the nonce as a whole keeps its width. When a session has $`m`$ signers of which $`h`$ are honest, the corrupt parties subtract their pieces, leaving a fraction $`h/m`$ of the noise variance to hide the key.

A session with one honest signer among $`T`$ has fraction $`1/T`$ and receives weight 1. Larger fractions get smaller weights. With arbitrary $`m`$ and $`h`$, the weight is $`m/(Th)`$. For a key that survives, and any sessions that run before a split at a step fixed beforehand, the weights the processes surely give, before the split and as the only honest party after it, add up to less than $`Q`$.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Weighted.lean)</sup>

If a disk can be restored while its old process is still alive, this result determines the loss caused by a crash. The attacker can keep the old process alive but isolated while its successor starts, and in that case the crash forfeits the part of the budget that the old process would still have given. Nothing is lost if, before every response, a count is written to a disk that cannot be cloned or rolled back, which [leaves the class](../../proofs/lower-bounds/copies.md#why-each-condition-is-there) of the bound.

Larger signer sets benefit from more honest noise in each response and from fewer disjoint honest groups. When all 25 parties are live, there is one group in place of nine, and a session weighs $`25/(17 \cdot 9)`$ rather than 1. Relative to exactly 17 live parties, the number of signatures the bound permits therefore grows by a factor of $`9 \cdot 9 \cdot 17/25 \approx 55`$. One factor of 9 reflects the single group replacing nine, and the factor $`9 \cdot 17/25`$ reflects the lighter session.<sup>[computed](../../code/calc/bounds/copies.py)</sup>

Provided masks allow a session to leak only when all of its honest signers answer the same request, the bound is tight up to a factor below 2, among rules in which no coin picks the signers.<sup>[proof](../../proofs/lower-bounds/copies.md#sets-of-other-sizes)</sup> One rule that comes this close gives each party its share of the budget and charges it according to the size of the signer set, as [Flurry](../test-skipped/flurry.md) does. Flurry's rare [public refusal of a challenge](../../proofs/lower-bounds/copies.md#the-class) does not take it out of the class. If such a test accepts 99% of challenges, the count of $`2^{28}`$ for wide keys in the example above stands.<sup>[Lean](../../lean/LowerBounds/Copies/Refusing/Main.lean "LowerBounds.Copies.Refusing.wide"), [Lean](../../lean/LowerBounds/Copies/Wide/Main.lean "LowerBounds.Copies.Wide.refusing")</sup>

Under the same masks, and in the absence of restarts or clones, one record kept in memory achieves every division of the budget among set sizes that the bound allows. Each session names an interval within the budget, whose length is fixed by the size of its signer set. A process refuses every other interval, and it answers only if the interval lies at or above the end of the last one it answered ([proof](../../proofs/lower-bounds/copies.md#sets-of-other-sizes); [Lean](../../lean/LowerBounds/Copies/Statement/Rules.lean) for the bound on the total weight).

## Ways around the bounds

Each approach in the tour breaks one of the three hypotheses behind the lifetime bound.

- Local tests ([Rime](../test-split/rime.md)) and secret tests ([Moulin](../test-hidden/moulin-unaided.md), [Graupel](../test-hidden/graupel.md)) hold back the responses that would leak: not every response is revealed.
- [Gyre](../test-opened/wrapped-response.md) runs the test in public and reveals only a response that wraps modulo $`q`$. Over the integers, the response is no longer revealed.
- [Short-lived keys](../test-skipped/short-lived-keys.md) skip the test and retire the key well short of the count, so there is no single long-term key.

In the proofs for short-lived keys, the same statistic is used in reverse. Their simulator starts from one noisy copy of the key, received in advance and with the precision that the sum of $`c^\ast\mathbf{x}`$ over all revealed responses $`\mathbf{x}`$ will eventually reach. From that copy it generates the responses.

A refresh does not escape the bound. It deals new shares of an unchanged secret and so leaves the leak where it was, as TALUS also notes (section 8.3). When shares are short, the refresh also leaks, to an adversary who moves between parties ([proof](../../proofs/lower-bounds/leak.md#refresh), in [Lean](../../lean/LowerBounds/Leak/Statement/Refresh.lean) for additive shares).

Epochs are no help either when the key is uncapped and every set of $`T`$ tests short parts. The observations of a passive adversary that reads the state of fresh random parties in each epoch [add up](../../proofs/lower-bounds/epochs.md#2-the-bound) across epochs under any refresh.<sup>[Lean](../../lean/LowerBounds/Epochs/Main.lean) for vectors and linear estimates, if the key less each set's parts is revealed exactly, with a heuristic for hardness</sup> For that reason, [a renewal of Glaze's key](../test-hidden/glaze-renewal.md) draws the Gaussian vectors that its test reads in place of the key wider from the start and tolerates a few committees.

Rejection and wrapping also make counting unnecessary. One exception is [Rime under two counts](../test-split/rime-capped.md), another the short-life [forms](../../terms.md#form) of Glaze and Pingo, whose test is sized for $`2^{44}`$ attempts by each party rather than the $`2^{60}`$ or more attempts of a long-term key. The proof has that number among its premises. In the short-life forms of [Glaze](../test-hidden/glaze-sized.md#allowance-tied-to-approvals) and [Pingo](../test-hidden/pingo-sized.md), the callers ration [pools](../../terms.md#batch) so as to stay within it, or in some forms the key keeps an [allowance](../../terms.md#cap) in memory.

Besides the approaches above, a capped key can get around the bounds in four ways. The bound on copies is the only one the first escapes. The second and the fourth escape the bound on a shared budget and no other, and Nilas and range keys accordingly also use the first.

- *Never store the share.* After a restart there is nothing to sign with, and [the count vanishes along with the share](../test-skipped/short-lived-keys.md).
- *Generate the key for a known signer set*, so that one honest signer observes every session ([Nilas](../test-skipped/nilas.md)).
- *Share a log* that the attacker cannot fork, where a chain already runs one, or trust hardware that cannot be cloned.
- *Tolerate fewer than $`2T - N`$ corrupt parties*, so that two quorums always overlap in an honest party ([range keys](../chain/range-keys.md)).

Another option, taken by [Flurry](../test-skipped/flurry.md), keeps the key inside the class and accepts the factor lost to the shared budget.

## Open problems

Averaging is not the fastest attack when the noise has sharp edges, and in that case the leakage rate with $`\mathbf{w}`$ hidden is known only from one side. On the standard's nonce, if its low bits go untested and hints are set from $`\mathbf{w}_1`$, a linear program gets the key from $`2^{25.1}`$ attempts (from $`2^{21.7}`$ for a typical key).<sup>[proof](../../proofs/lower-bounds/leak-picked.md#hints-set-from-the-commitment); that a typical key meets the premise [estimated](../../code/calc/bounds/leak-picked.py) on 20 sampled keys</sup> The exact rate is open. Under wide Gaussian noise on $`\mathbf{w}`$, [a smoothed rounding](../test-skipped/smoothed-rounding.md) determines the rate within a factor of four (3.9 at 17 of 17 on rung 2, ML-DSA-65's own lattice problems; the other parameter sets with no [dither](../../terms.md#dither) give 2.30 to 2.88), by an argument over an ideal rounding.<sup>[computed](../../code/calc/variants/smoothed_table.py)</sup>

## Proofs and code

The models and proofs are in [the leak](../../proofs/lower-bounds/leak.md) and [counting and copies](../../proofs/lower-bounds/copies.md), while [leak-demo](../../code/experiments/leak-demo/README.md) runs the attack. [Flooding](../test-skipped/flooding.md) explains how one of our designs meets these bounds.
