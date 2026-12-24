# Noise flooding under the stock ML-DSA-65 verifier

Whiteout, analysed here, is a threshold signer that leaves out the rejection test (the option called "skipping the test" in the [README](../../README.md) and [the tour](../../tour.md)) and relies on noise flooding to protect the key. We present its protocol; the largest noise width accepted by the unmodified ML-DSA-65 verifier of FIPS 204; a reduction to MLWE at a narrower secret width that counts against each signer only the challenges it answers; how the resulting signature budget is divided among the honest signers; and why enforcing that budget requires state shared by every copy of a signer, so that signing becomes a consensus problem.

Whiteout builds on the FROST adaptation from the tour. In that adaptation a second nonce vector allows the full commitment $`\mathbf{w}`$ to be opened, and cancelling masks keep each signer's response hidden until every signer has answered. Dropping the rejection test does not prevent the signatures from verifying under the unmodified verifier, but each one leaks a small amount of information about the key. Noise flooding, following [Agrawal, Stehlé and Yadav, 2022](https://eprint.iacr.org/2022/634), samples the nonces widely enough that each response depends only faintly on the key.

The result has FROST's access structure. Any $`T`$ of $`N`$ parties can sign with $`T-1`$ of them corrupt, using one round before the message is known and two after it. The proof needs each party's piece of the noise to be wide enough, which limits $`N`$ to 132 or 157, by parameter set. In exchange, the number of signatures is bounded. Because the faint dependence accumulates, a key has to be retired after [a few million signatures at most](../../specs/whiteout.md#2-parameters). Each signer has to track how much it has revealed in total, and this total must never decrease.

## The protocol and what a session reveals

An ML-DSA key consists of $`\mathbf{s}_1`$, with five ring elements, and $`\mathbf{s}_2`$, with six, where $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$. In a standard key the coefficients of both parts are small, with standard deviation about 2.6. Whiteout samples the two parts from Gaussians with standard deviations 64 and 8, denoted $`\sigma_s = (64, 8)`$, and in what follows we refer to a standard deviation as a *width*. The reason for so wide a key is given in the next section.

Each party receives from a dealer a Shamir share $`\mathbf{s}_1^{(i)}`$ of $`\mathbf{s}_1`$, together with a seed shared pairwise with each of the other parties, from which the cancelling masks are derived. A session follows threshold Raccoon ([del Pino et al., 2024](https://eprint.iacr.org/2024/184)) as presented in Figure 3 of [Katsumata, Reichle and Takemure, 2024](https://eprint.iacr.org/2024/1033). In that version the first message can be sent without knowing either the message or the signer set. The commitment, like Raccoon's, includes a small error term $`\mathbf{y}'`$ in addition to $`\mathbf{A}\mathbf{y}`$.

1. In advance, party $`i`$ samples Gaussian pieces $`\mathbf{y}^{(i)}`$ and $`\mathbf{y}'^{(i)}`$ and sends a hash of $`\mathbf{w}^{(i)} = \mathbf{A}\mathbf{y}^{(i)} + \mathbf{y}'^{(i)}`$.
2. Once the message and the signer set $`S`$ are known, it opens $`\mathbf{w}^{(i)}`$.
3. It checks each opening against its hash, adds up the openings, derives the challenge $`c`$ locally, and sends $`\mathbf{y}^{(i)} + cL_i\mathbf{s}_1^{(i)}`$, where $`L_i`$ is its Lagrange weight, blinded by masks that sum to zero over $`S`$.
4. The coordinator sums the responses and computes the hint. If the sum falls outside the verifier's bounds, a new session is run.

The check in step 4 reads only values that the coordinator sees anyway. For that reason it is not rejection sampling, and a failed session exposes its values as fully as a successful one and counts against the key's budget of leakage.

Let $`\mathbf{y}`$ and $`\mathbf{y}'`$ now be the sums of the pieces. The response is $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$, and from public data one can compute

```math
\mathbf{w} + c\mathbf{t} - \mathbf{A}\mathbf{z} = \mathbf{y}' + c\mathbf{s}_2 .
```

Consequently every session exposes $`c\mathbf{s}`$ masked by Gaussian noise, which amounts to a noisy linear equation in both parts of the key. Since the challenge has 49 coefficients equal to $`\pm 1`$, multiplying by its conjugate $`c^\ast = c(X^{-1})`$ and dividing by 49 yields a noisy estimate of $`\mathbf{s}`$ itself. With $`\sigma`$ the width of the session noise, averaging $`Q_s`$ such estimates, one per session, fixes each coefficient of the key to a precision of $`\sigma/\sqrt{49 Q_s}`$. This is the reason [leaks accumulate](../walls/leaks-and-counts.md). The average needs challenges with fair signs. The second step of steering below picks among challenges and leaves the average a bias that no count removes, so least squares takes its place, at about the same precision under Whiteout's rule.<sup>[estimated](../../code/calc/bounds/leak-picked.py)</sup>

The unmodified verifier determines which $`\sigma`$ is admissible, whereas threshold Raccoon enlarges the modulus. On the first part, the verifier's bound on $`\mathbf{z}`$ permits a width of approximately 120,000. The constraint on the second part is tighter. When the verifier recomputes $`\mathbf{w}`$ from $`\mathbf{z}`$, the equation above shows that its result is off by $`\mathbf{y}' + c\mathbf{s}_2`$. Every coefficient that this pushes across a rounding boundary has to be corrected by the [55 hint bits](../test-hidden/open-commitment.md) that a signature may carry. This allows a width of about 11,000, and two additional steps bring it up to roughly 25,000. In the first, every signer adds one common small public offset to the nonce. The offset is the best of $`2^{13}`$ candidates, chosen so that $`\mathbf{w}`$ stays clear of the rounding boundaries and requires fewer hints, and with only this step the width reaches about 21,000. In the second, a public score selects one of 256 challenges, built from both roundings of the eight coefficients that lie closest to a boundary. At these widths, as at 11,000 without either step, the hints are enough in nine cases out of ten.<sup>[computed](../../code/calc/whiteout/steering.py)</sup>

## Security as MLWE with a narrower secret

One can regard the key as drawn from a Gaussian prior of width $`\sigma_s`$, with each equation a noisy observation of it. Each observation contributes precision (the inverse of a variance), with the result that after many of them the key is a Gaussian secret as before, but of smaller width. Hint-MLWE ([Kim et al., 2023](https://eprint.iacr.org/2023/623)) formalises this as a reduction, showing that MLWE with such noisy equations provided as hints is as hard as MLWE at the narrower width. The word "hint" here has no connection to the hint that appears in a signature.

How informative an equation is depends on its challenge. Evaluated at a complex root $`\zeta`$ of $`X^{256}+1`$, a product of polynomials becomes a product of numbers. At that root an equation enters with weight $`\lvert c(\zeta)\rvert^2`$, whose average over the roots is 49. A *budget* $`B`$ is chosen to suit the security target. Provided that the weights, summed over all sessions, do not exceed $`B`$ at any root, the key continues to be an MLWE secret, with width $`a`$ in each part given by

```math
\frac{1}{a^2} = \frac{1}{\sigma_s^2} + \frac{B}{\sigma^2} .
```

where $`\sigma_s`$ is the width of the key's prior and $`\sigma`$ is the session noise. An equation carrying the full noise width $`\sigma`$ consumes, on average, 49 units of $`B`$. Sampling the key wide shrinks the first term, and $`a`$ comes to depend almost exclusively on $`B`$. The downside concerns the assumption, which becomes MLWE at widths other than the standard 2.6. That means ML-DSA's lattice problems at other parameters, not at the ones ML-DSA-65 is defined with.

Shortening the key lifetime brings back the stronger basis. Under a much smaller budget, with $`\mathbf{s}_2`$ drawn as wide as $`\mathbf{s}_1`$, the hidden key is almost [a standard secret plus independent noise](../ground/assumptions.md#adding-noise-to-an-mlwe-secret). The assumption then becomes the MLWE problem of ML-DSA-65 as specified (rung 2), reached by a reduction with advice that loses 0.7 bits, as is the case for [short-lived keys](short-lived-keys.md).

Hint-MLWE and the present argument differ on two points.

*The factor 2.* Kim et al.'s Theorem 1 charges the squared $`\ell_1`$ norms of the challenges and loses a factor 2 in the variance $`a^2`$, since its reduction divides the variance into two halves. Threshold Raccoon (Lemma A.5) charges the spectral norm of $`\sum c c^\ast`$ (the largest of the sums above) and still loses the factor 2. We sidestep the loss with a reduction to a form of MLWE defined for this purpose, in which a continuous Gaussian secret is rounded and the solver is told what the rounding removed. Conditioned on all the observations, the key is distributed exactly as the secret of this problem, and the variance survives intact.

*Chosen challenges.* Hint-MLWE takes the challenges as fixed from the outset. That is adequate for a proof that counts all sessions that are started, like threshold Raccoon's (Remark 4.3 of that paper). Whiteout charges a challenge only when a signer answers it. But the adversary decides which sessions to finish after it has seen their challenges, and is free to finish those that weigh most on one root.

To counter this, each signer keeps a *ledger* holding a running sum of weights for each conjugate pair of roots. A root and its conjugate carry the same weight, which leaves 128 sums in total. A signer declines any session that would push a sum beyond its *allowance*, the portion of the budget assigned to that signer (derived in the next section). Prior to opening a commitment, the signer reserves the charge of the heaviest challenge that the choice among 256 permits. Answering settles the reservation. When the session expires, the nonce is erased and the reservation is released. After a restart, it is counted as spent. With the ledger in place, the *adaptive-hint lemma* allows a simulator to answer all chosen sessions from one noisy copy of the key. Chosen challenges are then no more expensive than fixed ones, up to a factor smaller than $`1 + 2^{-29}`$. The proof states [the lemma](../../proofs/whiteout.md#the-adaptive-hint-lemma) and [the count](../../proofs/whiteout.md#counting-the-budget), and [Short-lived keys](short-lived-keys.md) explains both on an example.

Whiteout's unforgeability reduces, without rewinding, to this form of MLWE at width $`a`$ and to ML-DSA-65's SelfTargetMSIS, provided a trusted dealer deals the key, corruption is static and the hashes are random oracles.<sup>[Lean](../../lean/Whiteout/Main.lean#L9 "Whiteout.Main.unforgeable") for classical queries and a given map onto challenges, and [on paper](../../proofs/whiteout.md#6-what-lean-covers) for the step to SampleInBall</sup> The Lean theorem assumes that the map onto challenges, steered ones included, returns 49 nonzero coefficients on every 48-byte hash value, whereas SampleInBall as [specified](../../specs/whiteout.md) can exhaust its 256 bytes. The claim does not reach a map that breaks this assumption ([bounds](../../lean/BOUNDS.md#s67)).

In [this game](../../proofs/whiteout.md#1-model) a message counts as signed once any honest party has opened a commitment for it, and a second signature on a signed message is no forgery.

In the language of differential privacy, the ledger is a privacy filter, which adds up adaptively chosen charges and stops short of the budget ([Rogers et al., 2016](https://arxiv.org/abs/1605.08294), Section 1.1). [Feldman and Zrnic, 2020](https://arxiv.org/abs/2008.11193) run one for each user. [Hwang et al., 2026](https://eprint.iacr.org/2026/1585) also obtain a tight reduction to MLWE for hints with adaptively chosen coefficients. Adaptive leakage is the subject of Leaky LWE ([Lai, Swarnakar and Woo, 2025](https://cic.iacr.org/p/2/3/21); [Zhang, Esgin and Steinfeld, 2026](https://eprint.iacr.org/2026/2837)).

## Division of the budget among signers

One budget, $`B`$, covers the key. Corrupt parties cut sharply into each honest party's portion of it, by two distinct mechanisms. Below, $`f`$ denotes the number of corrupt parties, which here is $`T-1`$.

Take a 2-of-3 setting where party 3 is corrupt. When parties 1 and 3 run a session together, each contributes half of the noise variance. After party 3 subtracts the half it knows, the session exposes the key under party 1's half and no other noise. That amounts to one equation at half the variance, worth as much information as two equations at full noise. The noise is the first quantity divided.

Nothing stops the coalition from signing with party 1 in some sessions and with party 2 in others, and what leaks from both streams concerns the same key. No honest party may then spend more than half of the budget. The budget is the second quantity divided. Between them, the two divisions leave one pair of signers approximately a quarter of the equations, because each session is charged twice the full amount against a budget cut in half.

The count for arbitrary parameters runs along the same lines. The signer set of a nonce is not yet known when the nonce is generated. Each nonce is instead generated for a *class* $`k`$, the size of the largest set for which it is eligible, and carries $`1/k`$ of the variance. A session with $`h`$ honest members exposes the key under their share, $`h/k`$. Its leak is equivalent to $`k/h`$ equations, divided among them at $`k/h^2`$ apiece. Not knowing who is honest, a signer budgets for the worst case, $`h = \lvert S\rvert - f`$. Since any of the $`N - f`$ honest parties might be the only honest one facing the coalition, the allowance of each is $`B/(N - f)`$. Charged to that allowance, a session of $`S`$ costs each member the weight

```math
\frac{k}{(\lvert S\rvert - f)^2} ,
```

which equals $`T`$ if exactly $`T`$ parties sign, with nonces of class $`T`$, and $`f = T - 1`$. In a 17-of-25 group with 16 corrupt parties, an allowance is one ninth of the budget, and a fixed set of 17 has weight 17. The number of signatures available to that set is $`9 \cdot 17 = 153`$ times smaller than the number of equations at full noise that the budget holds. When all 25 sign, the weight drops to $`25/81`$.

Because such counts charge each challenge 49 at every root, they are ceilings. A ledger stops at the largest of its 128 sums; since chance spreads these sums, short lives are shortened the most. Further, the choice among 256 challenges favours those with a short product $`c\mathbf{t}_0`$, which weigh more at the roots where the low part $`\mathbf{t}_0`$ of the public key is small. At 7 of 10 this loses roughly 3%. With the smallest budget, 270,000 equations at full noise, and one fixed set of $`T`$ signers on nonces of class $`T`$, a simulation with uniform commitments, keys and candidate challenges has this set answering about 9,000 sessions at 7 of 10, 1,600 at 17 of 25 and 80 at 67 of 100. At the mean charge, [the specified ledger](../../specs/whiteout.md#4-the-ledger), which also holds back a remainder for the proof and one reservation, would admit 9,547, 1,718 and 105.<sup>[estimated](../../code/calc/whiteout/sessions.py)</sup>

There is no escaping the second division when any $`T`$ may sign and the honest parties share no state. [Cloning the coalition](../walls/walls.md#cloning-the-corrupt-coalition) demonstrates this: an attacker stores the state of its corrupt parties and runs one copy of them next to each honest party.<sup>[Lean](../../lean/LowerBounds/Copies/Pooled/Main.lean "LowerBounds.Copies.Pooled.sure") for counts of responses</sup> Stingray ([Sridhar, Sonnino and Kokoris-Kogias, 2025](https://arxiv.org/abs/2501.06531), Section 4.2), too, maintains a common bound against corrupt parties with local budgets.

## Enforcing the count

The counting above presumes that a signer's ledger never goes down. A cloned or restored party resumes from a stale total. An overspent budget narrows the hidden key rapidly, long before least squares would recover it outright, at about $`2^{30}`$ equations by estimate. A second premise is that no nonce is ever used twice. With a clone that holds a nonce, the $`T-1`$ corrupt parties can obtain the key in two sessions, because two responses to two challenges on one nonce no longer hide the share. Wherever the check made at a write fails to catch it, memory corruption that lowers a ledger has the effect of a rollback. An adversary that can overwrite chosen bytes of a party's memory is regarded as having corrupted that party.

More requirements follow from the count. Resharing preserves the key, so the unspent budget must be transferred to the new shares. Whiteout's proof covers one dealt key and no resharing. A silent party cannot pass its allowance on, and that allowance is lost. A corrupt coordinator or signer can use up all of the budget on sessions that end without a signature, with no party identified. None of these requirements apply to FROST.

The table lists mechanisms that enforce the count without consensus, each limited in some way.

| Repair | What it gives | Where it stops |
|-|-|-|
| a monotone counter outside the disk | safe restores | it needs trusted hardware or a service |
| a budget that accrues with time until an expiry | no write after the deal; crashes, and restores from any backup of a dealt key, are harmless if no clock runs fast, no date lags, one process runs at a time, no memory image is resumed and the random source never repeats | clones side by side each accrue the rate |
| *witnesses*: further parties that share the charge of each session with its signers | each of the $`m'`$ parties of a session pays $`1/(m' - f)`$ of its leak, so at the mean charge one set of signers can spend the share $`(m' - f)/(N - f)`$ of the budget, which is over a half if $`m' \gt (N+f)/2`$ (a sketch) | they still keep counters, and the same parties get more sessions by all simply signing |
| deterministic nonces with a proof | no nonce serves twice | clones still spend twice |
| one-time material held in memory only, under a hash (the *tag*) posted on a log; only the holder acts for its party | a clone from disk is silent in each batch whose tag it did not draw, so any number of clones keep the budget, on a log that does not fork and with a random source that the clones do not share | it needs a log; a restarted party has lost its material and counts as silent, and a resumed memory image may exist twice and counts as corrupt |

In the single-signer setting, [McGrew et al., 2016](https://eprint.iacr.org/2016/357) (sections 3 and 5.1) store one-time keys in volatile memory and warn of the risk posed by a cloned image.

[Every local rule falls short](../walls/leaks-and-counts.md). An adversary can start many clones of an honest signer from one disk image and run a session with each of them, next to a clone of the $`T-1`$ corrupt parties. Because no clone can detect that it is one, [the merging lemma](../../proofs/lower-bounds/copies.md#1-worlds-that-do-not-hear-each-other) implies that each answers as a lone process would, and their responses accumulate.<sup>[Lean](../../lean/LowerBounds/Copies/Statement/Net.lean)</sup> The argument covers any rule that decides before the challenge arrives, including one that reads the nonce. Its conditions are that each challenge is fresh and chosen by no rule, and that the copies run concurrently, each next to a copy of the $`T-1`$ corrupt parties. The key can then be recovered from the responses.<sup>[proof](../../proofs/lower-bounds/copies.md#the-class)</sup> That class excludes choosing the best of 256 challenges, but there, too, least squares recovers the key, if the clones draw fresh bytes and the class and signer set of a session do not depend on earlier responses.<sup>[proof](../../proofs/lower-bounds/leak-picked.md#3-gaussian-nonces-and-whiteout)</sup> Any rule that weighs the nonce against the challenge is rejection sampling.

Bounding a sum over clones is impossible without state that the clones share. Any cap on signatures, high or low, can only be enforced through such state, and that makes signing a consensus problem.

## Related designs

Designs of three kinds avoid the count.

- **Rejection test.** Nothing accumulates in [Rime](../test-split/rime.md), [Moulin](../test-hidden/moulin-unaided.md), [Graupel](../test-hidden/graupel.md) and [Gyre](../test-opened/gyre.md), because each still runs a rejection test.
- **Existing log.** [Tarn](../chain/obstacles.md#tarn), a key for a changing committee, takes its cap from a log that is already running.
- **Short-lived keys.** [Nilas](nilas.md), [Flurry](flurry.md) and [range keys](../chain/range-keys.md) still flood, but their count ends with the process, long before the cap. In Nilas and range keys the share ends along with the count. Flurry, Whiteout's session on a short-lived key, rebuilds its share from keys on disk. If the parties generating the keys do not vouch for them, a long-term key [certifies each new one](nilas-root.md).

TALUS ([Kao and Chang, 2026](https://arxiv.org/abs/2603.22109v5)) is another design that caps each key. On ML-DSA-65 the key is rotated after about $`2^{14}`$ signing attempts (one attempt pairs one nonce with one challenge), a limit dictated by a leak on $`\mathbf{s}_2`$ (version 5, sections 8.3 and 8.4). The paper further shows (Theorem 3 and Appendix C) that after about $`2^{30}`$ signatures, sums of bounded uniform pieces reveal $`\mathbf{s}_1`$.

A cap also remains in several variants, and all but the multisignature and the imported key stretch it:

- noise from [jointly secret signs](obstacles.md#flooding-with-jointly-secret-signs) that no $`T-1`$ parties know, with its count on a shared log;
- [an interactive multisignature under summed keys](obstacles.md#smaller-ideas), and [an imported key](obstacles.md#importing-a-standard-key);
- [a format with more room](obstacles.md#relaxing-the-signature-format): more hint bits than the standard 55, or a category 3 key in ML-DSA-87's format;
- [noise contributed by absent holders](whiteout-helped.md);
- [a commitment hidden by coarse rounding](smoothed-rounding.md);
- [a public window that tests its low bits](../test-opened/capped-window.md).

Flooding is used more narrowly in two designs. In the [warded signer](../test-split/warded-signer.md) only a fresh share is flooded, and that share ends with its epoch. A [flooding budget](flood-budget.md) supports a signer with no cap while a new signer set waits for its batch.

The noise flooding here is that of Agrawal, Stehlé and Yadav. Whiteout's session is the threshold Raccoon of del Pino et al., in Katsumata, Reichle and Takemure's version. The narrower key is the Hint-MLWE of Kim et al., and each signer's ledger is Rogers et al.'s privacy filter.
