# Short-lived keys without the rejection test

A group can sign for the stock verifier (unmodified FIPS 204) without a rejection test, and this page gives the method. Each response leaks a small part of the key. The leak has a bound, and the key is retired before the leak matters. The sections below take up what the responses reveal, how much noise the verifier accepts, when a signer must stop, why the key is still hard to find at that point, and where the count of signatures is kept.

The [tour](../../tour.md) adapts FROST to ML-DSA with an open commitment and masked responses. Its signatures verify at 6 kB per signer. The tour's signer omits the rejection test. The test is the expensive step to share, since its outcome [depends on the joint nonce](../ground/mldsa.md). Each signer instead puts wide Gaussian noise on top of its key and answers every challenge. *Flooding* is the name for hiding a secret under wide noise in this way.

[Threshold Raccoon](https://eprint.iacr.org/2024/184) floods under a 49-bit modulus, large enough to drown the leak. ML-DSA's modulus is too small for that, so each response leaks a small amount of information, and [the leaks accumulate](../walls/leaks-and-counts.md). The counts that follow are for the tour's signer, with its commitment open and its noise at the widest. Widest here means the reference deviations 124,000 and 24,500, neither of which is a hard limit.<sup>[proof](../../proofs/lower-bounds/leak.md)</sup>

- After about $`2^{23}`$ responses, a long-term key is no harder to recover than a fresh ML-DSA key.<sup>[estimated](../walls/leaks-and-counts.md)</sup>
- After about $`2^{29.7}`$ responses, their average rounds to the key.<sup>[computed](../../code/calc/bounds/leak.py), at deviation 24,500</sup> If a public rule picks among 256 challenges, as that signer's does, the average gives way to least squares. When nonces are Gaussian, it succeeds with chance 1/2 after $`2^{38}`$ attempts under any such rule that always picks one and reads no response,<sup>[proof](../../proofs/lower-bounds/leak-picked.md#3-gaussian-nonces-and-whiteout); [computed](../../code/calc/bounds/leak-picked.py)</sup> and after about $`2^{30}`$ under Whiteout's actual rule.<sup>[estimated](../../code/calc/bounds/leak-picked.py)</sup>
- If $`T - 1`$ signers are corrupt, both counts are divided by $`T`$.

The averaging attack has also been run with the second deviation narrowed to 10,500 and the first held at 124,000. It finds the key after $`2^{24.75}`$, $`2^{23.5}`$, $`2^{22.5}`$ and $`2^{20.3}`$ responses at $`T`$ = 3, 7, 17 and 67. At $`T = 17`$, a coalition of sixteen corrupt signers forges after $`2^{22.5}`$ responses.<sup>[measured](../../code/experiments/leak-demo/README.md)</sup> These numbers belong to that run and its deviations, and are not the counts above divided by $`T`$. A hidden commitment puts the two counts at $`2^{26.2}`$ and above $`2^{34}`$.<sup>[estimated and computed](../../code/calc/bounds/leak.py)</sup>

The accumulating leak means that a long-term key would need a cap on its signatures. For the cap to hold, the count behind it must be shared by every clone and every reset of every party. The same protocol is safe if the key is retired early. A *short-lived key* is good for hundreds or thousands of signatures and is retired before the leak makes it unsafe. A long-term credential certifies the next key. The key's count lives in memory and is never written to storage.

Three signers work like this, with different ways of sharing the key:

- [Nilas](nilas.md) writes each key as a sum of exactly $`T`$ shares, and all $`T`$ of its makers sign.
- [Flurry](flurry.md) splits the key into Shamir shares, and any $`T`$ of its makers can sign.
- [Range keys](../chain/range-keys.md) combine Shamir shares with dealt nonces and assume that fewer than $`N/3`$ parties are corrupt.

All three fall under the analysis below. Its numbers use Nilas's parameters.

## The responses as one noisy copy of the key

An ML-DSA key is made of two short parts, $`\mathbf{s}_1`$ and $`\mathbf{s}_2`$, satisfying $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$. Stacking them as $`\mathbf{s} = (\mathbf{s}_1, \mathbf{s}_2)`$ and setting $`\bar{\mathbf{A}} = [\mathbf{A} \mid \mathbf{I}]`$ gives $`\mathbf{t} = \bar{\mathbf{A}}\mathbf{s}`$. A vector with a bar has a part matching each part of the key.

The signer's steps are these:

1. It draws a Gaussian nonce $`\bar{\mathbf{y}} = (\mathbf{y}, \mathbf{y}')`$, split into two parts like the key.
2. It [opens its commitment](../test-hidden/open-commitment.md) completely, publishing $`\mathbf{w} = \bar{\mathbf{A}}\bar{\mathbf{y}}`$ itself rather than only its high bits.
3. Its response is $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$.

The values $`\mathbf{w}`$, $`\mathbf{t}`$, $`\mathbf{A}`$ and $`\mathbf{z}`$ are all public. From them any observer can compute $`\mathbf{w} + c\mathbf{t} - \mathbf{A}\mathbf{z} = \mathbf{y}' + c\mathbf{s}_2`$. Put differently, a session discloses $`\bar{\mathbf{z}} = \bar{\mathbf{y}} + c\mathbf{s}`$, which is the complete key multiplied by the challenge, plus noise of deviation $`\sigma_y`$. It discloses no more than this.

The simplest case is $`c = 1`$, in which $`B`$ sessions are $`B`$ noisy samples of $`\mathbf{s}`$. Their average, a copy of $`\mathbf{s}`$ with noise $`\sigma_y/\sqrt{B}`$, is a sufficient statistic for the samples.

In a real signature the challenge is a polynomial. We handle this by evaluating everything at the 256 complex roots $`\zeta`$ of $`X^{256}+1`$. At these points, multiplying polynomials means multiplying numbers. The argument for $`c = 1`$ then holds at each root after one adjustment. At $`\zeta`$ a response shows $`c(\zeta)\mathbf{s}(\zeta)`$ through noise, and its value is that of $`\lvert c(\zeta)\rvert^2`$ samples. The session's *weight* at $`\zeta`$ is defined as this number. Since a challenge has 49 coefficients $`\pm 1`$, $`\lvert c(\zeta)\rvert`$ cannot exceed 49. On average the weight is 49, and at worst it is $`49^2`$. The roots form 128 conjugate pairs, and the two roots of a pair give equal values, so 128 numbers describe a session's weights.

Suppose that, at every root, the weights of all sessions sum to at most some *budget* $`B`$, measured in samples. In that case a simulator can produce all sessions from the public $`\mathbf{t}`$ and one *noisy copy* of $`\mathbf{s}`$, with noise about $`\sigma_y/\sqrt{B}`$.<sup>[proof](../../proofs/nilas.md#4-lemmas), a step of [the Lean bound for short-lived keys](../../lean/ShortLived/Statement/Bound.lean)</sup>

The simulator borrows its method from Schnorr's proof. For each session it chooses $`c`$ before anything else, samples $`\bar{\mathbf{z}}`$ from the copy, publishes $`\mathbf{w} = \bar{\mathbf{A}}\bar{\mathbf{z}} - c\mathbf{t}`$ and programs the hash to output $`c`$. Many responses with independent noise come out of one copy in the following way. When $`c = 1`$, the simulator adds to the copy $`B`$ fresh noise terms that sum to zero. This gives $`B`$ samples that average to the copy and have the distribution of real samples. With polynomial challenges, it multiplies the copy by each $`c`$ and shapes the fresh noise to make the totals independent, each of deviation $`\sigma_y`$. Suitable noise exists whenever the weights stay within $`B`$. Inside the budget, the argument depends neither on the challenges nor on which sessions the adversary allows to finish.

The argument here generalises the one behind Hint-MLWE ([Kim et al., 2023](https://eprint.iacr.org/2023/623), Lemma 7 and Theorem 1), in which all challenges are drawn in advance from a fixed distribution.

Conditioned on the copy, a Gaussian secret of deviation $`\sigma_s`$ stays Gaussian, and precisions, the inverses of variances, add up:

```math
\frac{1}{\hat\sigma^2} = \frac{1}{\sigma_s^2} + \frac{B}{\sigma_y^2}.
```

The posterior consists of a centre, set by the copy, and a spread about that centre. The centre is determined by the leaks. The lattice problem must hide the spread, a secret of *posterior width* $`\hat\sigma`$. An attacker who [averages responses](../walls/leaks-and-counts.md) ends up with the same statistic as the simulator's copy. The proof and the attack thereby measure the same quantity.

In [Nilas](nilas.md), shares are drawn at several times their final width. Keys are retired at $`\hat\sigma = 7.5`$ in $`\mathbf{s}_2`$ and 26 in $`\mathbf{s}_1`$. A stock secret, uniform on $`-4`$ to $`4`$, has 2.6 in both (Figure 1). The two parts finish at different widths because their noise is bounded by different limits, which are described in the next section. [A later section](#security-of-the-remaining-key) gives the reason these widths suffice.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/short-posterior-dark.svg">
  <img src="../../figures/short-posterior.svg" width="640" alt="The uncertainty left in one coefficient of a share falls as responses accumulate. A key retires while that uncertainty is still three times the width of a standard ML-DSA-65 secret. Larger groups leave each signer less noise, so their curves fall sooner.">
</picture>

**Figure 1.** A key is retired (hexagon) long before its responses pin it down, at a posterior width still about three times that of a stock secret. Each curve follows one honest signer among $`T`$ under Nilas's parameters. It is drawn at the root where the weights have summed highest, and that root is the one that ends the key.<sup>[computed](../../code/calc/short-keys/figure_inputs.py)</sup>

## Noise allowed by the hint

In the formula above, wider nonces make a larger budget possible at the same final width, and a larger budget means a longer life. Verification, however, must still succeed. The verifier recomputes the commitment from the public key and the signature. Its result misses the opened $`\mathbf{w}`$ by a gap. A *hint* in the signature marks the positions where the verifier has to correct its rounding. ML-DSA-65 sets a ceiling of 55 hint bits, and [the gap must be closed within those 55 bits](../test-hidden/open-commitment.md), which is also the case in the threshold scheme [Mithril](https://eprint.iacr.org/2026/013).

The first improvement comes from a public offset. All parties run through 16 fixed shifts and settle on the one under which the low bits of $`\mathbf{w}`$ come least within a fixed margin of the rounding edges. After the offset is chosen, a gap whose coefficients have deviation 20,320 stays within 55 hint bits in 99 of 100 sessions.<sup>[measured](../../code/calc/short-keys/failures.py) on a model of Nilas's row for 17 signers; deviations [computed](../../code/calc/short-keys/figure_inputs.py)</sup> Variances of independent terms are additive. This lets us read the matching variance as the room the hint leaves and split it among the terms of the gap:

- The biggest term, with deviation 16,550, is $`c\mathbf{t}_0`$. It comes from the low bits $`\mathbf{t}_0`$ left out of the public key.
- The rest is $`\sqrt{20{,}320^2 - 16{,}550^2} \approx 11{,}800`$, a third of the variance.
- This remainder has to take in the second parts $`\mathbf{y}'`$ of all signers' nonces, which mask $`\mathbf{s}_2`$. It must also absorb the rounding of commitments that Nilas uses to save bytes.

More shifts widen this room but take more work, and the widening can go as far as the doubling that the tour quotes for [Whiteout](flooding.md).

A corrupt signer knows its nonce and [subtracts it](flooding.md). If $`T - 1`$ signers are corrupt, the honest signer's $`\mathbf{y}'`$ is all that hides $`\mathbf{s}_2`$, and its share of the room is a $`T`$-th.<sup>[measured](../../code/experiments/leak-demo/README.md)</sup> That share goes down as $`1/T`$. From about ten signers on it becomes the binding constraint on the budget, which then declines approximately as $`1/T`$ (Figure 2). Nilas fills the room exactly at 17 signers and at no other group size.

For smaller groups the limit that binds first is a different one, on $`\mathbf{s}_1`$. The verifier grants $`\mathbf{s}_1`$ more room, as $`\mathbf{z}`$ is allowed to reach $`2^{19}`$. Wide nonces, however, mean long responses, and Nilas restricts the coefficients of a response to 18 bits. The outcome is one common budget for every group of nine signers or fewer. For more than 17 signers, the parameter rows set these nonces even narrower, so that responses are shorter or random draws fewer. This leaves their budgets 12.6, 3.6 and 13.4 percent short of what the room allows at 33, 67 and 128 signers.<sup>[computed](../../code/calc/short-keys/lives.py)</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/short-gap-dark.svg">
  <img src="../../figures/short-gap.svg" width="640" alt="The variance that fifty-five hint bits can bear, drawn as a bar. The low bits of the public key take two thirds of it. The signers share the rest, and beside corrupt signers only one slice hides the key: a ninth of the rest for nine signers, a seventeenth for seventeen.">
</picture>

**Figure 2.** The noise that hides the key takes up one signer's slice, or less, of the room left by the hint. At $`T = 17`$, Nilas devotes a sixth of each slice to the rounding of commitments.<sup>[computed](../../code/calc/short-keys/figure_inputs.py)</sup>

## Metering the leak with a ledger

A signer could keep a count of its sessions and stop at a cap. The count leaves no record of which challenges arrived. The proof must then provide for an unlucky streak of challenges at any root and under any key, and this *tail bound* swallows most of a small budget.<sup>[computed](../../code/calc/short-keys/lives.py)</sup>

But the challenges are public, and from them a signer can follow the real leak. In a *ledger* it keeps, for each of the 128 pairs of roots, a running sum of the weights of its sessions. The entries are integers, and the charge booked for a weight is never less than that weight and never more than 1/4 above it.<sup>[Lean](../../lean/ShortLived/Main.lean#L32 "ShortLived.chargeBounds'"), [upper bound](../../lean/ShortLived/Witness/Pins.lean "ShortLived.Witness.chargeIsTight")</sup> The signer turns down any challenge that would carry one of these totals past $`B`$. This way the budget is never exceeded, no matter how the challenges are distributed. At the parameters of Nilas a key also lasts longer than one metered by a count (Figure 3).

One more cost must be counted. A signer *opens* its nonce, revealing its part of $`\mathbf{w}`$, before it learns $`c`$. Because the simulator in [the first section](#the-responses-as-one-noisy-copy-of-the-key) constructs $`\mathbf{w}`$ from a response, the proof counts an opened nonce whether or not it is answered. An open session is accordingly charged the maximum weight, $`49^2`$, until an answer arrives (Flurry reserves for a weight of 640 and refuses any heavier challenge). Overlapping sessions are allowed while the budget has room. A session that is dropped never gets its charge back, and that charge matches the charge of 49 average sessions. A key shared by 17 signers has a budget of $`B = 115{,}500`$ samples. Dropping 48 sessions, charged 2,402 units each after rounding, cuts it to 204. As an answer only has to fit its own charge on top of those of the other open sessions, the 2,606 units left after 47 drops still allow 34 to 37 answers. After 48 drops the budget allows one answer at most, in 48 runs, and after 49 it allows none.<sup>[measured](../../code/calc/security/attacks-nilas-blame.py)</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/short-ledger-dark.svg">
  <img src="../../figures/short-ledger.svg" width="640" alt="The ledger of one key: 128 bars, one for each pair of complex roots, rise with each signature. A signer that only counts sessions must stop early, to leave room for a tail bound. A signer that adds up the bars goes on until the tallest one meets the budget.">
</picture>

**Figure 3.** One simulated key on Nilas's budget at $`T = 67`$, where a ledger gets through 2.7 times as many sessions as a count. At $`T = 17`$ the ratio is 1.5. The count's cap tolerates a failure chance of $`2^{-192}`$ over $`2^{40}`$ keys.<sup>[computed](../../code/calc/short-keys/figure_inputs.py)</sup>

## Security of the remaining key

After the last response the adversary, like the averaging attacker, knows the centre of each share. About that centre the share is distributed as a discrete Gaussian of width $`\hat\sigma`$. At issue is whether $`\mathbf{t}`$ still hides the share.

A stock secret is uniform on the nine values from $`-4`$ to $`4`$. The sum of such a coefficient and any independent integer is uniform modulo 9. In the other direction, a bell-shaped distribution that is uniform modulo 9 [decomposes into a secret coefficient of this kind plus independent noise](../ground/assumptions.md). One way to sample it is to choose an interval of nine consecutive values and then draw a value inside it the way ML-DSA-65 draws a secret coefficient. A reduction can therefore take a sample of the very MLWE problem of ML-DSA-65, whose secret coefficients are of exactly this kind, and itself add the positions of the intervals. The share it then holds has the right distribution.

Modulo 9, a Gaussian is uniform only approximately, and the loss comes entirely from this bias. Coefficient by coefficient, the bias is $`\delta = 2e^{-2\pi^2\hat\sigma^2/81}`$. A value can be up to $`1 + \delta`$ times likelier under the true share than in the reduction, and over the coefficients these ratios multiply. At a width of 26 the bias disappears. At width 7.5 the adversary's advantage is multiplied by the product over the 1,536 coefficients of $`\mathbf{s}_2`$, which is below 1.004.<sup>[Lean](../../lean/ShortLived/Statement/Rows.lean#L33 "ShortLived.RowsFit, ShortLived.rowsFit")</sup> In short, Gaussian keys assume nothing that ML-DSA does not.

The final width $`\hat\sigma`$ is a tunable parameter. Setting it to 6, as Flurry does, costs 0.7 bit of advantage. The payoff is a budget 58 percent larger, wherever the room in the hint is what sets it.<sup>[computed](../../code/calc/short-keys/rows.py)</sup>

## Keeping the count in process memory

A ledger is state, and stored state can be rolled back. [Clones of a party](../walls/leaks-and-counts.md) reset from one backup would each spend the full budget. At $`T = 17`$, one copy of a Nilas ledger spends 1.97 budgets.<sup>[computed](../../code/calc/security/randomness-nilas-ledger.py)</sup> Rollback breaks [Whiteout](flooding.md), the design that keeps a long-term key under a ledger. A restored backup spends the allowance again, and at 17 of 25 about 960 ledgers let least squares recover the key.<sup>[measured, scaled](../../code/calc/security/randomness-whiteout.py)</sup>

Nilas and range keys never write their shares out. The shares live in the memory of the process that holds them, alongside the ledger. Hence the count is lost together with the share, and a restart or an old backup has nothing to count and nothing to replay. A new Nilas process with a fresh source refuses a replay of the old requests at Open, in each of 3 runs.<sup>[measured](../../code/calc/security/attacks-nilas-signing.py)</sup> [McGrew et al., 2016](https://eprint.iacr.org/2016/357) stated this rule for the lower keys of a single hash-based signer.

The disk keeps only ordinary signing keys, which a rollback cannot harm but a thief can use. In Nilas, $`T`$ stolen identity keys certify any key, in 3 of 3 runs, and $`T - 1`$ do not.<sup>[measured](../../code/calc/security/attacks-nilas-keys.py)</sup> Flurry differs here, because a restarted party rebuilds its share from keys on disk. When the process ends, the party loses just its *allowance*, the part of the budget that the process may still spend. A stolen disk reveals that party's share of every key on its list. The share is read from the disk and public bytes, in 3 of 3 runs.<sup>[measured](../../code/calc/security/attacks-flurry-pairs.py)</sup>

The number of keys must then be counted. The proofs lose a factor $`U`$, as any deployment of $`U`$ stock keys does. Here $`U`$ is the number of key shares that honest parties ever draw, and for range keys it is the number of key generations. After a billion keys of 17 signers ($`17 \cdot 10^9 \approx 2^{34}`$ shares), that factor is 34 bits, which a long-term key does not lose. [Nilas's page](nilas.md) estimates how the wide posterior width $`\hat\sigma`$ can make up for it. That estimate concerns an MLWE instance other than the one ML-DSA-65 uses, with a different distribution or size.

Two consequences follow. An adversary can ask for new keys at will, so only a rate limit bounds $`U`$. Verifiers must stop trusting old keys, so each certificate carries dates.

## Sharing and certification

Nilas, Flurry and range keys all depend on the noisy copy, the ledger and the reduction above. They differ in how the key is shared.

[Nilas](nilas.md) makes each key a sum of exactly $`T`$ shares, with local nonces, and the $`T`$ makers sign.

- It tolerates $`T - 1`$ corrupt signers under adaptive corruption.
- After a lie it aborts. The coordinator alone identifies who sent a false opening, a false [vouch](nilas.md) or a long response.
- At 17 of 25 it sends 5.1 kB per signature, and a key can be used for 2,200 signatures ([Table 1](../../tour.md)).

[Flurry](flurry.md) uses Shamir shares under masks, with local nonces, so any $`T`$ or more of the makers can sign. It tolerates $`T - 1`$ corrupt signers under static corruption, and it aborts after a lie.

[Range keys](../chain/range-keys.md) use Shamir shares and dealt nonces, and all parties that are up sign.

- They tolerate fewer than $`N/3`$ corrupt parties. For unforgeability this holds under adaptive corruption with erasure, and for progress it holds under static corruption.
- After a lie, signing continues under an honest coordinator on timely links.
- A false dealing that escapes the spot check on dealings spoils attempts or the key.

A verifier must have a reason to trust each new key, which can come from either of two sources:

- The key's makers sign it with ordinary keys, which the verifier checks against a member list.
- [A long-term threshold key certifies it](nilas-root.md). In that case the expensive signer runs only once per key.

A chain of ordinary certificate authorities offers no third option, since a stock path is only [as strong as its weakest authority](../../proofs/lower-bounds/copies.md#6-cold-starts-and-roots).

## Limitations common to the three designs

- Cloned memory reveals the key. A resumed snapshot can respond to [two challenges on one nonce](../across/state.md). In 3 of 3 runs on Nilas with two of three signers corrupt, two responses of the third on one nonce led to a forgery.<sup>[measured](../../code/calc/security/attacks-nilas-signing.py), [runs](../../code/experiments/resets)</sup> In Lean's game with one honest signer, the forgery follows whenever the two challenges differ and the forged message has a digest of its own.<sup>[Lean](../../lean/ShortLived/Witness/Reused.lean "ShortLived.Witness.reuseForges")</sup> (For FROST, which uses a pair of nonces, the exposure comes one use later, at the third use of the pair.) Cloning the ledger of Nilas or Flurry doubles the budget $`B`$.<sup>[computed](../../code/calc/security/randomness-nilas-ledger.py)</sup>

  For Nilas and Flurry, nonces that are opened, restored and answered once are sufficient.<sup>[computed](../../code/calc/security/randomness-nilas-one-answer.py)</sup> This lets the other parties choose the challenges and, over many open sessions, [forge by a generalized birthday search](../../security/randomness-local.md). After the restore, the commitments have been seen by all parties and are bound to no message.

- Repeated output from the random source can reveal the key too. Nilas hashes a secret, a counter and fresh bytes into its nonces, which guards against a weak source inside one process. No counter goes into Nilas's key shares. If the source repeats at two key generations on one list, the other parties know the second public share in advance and cancel it. That lets them plant a key they chose and forge. The attack succeeded in 3 of 3 runs.<sup>[measured](../../code/calc/security/attacks-nilas-keys.py)</sup>

- A lost memory forfeits budget or the key. How much is lost turns on the sharing. A range key, for instance, tolerates such losses until a third of its parties are lost or faulty. [A lower bound](../walls/leaks-and-counts.md) establishes that no rule avoids this loss when $`T - 1`$ parties are corrupt, assuming processes share only the network and a disk can be cloned or rolled back. At 17 of 25 on a narrow second nonce, 81 starts of one honest party from one backup, each answering 66 times, let sixteen corrupt parties forge. With a count that no restore undoes, not one succeeds.<sup>[measured](../../code/calc/security/attacks-bounds-copies.py), [computed](../../code/calc/security/randomness-nilas-ledger.py)</sup>

- The proofs cover cloning only in part. On paper, [the bounds under resets](../../proofs/resets-short-keys.md) count each cloned run of Nilas as corrupt, whether hash queries are classical or [quantum](../../proofs/resets-lift-short-keys.md). If the host keeps [a count of openings](../../proofs/resets-short-keys.md#9-the-hosts-count) in a store that is never set back, and raises it before each opening leaves, the forgery theorems for Nilas hold at their budgets under resets and unread clones after the set-up, also for quantum queries.<sup>[proof](../../proofs/short-keys-count.md#2-theorems)</sup> Lean checks the rules of the count on a model of host and store in which hashes never collide and no faults occur: over all versions of the host's memory taken together, share commitments each open on one request, nonces each bind one request, and the answered challenges of a share do not exceed its budget.<sup>[Lean](../../lean/Nilas/Statement/Returns.lean "Nilas.Returns.oneLine")</sup> The argument that takes these facts to the bounds on forgery is on paper. This count has no implementation in the crates.

  In Flurry's plain form, the bounds under resets need copied nonces to be known early. Unless ledgers start smaller, or a copied party is treated as corrupt from then on, those bounds lose up to 173 bits at 17 of 25 on ML-DSA-65's own MLWE instance, and under one bit on MLWE at a Gaussian secret ([Table 5](../../proofs/resets-short-keys.md#6-flurry-the-theorems)). A further condition of Flurry's bounds is that a restarted party never gets its allowance from a clone of its old process. Otherwise one snapshot could keep refilling new processes even though no party is corrupt. One run started with 3 ledgers and ended with 60.<sup>[computed](../../code/calc/security/randomness-flurry-gifts.py)</sup>

- New logic runs in the verifier. Its final check is the standard one. Before that check, the verifier validates a certificate for each new key and checks that key's dates.

- A deployment's keys all use one $`\mathbf{A}`$. It comes from a seed that nobody chose, which means a precomputation on it works against all of them.

- Signatures betray their origin. They pass verification, but their $`\mathbf{z}`$ is narrower than that of a standard signer, and $`\mathbf{t}_0`$ is public.

## Related work

[TALUS](../published/published-stock.md) is another design that omits the secret test for a stock verifier. It moves to a new key after approximately $`2^{14}`$ signing attempts. Unlike our design, which opens $`\mathbf{w}`$ and floods, TALUS keeps $`\mathbf{w}`$ hidden and filters nonces before they are needed, through MPC among at least $`2T - 1`$ parties. It shares with Whiteout the need to count across signer sets.

Prior work has analysed the cost of flooding:

- [Agrawal, Stehlé and Yadav, 2022](https://eprint.iacr.org/2022/634) gave a bound on flooding when the number of signatures is bounded.
- [Gür, Katz and Silde, 2024](https://eprint.iacr.org/2023/1318) made flooding cheap by using keys that sign only a few times.
- The flooded session and the structure of the proof come from Threshold Raccoon. It bounds the *hints* (Hint-MLWE's term for the leaked combinations of the key) through their spectrum.
- For threshold decryption, [Hwang et al., 2026](https://eprint.iacr.org/2026/1585) allow adaptive hints.
- [Zhang, Esgin and Steinfeld, 2026](https://eprint.iacr.org/2026/2837) also consider adaptive leakage spread over many rounds.

For single signers, certifying short-lived keys with a long-term key is a well-established practice. [Delegated credentials for TLS](https://www.rfc-editor.org/rfc/rfc9345) follow it, as do Algorand's [ephemeral voting keys](https://developer.algorand.org/docs/get-details/algorand_consensus/) and [state proof keys](https://specs.algorand.co/keys/keys-state-proof). [Albrecht et al., 2025](https://eprint.iacr.org/2025/117) apply the pattern to a hash-and-sign scheme with one signer. In their scheme a Falcon-style key signs online and skips the sampler that hides its trapdoor. Rényi divergence bounds its leakage for up to eight signatures, and its certificate comes from a long-term key.

Three designs elsewhere in the note put the noisy copy (the mean of the responses) to different uses:

- [Rime with share estimates](../test-split/rime-shorter.md) turns the approach around. Its noisy copies are fixed once, its proof reveals them at the start, and it does not drop the rejection test.
- The [warded signer](../test-split/warded-signer.md) retires a share and leaves the key in place. In each epoch the parties flood a fresh share, with a helper rejecting on the rest.
- [A key on small groups that is renewed](../test-hidden/glaze-renewal.md) faces the same sum of precisions under one long-term key, since each committee reveals one more noisy copy.

The ledger tracks a running sum of weights per pair of roots and declines any challenge that would push that sum past the budget. Other work has comparable rules:

- The rule of [Rogers et al., 2016](https://arxiv.org/abs/1605.08294) (section 1.1) sums charges chosen adaptively and halts before the budget.
- [Feldman and Zrnic, 2020](https://arxiv.org/abs/2008.11193) (section 1.1) have each user run such a rule individually.
- [Stingray](https://arxiv.org/abs/2501.06531) (section 4.2) uses local budgets that uphold a common bound in the presence of corrupt parties.

[proofs/nilas.md](../../proofs/nilas.md) has the proofs for the noisy copy, the ledger and the reduction, and the game with one honest signer is stated [in Lean](../../lean/ShortLived/Statement/Game.lean). See also the [parameters](../../specs/nilas.md) and [margins](../across/margins.md).
