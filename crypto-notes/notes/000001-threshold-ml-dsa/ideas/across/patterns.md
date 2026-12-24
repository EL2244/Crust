# Recurring patterns

Sixteen techniques recur across our designs, attacks and lower bounds, and they are gathered here. Most of them act as a tool in one design, an attack in another and a lower bound in yet another. Each is first stated in a small example and then followed through the designs that use it, with links to the pages that cover those designs in full. The superscript after a result gives the kind of evidence behind it, one of Lean, proof, sketch, computed, measured or estimated, with the meanings given in [the tour](../../tour.md). The patterns form four groups, by how secrets are hidden, when values are bound, which parties take part, and where a reduction places its hard instance.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/patterns-grid-dark.svg">
  <img src="../../figures/patterns-grid.svg" width="640" alt="A grid of sixteen patterns against nine families of designs, with Serac, Frazil and Yedoma in Moulin's family and Nunatak in Gyre's. It marks where this note shows the pattern or its cure in use, where the pattern breaks or limits a form, and where a lower bound rests on it.">
</picture>

**Figure 1.** The places in this note where each pattern appears, whether as a tool or a cure, as the cause of a break or a limit, or as the basis of a lower bound. Variants we do not use are counted under their family. Serac, Frazil and Yedoma are counted under Moulin, and Nunatak, including Nunatak on cores, under Gyre.

Some of the cases below involve design variants that leak or fail. Each one appears because its failure gives the reason for a rule in the design as specified. Nunatak on cores is a form of Nunatak that does most of its work before signing (pattern 2).

Below appear five designs that the tour covers briefly or skips. Each is an idea described on a separate page.

- [Tracked Moulin](../test-hidden/moulin-tracked.md) is an MPC signer with $`T-1`$ corrupt parties, and unaided Moulin borrows its nonce and its test from it. The security of tracked Moulin itself is an open problem, which its page states.
- [Flurry](../test-skipped/flurry.md) is a short-lived key usable by any $`T`$ of the parties that created it.
- [Varve](../seeds/varve.md) is a seed prepared by a committee for every view of a chain, meaning every round of the chain's consensus.
- [Varve keys](../seeds/varve-keys.md) are ML-KEM keys, prepared by a committee in the same manner.
- From a single shared lattice key, the [split seed](../seeds/seeds-from-one-key.md) draws a random value for every view. A quorum computing this value sums the noisy key shares held by its members, and the noise therefore differs from one quorum to another.

## Hiding secrets

### 1. Wrapping and short values

Consider a shared secret $`x`$ modulo a prime and a shared uniform value $`r`$ that is used once. The difference $`x - r`$ is uniform, which allows it to be opened. Adding the opened value to shares of $`r`$ produces shares of $`x`$. Like a Schnorr response, this difference wraps around the modulus.

Moulin opens [its scalar test](../test-hidden/one-scalar-test.md) under such a mask, and does the same when it [loads and reshares its key](../test-hidden/moulin-keys.md). [Gyre's response](../test-opened/wrapped-response.md) relies on this step too, but there the mask enters the commitment $`\mathbf{w}`$ as well, and the challenge is computed from the high bits of that commitment. Hiding that part requires two further short masks and MLWE.<sup>[Lean](../../lean/Gyre/Online/Proof/LawView.lean#L50 "Gyre.Online.uniformView"), for a uniform sample</sup>

Short values cannot wrap, which explains both why ML-DSA must reject and why a response that skips the test [leaks](../walls/leaks-and-counts.md). With 17 of 25, sixteen curious parties recover the key after between $`2^{22.4}`$ and $`2^{22.8}`$ responses that skip the test. With a rejection test in place, they do not.<sup>[measured](../../code/experiments/leak-demo)</sup>

Shortness helps as well. If two integers below $`q/2`$ in size agree modulo $`q`$, they are equal. It follows that a congruence between short values holds over the integers, and from there modulo any other prime. It is used in three designs.

- Unaided Moulin checks random sums of short values under large weights, splitting each weight on a product into small digits so that no sum wraps. Consequently, a claim shown modulo its ciphertexts' modulus also [holds modulo the prime of its shares](../test-hidden/preprocessing-engine.md).<sup>[Lean](../../lean/MoulinUnaided/Engine/Main.lean#L6 "MoulinUnaided.engine_realizes"), as a step of the engine's theorem</sup>
- One idea for signature aggregation commits to bits a single time and reads them [modulo 2 for SHAKE and modulo <i>q</i> for the ring equation](../aggregate/lattice-aggregate.md).
- [Pingo](../test-hidden/pingo.md) masks each value it sends with a short integer, and a short sum therefore shows that the value is short. Its equations, over a 255-bit prime, consequently hold over the integers. Over the integers, a sum of three squares shows that a number is not negative, and so establishes a range.<sup>proof</sup>

Problems appear at the junction of two moduli. Moulin computes modulo its prime $`P`$, yet needs shares of $`\mathbf{s}_1`$ modulo $`q`$. Since a mask that must not wrap modulo $`P`$ cannot be uniform modulo $`P`$, every such conversion of the key [leaks a little](../test-hidden/moulin-keys.md), a leak that the proof accounts for.<sup>proof</sup>

The seed-based designs (Serac, Frazil and Yedoma) take another approach. Their parties expand masks from jointly held seeds, and each mask is thus a sum of *pieces*, one for each seed, known to every holder of that seed. Because a holder can scale each of its pieces by itself, a single opened value can be read in several moduli.

- [Serac](../test-hidden/serac.md#computing-the-test-and-releasing-the-response) reads the same opened value modulo $`2^{17}`$ and also modulo a prime.<sup>proof</sup>
- [Frazil](../test-hidden/frazil.md#signing-in-three-rounds) additionally reads it modulo small primes, rounding every piece randomly.<sup>[proof](../../proofs/frazil.md#5-the-theorem)</sup>

Wraps can also be forced by a cheater. In one variant of tracked Moulin, a resharing step moves the key to new shares by opening a masked sum. Together with one corrupt dealer, the coordinator adds roughly $`P/2`$ to this sum. This makes the wrap depend on a secret, and a consistency check then exposes whether it happened. In a model of that step at 2 of 3, every resharing the parties approved leaked 4.3 bits of the key. In a variant with ternary secrets, all 1,792 coefficients were recovered after 645 approvals.<sup>measured: [demo](../../code/experiments/reshare-leak/examples/demo.rs), [script](../../code/calc/security/attacks-moulin-tracked-resharing.py)</sup>

### 2. Carries in the high bits

The high bits of a sum are not the sum of the high bits, since carries come up from the low parts. The tens digits of 17 and 25 add to 3, yet their sum, 42, has 4 as its tens digit.

The point matters for ML-DSA, whose challenge is computed from the high bits of $`\mathbf{w}`$. Every coefficient lies in some cell of a fixed grid, and the high bits identify that cell. When $`\mathbf{w}`$ is a sum of values held by the parties, a coefficient close to the edge of a cell can end up in a different cell from the one the parts indicate.

The designs take three approaches to this.

- Edge avoidance. Shifting the nonce by a small public offset moves $`\mathbf{w}`$. Rime, Glaze, Pingo, Moulin, Frazil, Graupel and Nilas each test a few thousand offsets (16 in the case of Nilas) and [choose the offset](../test-hidden/open-commitment.md) among those leaving few coefficients close to an edge, which reduces the number of hints needed. TALUS, a published signer, instead throws away any nonce with a commitment too close to an edge [[Kao and Chang, 2026](https://arxiv.org/abs/2603.22109v5), §4].
- Carry publication. This is the role of ML-DSA's hint. With the split seed, the low digits of each party's value are published beforehand. They determine every carry apart from values lying in a thin zone beside an edge.
- Secret carry computation. For this, Gyre spends [24 products per coefficient](../test-opened/wrapped-response.md). Where each party holds an entire summand of $`\mathbf{w}`$ and not a share of one, the carry comes from a binary adder over the top bits of the summands, and [Nunatak](../test-opened/nunatak.md) requires nothing beyond that adder. [Yedoma](../test-hidden/yedoma.md) obtains the exact carry. Once the message arrives, its norm tests look only at the few values close to an edge.<sup>proof</sup>

Nunatak on cores shifts most of the adder's work to before signing starts and before any nonce is drawn, running it on digit values prepared ahead of time. Each signing then opens those values [only coarsely](../test-opened/nunatak-cores.md#rounding-the-commitment). In Nunatak on cores and in Serac, the parts left unopened are reused.<sup>proof</sup>

The first approach needs a single value that every party sees identically. The split seed lacks such a value, since each quorum sums the noisy shares of its members and therefore sees noise specific to that quorum. A value close to an edge may then round either way, leaving a [small chance](../seeds/seeds-from-one-key.md) that two quorums derive different seeds. Publishing the low digits does not eliminate this chance, but it does make the bad case visible beforehand.

### 3. Smoothing

Take a Gaussian integer whose deviation is a few times $`P`$ and reduce it modulo $`P`$. The result is close to uniform. Lattices behave the same way, and the width beyond which this holds is called the *smoothing parameter* of the lattice ([Micciancio and Regev, 2007](https://doi.org/10.1137/S0097539705447360)).

For a nonce made of two parts, $`\mathbf{y}`$ and $`\mathbf{y}'`$, each of that width, $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'`$ is almost uniform ([Lyubashevsky, Peikert and Regev, 2013](https://eprint.iacr.org/2013/293), Corollary 7.5).

Rime relies on this fact. By an *attempt* we mean a single nonce paired with a single challenge. When Rime rejects an attempt, all it reveals is an almost uniform value plus a reject bit with an almost fixed bias.<sup>[Lean](../../lean/Rime/Statement/Further.lean#L173 "Rime.Smoothing")</sup>

Other designs achieve this effect at lower cost.

- Moulin and Graupel test only part of the nonce, and [additional noise that the test ignores](../test-hidden/open-commitment.md) plays the same role.<sup>proof</sup>
- Serac draws this extra noise afresh for every attempt, which lets a nonce that was not tested be used in a further attempt.<sup>proof</sup>
- A Yedoma nonce consists of five polynomials. Two mask whatever a rejection by the test on the low part reveals, and this leaves the remaining three usable in another attempt.<sup>[proof](../../proofs/yedoma.md#5-views)</sup>
- Gyre instead relies on MLWE to hide its rejected attempts, since masks of that width would [seldom pass](../test-opened/wrapped-response.md#leakage-from-rejected-attempts) its public test.<sup>[computed](../../code/calc/gyre/circuit.py)</sup>

This fact also provides randomness at low cost. Decryption in the BGV encryption scheme has two steps. It removes the key's contribution to a ciphertext and then reduces what is left modulo the plaintext modulus. Hence a raw ring-LWE sample is an encryption of the noise it contains. If that noise exceeds the smoothing parameter of the plaintext modulus, the plaintext is nearly uniform, even though nobody drew or encrypted it. Tracked and unaided Moulin obtain their [random shares](../test-hidden/preprocessing-engine.md) in this way,<sup>Lean, for unaided Moulin</sup> as does Graupel for its [encrypted seed](../test-hidden/graupel-seed.md).

### 4. The attack is the simulator

We work with one coefficient, challenges $`c_i = \pm 1`$, Gaussian nonces of deviation $`\sigma`$ and no rejection. An attacker observing the responses $`z_i = y_i + c_i s`$ takes the mean of the values $`c_i z_i`$. Once $`Q`$ responses are in, its estimate is $`s`$ plus noise of deviation $`\sigma/\sqrt{Q}`$. This attack is exactly the [bound on the life of a key that skips the test](../walls/leaks-and-counts.md). Run on groups ranging from 3 of 5 to 67 of 100, it recovers the key.<sup>[measured](../../code/experiments/leak-demo)</sup>

The argument also works the other way. An attacker holding that average learns nothing further about $`s`$ from the individual responses. That is why a simulator handed one noisy copy of the key ($`s`$ plus noise of deviation $`\sigma/\sqrt{B}`$) can answer any $`B`$ sessions, adaptively chosen challenges included.<sup>[proof](../../proofs/nilas.md#4-lemmas)</sup>

For a key that is itself a discrete Gaussian, the part the copy leaves unknown is a narrower discrete Gaussian, an MLWE secret of another width [[Kim et al., 2023](https://eprint.iacr.org/2023/623), Theorem 1]. In a proof, the leaks can be paid for by narrowing the secret, with only a slight loss in advantage. The argument is valid up to a *budget* of $`B`$ sessions, and those sessions must be counted.

Several designs spend a budget of this kind.

- Nilas spends it across a key's lifetime.
- Rime spends it just once, on [noisy estimates of its shares](../test-split/rime-shorter.md), and those estimates leave it shorter values to hide. [Glaze](../test-hidden/glaze.md) at $`N \gt T`$ and Pingo with Gaussian keys make the same kind of spend.
- The engine of unaided Moulin spends it in order to [keep its masks narrow](../test-hidden/preprocessing-engine.md).
- The [warded signer](../test-split/warded-signer.md) is at the idea stage. It steers the leak onto a share that it discards when each epoch, a fixed period of signing, comes to an end.
- Whenever Glaze's key is [renewed](../test-hidden/glaze-renewal.md), each committee discloses one more copy, which is why all copies are drawn wider from the start.

### 5. One secret under two multipliers

A nonce $`\mathbf{y}`$ reused under two challenges leads to the responses $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ and $`\mathbf{z}' = \mathbf{y} + c'\mathbf{s}_1`$. From these, anyone can compute $`(c - c')\mathbf{s}_1`$ and then the secret. Division by $`c - c'`$ recovered $`\mathbf{s}_1`$ on all five keys tried, and a signature forged on a fresh message passed verification.<sup>[measured](../../code/calc/security/randomness-two-signatures.py)</sup>

A process [cloned or reset](state.md) from a snapshot does exactly this: it replies again with the same nonce, now to a new challenge.

- This breaks every design that prepares nonces ahead, unless a *sound* signer (honest, not cloned, with fresh randomness) takes part or a counter or log outlives the copy. Two signatures led to a forgery both on a toy with nonces prepared in advance and on the crates listed in the script's table.<sup>measured: [toy](../../code/calc/security/randomness-compiler-limits.py), [crates](../../code/experiments/resets)</sup>
- Some designs, Nilas among them, reveal the cloned party's share even when a sound signer is present. In Nilas only the coordinator learns the cloned share, at $`T = 3`$ and at 17, though no forgery comes of these runs.<sup>measured: [runs](../../code/experiments/resets), [script](../../code/calc/security/attacks-nilas-signing.py)</sup>
- With a pair as its nonce, FROST breaks only after one more reuse.

The multiplier does not have to be a challenge. In the equations above, a MAC key can take the challenge's place. One example is [the first step from Gyre to unaided Moulin](../test-hidden/moulin-steps.md#step-1-wrapped-response-with-dealt-mac-keys), whose openings are authenticated under long-term MAC keys. In the absence of a dealer, a cheater can use one key $`\Delta`$ at set-up and another, $`\Delta'`$, in preprocessing. From the tags, the cheater then learns the inner product of $`\Delta - \Delta'`$ with $`c`$ times the signing key, six linear equations per attempt. About 214 attempts later, the cheater held the whole key.<sup>[measured](../../code/calc/security/attacks-gyre-unlinked-mac-keys.py)</sup>

None of this needs a cheater. Two honest programs may differ on a Lagrange weight, as can happen across an upgrade. When unaided Moulin runs without its hashes, a wrong Lagrange weight reveals a noisy share on each accepted attempt, while the conversion's other weights reveal 21 exact equations on every failed resharing.<sup>[measured](../../code/calc/security/randomness-moulin-unaided-builds.py)</sup>

The defence is to ensure that no mask is ever combined with more than one multiplier.

- A nonce is used once only, as is a [MAC key](../test-hidden/cover.md).
- Glaze binds many attempts under the same mask, but [opens only one of them](../test-hidden/glaze.md#proving-the-released-attempt).
- Keyed on the whole request, pairwise masks fail to cancel if two signers saw different things [[Espitau et al., 2024](https://eprint.iacr.org/2024/496); [Katsumata et al., 2024](https://eprint.iacr.org/2024/1033), §3.2]. Flurry, the short-lived key described above, keys its masks the same way.

As for upgrades, a party can hash each value it derives into the masks (a weight, say). This shrinks the leak but does not close it.<sup>[proof](../../security/randomness.md#4-compiler)</sup> With this hashing in place, a program that differs from a correct one in a public value reveals nothing when run beside it. Still visible, however, are a difference in the secret part, a flaw shared by all programs, and a wrong weight in the presence of $`T-1`$ cheaters.<sup>measured: [traps](../../code/calc/security/randomness-compiler-traps.py), [weights](../../code/calc/security/randomness-moulin-unaided-builds.py)</sup>

## Binding and the commit point

An MPC signer begins by preparing values that are independent of the key. The key enters the run at the *commit point*, after which it is opened under one-time masks that wrap, following pattern 1. Figure 2 places the commit point alongside patterns 1, 6, 8 and 16.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/patterns-run-dark.svg">
  <img src="../../figures/patterns-run.svg" width="640" alt="One signing run on a time line, cut by the commit point at which the key enters.">
</picture>

**Figure 2.** One run of an MPC signer, labelled with pattern numbers.

### 6. Random linear checks after the values are fixed

A claim that many values $`a_j`$ are all zero modulo a prime $`P`$ can be checked by fixing the values first, then drawing random weights $`r_j`$ and testing whether $`\sum_j r_j a_j = 0`$. A false claim passes with probability $`1/P`$.

This is the mechanism behind [majority Moulin's check of a batch](../test-hidden/moulin-majority-preprocessing.md), unaided Moulin's final check and [the check value of Varve](../seeds/varve.md).

Some checks take their weights from a hash instead. Examples are [Gyre's test of dealings](../test-opened/gyre.md), which checks the shares that each party deals, and Pingo's check of *scores*, the values that its joint test reads. Since a cheater may then try many sets of weights, a larger field is needed to compensate. For Varve, a birthday match would go as far as halving the bits. Across four small sizes, the calls needed track the square root of the space,<sup>[measured](../../code/calc/security/attacks-varve-hashed-coin.py)</sup> and for full-size parameters they number roughly $`2^{123}`$.<sup>[computed](../../code/calc/security/attacks-varve-hashed-coin.py)</sup> That is why, in Varve, the weight is a coin that remains a shared secret until the values are fixed.<sup>[proof, for the count of calls](../../proofs/seed-forms.md#hashed-coin)</sup>

A check with random weights or masks is no stronger than the smallest prime factor of its modulus. A shift in one factor $`p`$ gets past one combination with probability $`1/p`$; at $`31 \times 1{,}000{,}003`$ the rate is 0.032, and at $`769^4`$ it is 0.0012.<sup>[measured](../../code/calc/security/attacks-graupel-moduli.py)</sup> The engine of unaided Moulin is a case in point. Were its modulus to have a 26-bit factor, an error modulo just that prime would pass too often. Runs at $`p`$ = 3, 5 and 7 show that its four equations let such an error through with probability $`p^{-4}`$, which at 26 bits means $`2^{-104}`$.<sup>[measured, scaled](../../code/calc/security/attacks-moulin-unaided-check.py)</sup> For this reason the engine uses primes of 34 bits or more.<sup>[sketch](../test-hidden/preprocessing-engine.md)</sup>

Graupel is subject to the same fact. Its *lock* protects the response $`\mathbf{z}`$ from an error added by a cheating coordinator. Instead of [the lock](../test-hidden/graupel-lock.md), one could hide $`\mathbf{z}`$ under one random mask times that error, modulo $`769^4`$. This modulus has 769 as its sole prime factor, and for an error that is a multiple of $`769^3`$ the product ranges over just 769 values, i.e. 9.59 bits. The lock itself handles the error digit by digit in base 769. When a single term covered the entire error, 10 of 14 attempts opened on a false report; with a separate term per digit, none did.<sup>[measured](../../code/calc/security/attacks-graupel-cascade.py)</sup> For more, see [Graupel's checks](../../security/composite-moduli.md).

The coin that draws the weights must also be fixed. If its Shamir shares are not yet required to lie on one polynomial, each set of parties that may stay honest defines a different coin, and an adversary that corrupts parties late can [pick the survivors](adaptive.md) whose coin passes.<sup>[measured, on majority Moulin](../../code/calc/security/adaptive-moulin-majority-survivors.py)</sup>

The challenge obeys a related rule. A session may end at any of several *points* $`(\mu, \mathbf{w}_1)`$. The request must be bound before the cheaters can list these points; otherwise they search that list offline for two messages that share a challenge. When the sum comes late, on Rime at 2 of 3, this search yields a forgery in roughly $`2^{115.4}`$ calls.<sup>[measured, scaled from cuts of 24, 32 and 40 bits](../../code/calc/security/attacks-rime-late-sum.py)</sup>

A lower bound dictates how large that search space must be. The bound's hypotheses are a corrupt coordinator, one corrupt signer not co-located with it, a fresh request picked by the pair, and signers that query the hash as an oracle in runs of at most $`2^{89}`$ calls. With these in place, [one online round](../walls/rounds.md) at ML-DSA-65 must enlarge that search space by a fixed amount for a forgery to cost $`2^{192}`$ classical hash calls. The figures below concern sessions that almost always produce a signature, and they exclude the work of moving a signature to its target message.<sup>[Lean](../../lean/LowerBounds/Rounds/Main.lean)</sup>

- When every signer computes the challenge itself from the final point, the space must grow by roughly 155 bits.<sup>[Lean](../../lean/LowerBounds/Rounds/Main.lean "LowerBounds.Rounds.named_points65"), with one oracle row a message</sup>
- Otherwise, at 17 signers, the required growth is 146 bits.<sup>[Lean](../../lean/LowerBounds/Rounds/Main.lean "LowerBounds.Rounds.few_points65, LowerBounds.Rounds.share_figures"), in the same model</sup>

Where a hashed factor is the only thing that picks among commitments known in advance, the two figures rise to about 157 and 149 bits.<sup>[proof](../../proofs/lower-bounds/rounds-factor.md#1-a-free-field)</sup>

Accordingly, Rime and Nilas commit first and open later.

This order also limits what cheaters can choose. A *late coin* is not tossed until the values that it acts on are committed. Such a coin can [shift an open commitment](../test-hidden/moulin-two-rounds.md), which in Frazil then needs no check, or convert a committed vector into an [honest Gaussian draw](../test-hidden/glaze.md).

### 7. An abort is a reroll

A party able to halt a run once it has seen the output gets to pick among outputs.

In our key generations, a single cheater or the coordinator can stop once the key is visible, and when half of the parties are corrupt, no protocol can prevent this [[Cleve, 1986](https://doi.org/10.1145/12130.12168)]. Hence the reduction has to guess which run counts, and the bounds for Rime, Glaze, Pingo, unaided Moulin, Serac, Frazil, Yedoma, Graupel and Gyre drop by one bit every time the number of runs doubles.<sup>[proof](keys.md)</sup> Making the choice is easy. Forcing $`b`$ chosen bits of the key needs roughly $`2^b`$ runs; unaided Moulin requires 1.3, 3.6 and 8.6 runs for 1, 2 and 3 bits, and the same goes for $`b`$ = 2, 4 and 6 in Rime.<sup>measured: [Moulin](../../code/calc/security/attacks-moulin-unaided-keys.py), [Rime](../../code/calc/security/attacks-rime-runs.py)</sup> No attack we are aware of converts this choice into a forgery.

With seeds, the choice amounts to a genuine bias. When leaders combine their reveals into a running seed, $`j`$ consecutive corrupt leaders select among $`2^j`$ values.<sup>[computed](../seeds/seeds.md)</sup> Runs with 1, 2 and 4 such leaders attain 2, 4 and 16 seeds.<sup>[measured](../../code/calc/security/attacks-seed-leaders.py)</sup>

On a chain with fewer than a third of its parties corrupt, the group key can escape this. Before the key is revealed, a block settles which run counts. From then on the key opens regardless of the cheaters' actions, so halting no longer selects anything.<sup>[proof that the reduction's guess goes, on conditions](../../proofs/many-keys-runs.md#3-a-log-that-names-the-run); sketch of the opening at the end of that section</sup>

### 8. Open only what is dead

A run that fails before the commit point contains nothing that needs hiding. Within a batch of nonces, every party can then disclose its seeds, letting an honest coordinator rerun each of them. The rerun identifies a cheater, a pair of parties one of whom cheated, or a silent party.<sup>[Lean, for majority Moulin](../../proofs/moulin-majority.md#7-identification)</sup>

[The key enters last](../test-hidden/moulin-tracked.md) for this reason. Every party confirms that the run continues or discloses its seeds, but not both, and no key share goes in until all parties have confirmed.

A variant of tracked Moulin with confirmations signed under long-term keys nevertheless leaks at this step. A key stolen at a later time lets an attacker [forge the confirmation](key-leaks.md#a-leak-through-later-compromise-of-identity-keys) of a party that had disclosed its seeds, and this exposes the entire signing key.<sup>[proof](../../proofs/key-leaks.md#3-the-split-run), [computed](../../code/calc/obstacles/key-leak.py)</sup>

Past the commit point, every additional opening is an equation in the key unless its mask is fresh. Three dispute protocols for majority Moulin, each opening masked values after that point, demonstrate it. In all three, a corrupt coordinator sends different honest parties different messages, so that a mask is reused or an honest party appears to be a cheater. In both cases the coordinator obtains key coefficients, or an unmasked difference of test values. The coordinator succeeded in 20 runs of 20 at $`f = 1`$ and at $`f = 2`$ and in 5 of 5 at $`f = 8`$, but never in the controls.<sup>[measured](../../code/calc/moulin/majority-leaks.py)</sup>

The response determines what can be opened once the commit point has passed.

- Responses in the clear, as in [Nilas](../test-skipped/nilas.md) and [Rime without masks](../test-split/rime-cheaters.md), are checkable individually.
- Once its check fails, a MAC key is dead, and its holder is free to [open it to a judge](certificates.md).
- Remaining masked responses require error correction or [zero-knowledge proofs](cheaters.md), which is how [Graupel's disputes](../test-hidden/graupel-cheaters.md) operate.
- In Rime with [forced draws](../test-split/rime-forced.md) (only an idea), a signer commits to secret values, seeds sent afterwards toss them into its nonce and accept bit, and the signer proves these, together with its response, only once a session has failed.

Here robust designs diverge depending on the source of their masks.

- When masks come from seeds, each seed is held by several parties, so among $`3f + 1`$ parties the other parties hold the source of any one party's shares, and in [robust Yedoma](../test-hidden/exact-robust.md) a party accordingly proves its messages to them.
- When masks come from pair keys, every pair of parties shares a key, and the remaining parties do not hold a party's masks. For that reason, in a dispute after the message, [robust Frazil for large groups](large-robust.md#disputes) opens an attempt only once a quorum has marked it dead, never to be listed again.

### 9. Supplies and lasting secrets

Nonces, seeds and timelock keys are single-use. Naor, Pinkas and Reingold noted for distributed PRFs that such values can come from two sources [[1999](https://doi.org/10.1007/3-540-48910-X_23), §1].

One source is a *supply*, prepared ahead of time. Each use of it spends bytes, and it eventually runs dry. Examples are Moulin's batches, the seeds of Varve and Varve keys. Three lower bounds limit how cheap each use of a supply can be.<sup>Lean, each for its model</sup>

- One for nonces from [opened squares](../walls/opened-squares.md).
- One for seeds from [hashes alone](../seeds/seeds.md), unless the number of keys grows exponentially with the group.
- One for timelocks from [a KEM that wraps each message's key](../seeds/timelocks.md).

The other source is a *lasting secret* with algebraic structure, which falls outside all three bounds. Such a secret either feeds a function that outputs fresh values, or is a shared trapdoor from which a key for any view can be derived.

A lasting secret brings three burdens (set-up, work at each use, and assumptions), and Graupel illustrates all three.

- Graupel expands one encrypted seed, spending seconds of work on each signature.<sup>[measured](../../benchmarks/designs/graupel.md)</sup>
- Key generation moves [hundreds of megabytes](../test-hidden/graupel-keys.md) to and from each party. A party receives 0.3 GB or so (309 MB at 17 of 25), $`T`$ of the parties send a comparable amount (314 MB), and the rest send 43 MB.<sup>[measured](../../benchmarks/designs/graupel.md); 43 MB [computed](../../code/calc/graupel/keygen.out)</sup>
- Graupel and the split seed are on rung 4 of the ladder of assumptions in the [map](../../map.md). That ladder goes from the standards themselves (rung 1) through ML-DSA-65's lattice problems (rung 2) and MLWE at other distributions or sizes (rung 3) to other problems (rung 4).

A key from a trapdoor is also bulkier than a Varve key, since its ciphertexts come to 16.6 kB, compared with 1.6 kB.<sup>[computed](../../code/calc/seeds/numbers.out)</sup>

A lasting secret is also a lasting target. An attacker holding enough stolen shares gets all the outputs of the secret, since it can compute each later step itself.<sup>[proof, for timelocks](../seeds/timelocks.md)</sup> Pingo expands its masks and shares from lasting seeds independently of any message. If $`f`$ denotes the number of corrupt parties, the seeds stolen from $`f + 1`$ signers of one set [open that set's recorded sessions](../test-hidden/pingo.md#limits). At 5 of 7, three stores are enough to open all coins, scores and proofs of a recorded pool, whereas two stores open none.<sup>[measured](../../code/experiments/attacks-pingo/tests/regress_stores.rs)</sup> The same weakness holds for a lasting signing key, and [resharing alone ends nothing](keys.md). A predetermined end contains such a breach, which is what [the dates on a short-lived key](../test-skipped/nilas-root.md) do.

Lasting seeds also cap how large a group can be.

- Pingo's seeds grow in number as a binomial, which ends the design's reach at about 17 signers. Two sketches go beyond that, built respectively on [a list of holder sets](../test-hidden/glaze-small-keys.md) and on [small groups](../test-hidden/glaze-ramp-groups.md).
- In Serac, Frazil and Yedoma, the parties that hold seeds and prepare are the *holders*. In these designs the seeds cap the group near 25 holders. Using [fewer seeds for larger sets](large-groups.md#pseudorandom-secret-sharing-on-coverings), Serac and Frazil are estimated to reach about 34.

Larger groups go back to a supply, which [the parties deal on pair keys](large-groups.md).

## Participation

### 10. Listing, summing or computing a group key

A dealerless group that wants to act as one key has three main options. They are the same three for signatures and for timelocks.

- It can *list* each party's key, so that the list scales with the group. Instances are [lists of votes](../chain/vote-lists.md) and [one ML-KEM ciphertext for each party](../seeds/timelocks.md).
- It can *sum* locally drawn keys into one. The sum is wider than keys from the standard, and the ML-DSA verifier accepts it regardless. In Rime, Glaze and Pingo the extra width shows up as more attempts. Nilas's key is deliberately wide, because its leaks draw on that width as their budget. ML-KEM leaves less room, and a [summed timelock key](../seeds/timelocks.md) needs a larger prime.<sup>[computed](../../code/calc/seeds/numbers.py)</sup>
- It can *compute*, in MPC, a key with the distribution that the standard prescribes. [Moulin](../test-hidden/nonce-from-signs.md) and Varve keys are generated this way. The drawback is joint preprocessing.

### 11. Redundancy

On a line, three points check one another, whereas any two points have some line through them. For shares of degree $`f`$ and at most $`f`$ cheaters, every $`2f+1`$ points contain $`f+1`$ honest ones, which are enough to fix the value. This has two consequences.

- [An opening is self-checking](../test-hidden/moulin-majority.md).
- When $`N \ge 3f+1`$, Gyre's decoding removes false shares.

Against this, any $`f+1`$ stored shares determine the key. In the crates for majority Moulin and for Frazil, a forgery succeeds with $`f+1`$ shares and fails with $`f`$.<sup>measured: [Moulin](../../code/experiments/attacks-moulin-majority/tests/repeats/main.rs), [Frazil](../../code/experiments/attacks-frazil/tests/stores.rs)</sup>

An honest majority also allows Pingo to check a score on shares, in [3 kB](../../proofs/pingo.md#7-rows-and-costs), while Glaze's proof of the same score is [56 kB](../test-hidden/glaze.md#cost). Pingo's check stops working once $`f+1`$ signers cheat. At 5 of 7, 6 of 6 attempts under the window sign when three signers cheat, and none of 6 sign when two do.<sup>[measured](../../code/experiments/attacks-pingo/tests/regress_stores.rs)</sup>

When only $`f+1`$ sign, some polynomial passes through any set of shares, so redundancy detects nothing. The values must then be bound some other way, by [MACs](../test-hidden/moulin-helped.md#loss-of-the-consistency-check), locks or commitments.

Redundancy also explains the importance of the group size $`N = 2T-1`$. Under that size, two sets of $`T-1`$ parties cover the whole group, and either set may be corrupt. Merge each set into one player, and a protocol for products becomes two-party computation, which hashes alone do not provide. Fresh products then need public-key machinery or pre-stored triples.<sup>[sketch](../test-hidden/moulin-helped.md#limitations)</sup>

Small groups matter for Rime as well. Each piece of a [Rime key](../test-split/rime-keys.md) is held by several parties, and in groups under that size every holder of some piece may be a cheater. Those holders can then sabotage the key without being detected, although they cannot forge. At 2 of 2 and 3 of 4, the sabotaged key either never signs, signs rarely or signs only when a cheater helps. No test blames any party. In the controls, where the piece has an honest holder, that holder refuses the key.<sup>[measured](../../code/calc/security/attacks-rime-spoilers.py)</sup>

Under $`T - 1`$ corruptions, a set of $`T + j`$ signers contains at least $`j + 1`$ honest ones. Most families put this to use, since the more honest nonces there are, the better the key is hidden.

- At 17 of 25, a Flurry key lasts far more sessions with all 25 live than with 17.
- At 7 of 10, for Rime with the share estimates of pattern 4, one extra signer reduces the attempts from 484 to about 257 in a first-order model.<sup>[computed](../test-split/rime-shorter.md)</sup> None of Rime's parameter sets exploits this, but [earned responses](../test-split/rime-earned-nearer.md#one-more-signer) do.
- [Glaze on a menu](../test-hidden/glaze-menu.md) holds several parameter sets under one key, and which one the signers use depends on the number present.

Adding parties can also lower the byte count. In majority Moulin the extra parties let several values be packed into one sharing, so [packed Moulin](../test-hidden/moulin-packed.md) sends fewer bytes. The seed-based signers gain by the same means.

For 17 signers with eight cheaters, having 25 holders prepare instead of 17 reduces the bytes per signature.<sup>estimated</sup>

- [Serac](../../proofs/serac.md#6-rows-and-costs): from 134 kB to 38;
- [Frazil](../../proofs/frazil.md#6-rows-and-costs): from 111 to 22;
- [Yedoma](../../proofs/exact-on-slots.md#5-what-it-costs): from 285 to 55 with any 17 online, or to 46 with all 25 online.

The work goes up thirty to fifty times over, and absent parties undo each gain.

### 12. Late parties under asynchrony

When delays are unbounded, a protocol cannot distinguish a slow honest party from a silent cheater. A protocol required to finish with $`f`$ silent cheaters will, by the same token, finish with $`f`$ slow honest parties.

Think of a key handed over to 25 newcomers with a signing threshold of 17.

1. Hold back 8 of the newcomers until the old holders have stopped.
2. Have 8 others stay silent.
3. The 9 left over must sign jointly with the 8 late ones.

Suppose the late ones hold nothing private and need nothing private from the old holders or from the 8 silenced ones. Suppose also that their signatures can be simulated in a way the verifier cannot detect. The 9 can then impersonate the late ones and sign in their absence: $`N - 2f`$ newcomers forge under a handed-over key.<sup>[Lean](../../lean/LowerBounds/Resharing/Statement.lean#L328 "LowerBounds.Resharing.ClaimClass")</sup>

In a model with 25 parties and an ideal joint signer, nine newcomers succeed in forging and eight fail.<sup>[measured](../../code/calc/security/attacks-bounds-copies.py)</sup> Of these nine, eight may be corrupt. If $`N = 3f+1`$ and the late parties bring nothing secret, the same schedule [opens a seed](../seeds/seeds.md) at one honest vote.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/LeftOut.lean#L106 "LowerBounds.Seeds.LeftOut.ClaimLeftOut, LowerBounds.Seeds.left_out")</sup> When $`N = 25`$ and 1 to 8 honest parties are late, the seed becomes visible after 8 down to 1 honest votes. With no honest party late, the count is 9.<sup>[measured](../../code/calc/security/attacks-seed-release-point.py)</sup>

Each [workaround](../walls/handover.md) violates one of the premises.

- Late parties receive material encrypted to keys that they had listed earlier, as with [Varve](../seeds/varve.md), or they [enrol pads](../chain/enrolled-pads.md) with the old holders in advance.
- Delays are bounded, or the old holders wait.
- The group switches to a fresh key made by its new signers, as Nilas does, or to a key that lists their keys.
- [Gyre on a log](../test-opened/gyre-async.md), the idea of having Gyre's parties work from a shared log, accepts the bound. It releases the shares of late parties, and it deals the new sharing at a degree high enough that those shares, together with the corrupt parties' own, are too few to help.

### 13. Derived and forgotten state

After a restore from disk, a party may answer again using old material. This is the leak of pattern 5, in which one nonce is used with two challenges. Two defences are available.

In the first, everything a party sends is *derived* from its stored secret and the request, so an answer given twice is identical both times. Deterministic votes, for example in [lists of votes](../chain/vote-lists.md), follow this approach. Derivation has two residual risks. A fault during one of two runs can let an attacker recover the key ([Groot Bruinderink and Pessl, 2018](https://eprint.iacr.org/2018/355)). For lists of votes, 34 of 200 persistent faults on one bit of the nonce allow the key to be recovered.<sup>[measured](../../commonware/attacks/tests/votes_faults.rs)</sup> Determinism does not stop a restored voter from [voting twice](../chain/committees-and-clients.md#limits) either.<sup>measured, on the adapter and on the model of terms: [adapter](../../commonware/attacks/tests/votes_restores.rs), [terms](../../code/calc/security/attacks-lists-terms-limits.py)</sup>

For a multi-signer scheme, forcing a signer's own nonce is not enough. The other signers' nonces must be forced as well, or a cheater can change the challenge through its nonce.<sup>[measured](../../code/calc/security/randomness-rime-derived-nonces.py)</sup> Among published schemes, three do this well.

- MuSig-DN ([Nick et al., 2020](https://eprint.iacr.org/2020/1057)) proves the correctness of each nonce.
- Arctic ([Komlo and Goldberg, 2024](https://eprint.iacr.org/2024/466)) uses $`2T-1`$ parties whose nonce shares cross-check one another.
- THED ([Park, Passelègue and Stehlé, 2026](https://eprint.iacr.org/2026/638)) derives the nonce under encryption, with security against passive parties. Graupel's encrypted seed is based on that idea.

Some of our designs derive all of their values from keys held by subsets of parties.

- [Committees that sign as one party](../test-split/committee-signers.md), an idea in which each committee behaves as one signer, tolerate a few cheaters.
- A [stateless signer](../test-opened/stateless.md) works for small groups in which under a third are corrupt.<sup>[proof](../../proofs/stateless-engine.md#the-signer-on-gyres-circuit)</sup>
- The forms of [Yedoma](../test-hidden/exact-stateless.md) and [Frazil](../test-hidden/frazil-stateless.md) that keep no state scale to 25 parties with a corrupt fraction below one third, assuming keys from a dealer.<sup>[proof](../../proofs/exact-stateless.md#4-the-theorems) for Yedoma, if no version of its profile admits slots or votes; a sketch for Frazil</sup>

Whether a threshold ML-DSA signer can derive all that it sends in FROST's corner, with kilobytes and milliseconds among $`T`$ signers of whom $`T-1`$ are actively corrupt, is open.

The other defence holds one-time material in memory only, where it is *forgotten* when the process ends. [Nilas](../test-skipped/short-lived-keys.md) and [Gyre](../test-opened/gyre-async.md) work like this, and whatever was prepared is lost at each restart. In Nilas, a copied memory image that is run again still reveals the share, which only the coordinator reads. For Gyre on a false log, such a copy makes the key recoverable once $`f + e \ge 2h - m`$, for $`m`$ listed parties, $`h`$ echoes before a value is held and $`e`$ copied honest parties. On a toy base with 25 listed and $`h = 17`$, eight corrupt parties and one copy forged, and without the copy they did not.<sup>measured: [Nilas](../../code/experiments/resets), [toy base](../../code/calc/security/randomness-compiler-limits.py)</sup>

Forgetting is not enough for a key with a leakage budget (a key whose leaks a proof covers up to a count, as in pattern 4). Any copy of such a key would spend the budget in full. Eighty-one copies from one backup pool their budgets and forge, and a count that no restore can roll back prevents this.<sup>[measured](../../code/calc/security/attacks-bounds-copies.py)</sup> The designs counter this in three ways.

- The share is destroyed together with its count (Nilas).
- After a restart, the party has no budget; [Flurry](../test-skipped/flurry.md) does this.
- The parties share state, for example through a log. Processes that share none spend one budget among them.<sup>[Lean, for a short hidden nonce](../../lean/LowerBounds/Copies/Statement/Budget.lean)</sup>

## Planting in reductions

### 14. A stock secret inside a wider secret

A *stock* secret is drawn the way unmodified FIPS 204 draws one, with coefficients uniform on $`[-4, 4]`$.

Consider a design whose secret is a stock secret plus an independent term $`\mathbf{s}' = (\mathbf{s}'_1, \mathbf{s}'_2)`$. On an ML-DSA-65 sample $`(\mathbf{A}, \mathbf{b})`$, the reduction draws $`\mathbf{s}'`$ itself and outputs $`\mathbf{b} + \mathbf{A}\mathbf{s}'_1 + \mathbf{s}'_2`$. Hence the design's MLWE instance is no easier than the standard's.<sup>[Lean](../../lean/Common/Ladder/Statement/Convolve.lean#L21 "Common.Ladder.Convolution")</sup>

Several distributions admit this kind of split into a stock part and an independent part.

- A value uniform on 18, 27, or any multiple of nine consecutive integers. It equals a stock coefficient plus nine times another value plus a constant. Gyre's masks are sized like this, which costs 2% more products.<sup>[computed](../test-opened/gyre-reduction.md)</sup>
- A sufficiently wide Gaussian, Nilas's shares for instance, splits approximately in this manner.<sup>[Lean](../../lean/Common/Ladder/Statement/Convolve.lean#L113 "Common.Ladder.WideGaussian")</sup>
- A secret widened far enough to contain a stock ML-DSA-87 secret.

For this last case, define the *core* of a design as the distribution of its signatures. [Lifting the secret in this way](../test-hidden/glaze-lasting-ladder.md) could base the core of Glaze, or of earned responses, on the problems of ML-DSA-87 itself, on rung 2*. These are instances of ML-DSA-87 and ML-KEM-1024, with no known reduction from those of ML-DSA-65. The result covers $`2^{44}`$ attempts per party, a short-life form, with a wider key and hence considerably more bytes, and by estimate the key ends near ML-DSA-65's level, not ML-DSA-87's.<sup>sketch, on [the lift of a Gaussian piece](../../proofs/sums.md#3-from-a-gaussian-piece-to-ml-dsa-65s-own-instance)</sup>

Planting can only make a secret wider, whereas $`\mathbf{s}_2`$ has scant room. The noise hiding $`c\mathbf{s}_2`$ has to stay within the 55 hints an ML-DSA-65 signature may carry, much less room than $`\mathbf{z}`$ has.

For this reason a key with a narrower $`\mathbf{s}_2`$ and a wider $`\mathbf{s}_1`$ passes more attempts. Its $`\mathbf{s}_2`$, however, is then too narrow to contain a stock secret, and its proof relies on rung 3, MLWE at other distributions.

A design that wants its proof on rung 2, the lattice problems of ML-DSA-65 itself, must forgo that narrower key. The consequences are these.<sup>computed: [Moulin](../../code/calc/moulin/costs.out), [Graupel](../../code/calc/graupel/costs.out), [Pingo](../../code/calc/variants/pingo_costs.out)</sup>

- [Moulin](../test-hidden/moulin-unaided.md) and [Graupel](../test-hidden/graupel-seed.md) need roughly a tenth more bytes or attempts at 17 of 25;
- the overhead of [Rime](../test-split/rime-shorter.md) increases with $`T`$;
- [Pingo](../test-hidden/pingo.md#costs) needs a third to three quarters more bytes at five signers, three times the bytes at 7 of 10, and 4.6 times at 9 of 13 (82 kB versus 18). For a key usable by any $`T`$ on ML-DSA-65, Pingo's table goes no further than that; [Pingo on cores](../test-hidden/pingo-on-cores.md), a sketch, gets to 13 on some signer sets.

Where the entire key follows the stock distribution, as it can in Moulin, Serac, Frazil and Graupel, the reduction never has to replace the key at all. It concludes with [a forgery against ML-DSA itself](../../proofs/key-only.md), the hash being programmed as a random oracle.<sup>proof</sup>

### 15. Guess the spot, or spread the instance

A reduction is given one hard instance and must place it where the adversary will strike, without yet knowing where that will be. Either it guesses the position or it embeds the instance in all of them.

If the reduction guesses, the number of positions it could have chosen multiplies the bound.

- Rime's proof guesses the corrupt set when corruptions are chosen during the run. The loss at 3 of 5 is 3.3 bits or a little more.<sup>[proof](adaptive.md)</sup>
- An aggregate that accepts [keys that were never registered](../aggregate/unregistered-keys.md#planting-by-position) guesses the forger's slot among its 1,008.
- In pattern 7 a cheater may abandon a key generation after seeing the key, and so many runs are possible. The reduction guesses the run that counts.

Alternatively, one instance is spread over all positions. All our short-lived keys use the same matrix. A proof for them plants one SelfTargetMSIS target in every key and masks each copy by adding a *shift*, a wide vector freshly sampled for that key. The Nilas proof guesses a party before planting the target in all of that party's keys. Real keys are uniform under MLWE, and planted keys are almost uniform.<sup>[Lean, for key-only forgery](../../lean/Common/Ladder/Statement/Plant.lean#L37 "Common.Ladder.Planted, PlantedSize")</sup> In this way the number of keys becomes a factor on the MLWE term, here at wider secrets (rung 3), and does not multiply the forgery term.<sup>Lean: [Nilas](../../lean/Nilas/Statement/BoundU.lean#L245 "Nilas.U.bound"), [Flurry](../../lean/Flurry/Statement/OneTarget.lean#L164 "Flurry.OneTarget.Figures, Flurry.Main.oneTargetFigures")</sup> Both these games and the SelfTargetMSIS problem that concludes them sample the challenge from 256 bytes of hash output, keeping a lighter challenge if the bytes run out ([bounds in Lean](../../lean/BOUNDS.md#s3)). Rung 2 is handled differently: the proof for these keys [guesses the key](../test-skipped/nilas.md).

If public data binds each share, adaptive corruption makes spreading impossible. A corrupted party must show a share that agrees with that data, so the reduction must know the share from the beginning. For Rime, the guess is then forced on every classical reduction from MLWE or SIS that runs the adversary once, as a black box, and keeps the matrix uniform. The statement limits proofs; it is not an attack.<sup>[proof](../../proofs/adaptive-rime.md#4-the-guess-is-forced-for-a-uniform-matrix)</sup>

FROST has a related difficulty, caused by its public verification shares. Above half the threshold, its adaptive proof needs a new problem [[Crites et al., 2025](https://eprint.iacr.org/2025/1061)]. At the 128-bit level, that problem is [known to be hard](../ground/yardsticks.md) for up to 131 parties. One-more assumptions in the algebraic group model reach further. Under them, threshold BLS has a tight adaptive proof [[Bacho and Loss, 2022](https://eprint.iacr.org/2022/534)], and a two-round variant of FROST is fully adaptive [[Baecker et al., 2026](https://eprint.iacr.org/2025/1950)].

If no public value binds a share, the obstacle vanishes. Each pair of parties shares a pad, and the pads cancel in the sum. An honest party's message is uniform to anyone who lacks one of its pads, so nothing points to the honest party that has the instance, and the proof can put off that choice until a corruption forces it. When the pads come from a random oracle, unaided, majority, packed and helped Moulin, Gyre with a coordinator, helped Gyre, Frazil, Serac, Yedoma, Nunatak on cores and Graupel all [lose nothing, or under half a bit,](adaptive.md) in this respect, even though terms of their machinery grow by some bits.<sup>proof</sup> For Nunatak, a guess of the corrupt party costs 2 bits.<sup>[proof](../../proofs/nunatak.md#27-the-adder-and-its-check-realize-the-functionality)</sup> The stateless signer for four parties loses nothing on dealt keys,<sup>[proof](../../proofs/stateless-four-adaptive-quantum.md#adaptive-corruption)</sup> and on keys that it generates a guess costs it the same 2 bits.<sup>[proof](../../proofs/stateless-four.md#5-theorems)</sup>

Pingo works by summing short pieces, and its default form [binds late](../test-hidden/pingo.md#limits). It avoids the guess and loses at most a third of a bit, on top of a factor for failed key checks.<sup>[proof](../../proofs/glaze-bound-late.md#3-the-full-form-under-falls)</sup> That proof covers classical queries, on condition that no process is cloned or reset, that fresh bytes are uniform and unseen, and that at most $`2^{60}`$ attempts are prepared and not yet used at any one time.

[Tracked Moulin](../test-hidden/moulin-tracked.md), the MPC signer with $`T-1`$ corrupt parties from which unaided Moulin takes its nonce and test, has no security proof; whether it is secure is an open problem. Its commitments to shares [bind under MSIS](../../proofs/moulin-tracked.md). In a [sketch](../test-hidden/late-leaks.md), the proof plants a trapdoor that opens those commitments to any share, at the price of one more MLWE term. This would remove the guess when stored shares leak.

### 16. Counting a message as signed at release

Rejection is behind much of the difficulty above, but it has an upside: it leaves an accept bit that has never been seen.

Most simulators program the hash when $`\mathbf{w}`$ is opened, and have no use for a forgery at a programmed point. The usual convention follows from this: a message counts as signed from that moment, so that a forgery on it no longer wins.

A programmed point is needed, though, for passing attempts and for no others. If the accept bit is revealed only alongside $`\mathbf{z}`$, an attempt that was never released holds a bit that nobody saw. Whenever that bit is 0, a forger who uses the attempt's hash point finds the point unprogrammed, and the forgery becomes usable by the reduction.

That allows a theorem to [count a message as signed](../ground/definitions.md) only at the release of $`\mathbf{z}`$. Such a theorem claims more: a forgery on a message whose attempts were opened but never released still counts as a win. In the reduction the loss is a factor equal to the reciprocal of the rejection probability:<sup>[proof](conditional-release.md)</sup>

- under two bits for [Rime](../test-split/rime.md);
- 1.2 bits for [Graupel](../test-hidden/graupel.md);
- about 1.4 bits for [unaided Moulin](../test-hidden/moulin-unaided.md).

The factors hold [against quantum queries](../../proofs/quantum-lift.md#8-the-designs). For Rime the factor is stated in closed form [on paper](../../proofs/rime-quantum.md), and Lean bounds it without a closed form.

A chain can take advantage of this. While consensus runs, a signer can open $`\mathbf{w}`$ on a proposed block and hold back only its last round, the release of $`\mathbf{z}`$, [until the block is final](../chain/every-block-keys.md#latency-after-finality). That way, most of its rounds overlap with consensus.

Other designs do other things with the unseen accept bit. Frazil can open it [on a message announced ahead](../test-hidden/one-round-on-seeds.md#late-approval-of-an-announced-message), which loses 1.28 more bits, or [on the votes of a view](../chain/frazil-votes.md). There is nothing to gain for majority Moulin in six rounds, which reveals its accept bit before $`\mathbf{z}`$, or for Nilas, which has no rejection. The published signer [Quorus](https://eprint.iacr.org/2025/1163) (sections 3.1 and 3.2) makes the same choice, counting a message only on release and programming nothing on a rejection. A signer that never rejects can get such a bit by inserting a rare deliberate abort.<sup>[proof](../../proofs/gadget-tokens.md#2-model-and-theorems)</sup>

## Using the patterns

For a review of a new design, the sixteen patterns become questions, to be asked in this order:

- For each opened value, which mask hides it, and under which modulus (patterns 1 to 5)?
- Before each coin, what has been fixed, and after a failure, what is opened (patterns 6 to 9)?
- At $`N = 2T-2`$ the group is the union of two sets of $`T-1`$ parties, either of which may be corrupt: what happens there (pattern 11)? And what becomes of a party that is late, cloned or reset (patterns 10 to 13)?
- In the proof, where is the hard instance placed (patterns 14 to 16)?

The specification of the design can then be put to the test: take out one rule, see what breaks, and repeat for each rule. The attacks found like this are sorted in [What one missing line costs](../../security/attacks.md).

Other recurring techniques are written up on pages elsewhere: [release only on a true pass](conditional-release.md), [one online phase on many engines](../test-hidden/preprocessing-ladder.md), and [honest work that a reduction pays again](margins.md). The [open cells](open.md) mark where no combination of these has yet worked. [Note 000010](../../../000010-single-framework/README.md) gives one statement, valid for any scheme with linear openings, of several of the online steps (the echo, sums in its place, conditional release, late signer sets), and proves them in Lean.
