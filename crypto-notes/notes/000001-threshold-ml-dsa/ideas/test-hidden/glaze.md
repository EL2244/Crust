# Glaze

Glaze is a threshold signer for ML-DSA-65 under one long-term key. It is for 5 to 14 signers, and all of them but one may be corrupt. The design extends [Rime](../test-split/rime.md) and uses [the effect of one joint coin on the exponent](../test-split/stretching-local-rejection.md#a-joint-rejection-test). Both are taken as known here.

Each attempt pairs one nonce with one challenge, after which it falls to the group to decide whether the response may be released. Both existing approaches spend heavily on that decision. In [Rime](../test-split/rime.md), each signer tests its response separately and a release needs every one of these tests to pass, which makes the number of attempts exponential in $`T^{3/2}`$. [Unaided Moulin](moulin-unaided.md) computes the complete nonce in an MPC in which no one but the signers takes part. For up to 67 signers it needs fewer than two attempts, but each coordinate of the nonce adds to the bytes sent.

Glaze reuses Rime's key and local nonces and moves just the accept decision into a joint computation. The decision uses a secret random number that the MPC prepares for each attempt and that involves none of the key, the nonce or the message. For its part, each signer must prove that the input it gave to the decision was honest. Most of the design goes into keeping this proof small. Each Glaze party sends 165 kB at 7 of 10 with six corrupt, by count (166 kB measured). In the same setting, unaided Moulin sends 3.35 MB.

| | Glaze |
|-|-|
| Setting | any $`T`$ of $`N`$, on parameter sets from 5 of 7 to about 14 of 20; $`f = T - 1`$ corrupt, static; untrusted coordinator |
| Verifier and key | unmodified FIPS 204 ML-DSA-65, one key |
| Assumptions | signature distribution: MLWE on a grid with a Gaussian secret (MLWE at another distribution), and SelfTargetMSIS; preprocessing: ring-LWE and module-LWE at the preprocessing's own sizes; KMAC, ML-KEM for seeds and ML-DSA-87 for identities in key generation; the random oracle model |
| Rounds after the message | on average 5.5 at 7 of 10 and 6.4 at 11 of 15, with commitments for spare attempts sent in advance |
| Bytes per party, sent; received | 165; 450 kB at 7 of 10 and 624; 1,216 kB at 11 of 15; [measured](../../benchmarks/designs/glaze.md) with the [pool](#signing) of blocks prepared for one signer set, run on a dealt key: 166; 465 kB and 670; 1,288 kB |
| Misbehaviour | abort: a false score fails its proof when its attempt is selected, and nobody is identified |
| State | seeds on disk, with 256 secret bytes from the [key check](#the-latent-vector), a check that the score's public length is large enough, run at key generation for each signer set, or from the specified dealer a share, a residual and these bytes for each listed set (50 kB for one set at 7 of 10, with the public part, [measured](../../benchmarks/designs/glaze.md)); a pool of prepared random values in memory for one signer set |

[The paper proof](../../proofs/glaze.md) handles a dealt key. Key generation has separate proofs, [one](../../proofs/glaze-keygen.md) for the five-round form for $`N \gt T`$ and [one](../../proofs/glaze-keygen-all.md) for $`N = T`$ on all [rows](../../terms.md#row), a form that no crate runs.

[Lean](../../lean/Glaze/Game) checks a version of the theorem for ML-DSA-65 and ML-DSA-87. It is phrased as a game among parties, in terms coarser than the paper proof's, and has [limits particular to it](../../proofs/glaze.md#what-lean-covers-and-open-steps). It covers a dealt key, key generation in eight steps for $`N \gt T`$, Rime's rounds for $`N = T`$ (for ML-DSA-65 only, with signatures, pair keys and coins modelled as ideal), and a variant of the five-round key generation for keys naming a [centred row](../../terms.md#centred-row) ([on 65](../../lean/Glaze/Centred/Main.lean), [on 87](../../lean/Ml87/Glaze/Centred/Main.lean)), an option that moves a row of the commitment to the centre of its rounding cells. With a dealt key, the bounds that assume nothing about the dealer concern a dealer internal to the model, which computes over the reals and is not the dealer of the specification. For a key dealt with a list of rows, the bound in numbers on the specified key check is conditional on at least half of the deals passing ([`Centred.Dealt.inNumbers`](../../lean/Glaze/Centred/Main.lean)). In each of these theorems a proving step of the model has at most $`2^{20}`$ tries; once they run out, it returns a proof that opens no position ([Lean's bounds](../../lean/BOUNDS.md#s5)).

[The code](../../code/glaze) implements [the specification](../../specs/glaze.md), including the five-round key generation. A refinement proof in Lean links each call within a session, except the prover, to a reading of the specification. The figures for the pool, the proof and the sessions are measured, while the remaining costs are computed.

## The joint rejection test

A signer's *score* is the log-ratio of Gaussian rejection for that signer's response. In Rime, a signer accepts its response with a probability proportional to $`e^{\text{score}}`$ and capped at 1.

Glaze swaps the $`T`$ separate tests for one joint test. The group opens one number, $`v = \theta + E`$. Here $`\theta`$ is the sum of the scores, and $`E`$ is a secret, exponentially distributed random variable that the MPC generates. The attempt passes if $`v`$ is at least a public threshold $`\Lambda`$.

As $`E`$ exceeds a gap $`d \ge 0`$ with probability $`e^{-d}`$, a sum $`\theta \le \Lambda`$ passes with probability $`e^{\theta - \Lambda}`$, and this is the acceptance weight that rejection sampling prescribes. For this to hold, the threshold must be deep in the tail of the sum. With the threshold that far out, a pass comes after about $`e^\Lambda`$ attempts, and $`\Lambda`$ approximates the natural logarithm of the attempt count for one signature. The protocol handles $`v`$ modulo a prime, and there the pass condition is that $`v`$ lies in a *window* that begins at $`\Lambda`$.

The improvement is due to how the scores spread. With the summed nonce bounded by the verifier, each of the $`T`$ nonces gets $`1/\sqrt{T}`$ of the sum's width, and the standard deviation of each score grows as $`\sqrt{T}`$. Testing locally means covering that spread $`T`$ times over, and this leads to the exponent $`T^{3/2}`$. The spread of a sum of $`T`$ scores is only $`\sqrt{T}`$ times that of one score, and the exponent shrinks to $`T`$.

The joint test presupposes honest scores: a cheater who claims a very large score disables it for the honest signer. If the proofs are not checked, a claimed score of 4.21 nat leads to a release even in cases where the honest signer's contribution to $`v`$ is negative, and at 8 of 8 the key is learned from about 100,000 such releases.<sup>[measured](../../code/experiments/attacks-glaze/variants/test-off-no-proof.toml), [computed](../../code/calc/security/attacks-glaze-test-off.py); a forgery in [Lean](../../lean/Glaze/Game/Statement/Lifted.lean)</sup> In a Gaussian model, the [lower bound for local nonces](../walls/local-nonces.md) applies to proofs that simulate without the key. The bound implies that on *free scores*, which nothing compels to be honest draws, a joint test shares the exponent $`T^{3/2}`$ of local tests. A response may therefore be released only after each score has been proven to be an honest draw. Glaze achieves this by confining what a score depends on to a small part of the nonce, forcing that part to be honestly distributed, and proving that once with each released attempt.

## The latent vector

A proof that all 2,816 coefficients of a nonce were drawn honestly would be long. A score, by contrast, is a function of far fewer values.

The shift to hide is $`c\mathbf{x}`$, the product of the challenge and the signer's secret $`\mathbf{x}`$, and $`c`$ has 256 coefficients. This confines all possible shifts to a space of dimension 256, and the only part of the nonce that the score depends on is its component in that space. Glaze starts by drawing this component as a *latent* vector of standard normal values, and fills in the other directions after that.

Start with one coordinate, where the nonce $`y`$ has standard deviation 1 and the secret is a small number $`x`$. A bound $`\kappa`$ on the size of the secret is set slightly above $`\lvert x\rvert`$.

1. Draw a latent $`g`$ and a complement $`n`$, both standard normal.
2. Form $`y = (x/\kappa)\,g + \sqrt{1 - x^2/\kappa^2}\,n`$, which is again standard normal.
3. Use $`-\kappa c g - \kappa^2c^2/2`$ as the score.

Accepting with weight $`e^{\text{score}}`$ shifts the mean of $`g`$ to $`-\kappa c`$ without changing its shape, as with any linear tilt of a normal density. The mean of $`y`$ then moves to $`(x/\kappa)(-\kappa c) = -cx`$, leaving the response $`y + cx`$ centred. The test cancels the shift, and the only thing it reads is $`g`$.

Over the ring, evaluation at a complex root of $`X^{256} + 1`$ maps a product of polynomials to a product of numbers, and the argument above goes through at each root. The bound $`\kappa`$ is now a ring element, the *key bound*, which limits the size of the secret root by root, and the score becomes an inner product of the latent with $`\kappa c`$.

The standard deviation of this score is the length of $`\kappa c`$, a quantity that still varies with the key. Adding one more latent coordinate makes the standard deviation the same for all keys. The weight $`\varsigma`$ of that coordinate, the *padding*, is set after the challenge so as to make the total length a public constant $`B`$. At key generation a check guarantees that $`B`$ is large enough for all *admissible* challenges, the one in five that pass a public test on their values at the roots, and no other challenge is used. The score now reads

```math
\hat\theta = -\langle \mathbf{k}, \mathbf{g}\rangle - B^2/2, \qquad \mathbf{k} = (\kappa c, \varsigma), \qquad \lVert\mathbf{k}\rVert = B .
```

The latent $`\mathbf{g}`$ has grown to 257 values, 256 for the ring and one for the padding. For any key, the score is normal with mean $`-B^2/2`$ and standard deviation $`B`$.<sup>[proof](../../proofs/glaze.md#lemmas)</sup>

An attempt whose responses have been sent is *released*. Now that the distribution of the score is independent of the key, the score of an attempt that is never released may be made public, and $`v`$ can be opened in the clear instead of being compared in secret. The score of a released attempt must stay hidden. A party therefore sends its score only with its share of $`E`$ added, and its caller may drop a block only by a choice that reads public values. At 8 of 8, known scores gave a forgery after 266,000 releases, and a caller that drops a block by its own score gave one after 427,000.<sup>[measured](../../code/calc/security/attacks-glaze-scores.py)</sup>

## Forcing the latent with a joint coin

Given the choice, a cheater would make its latent long and align it with $`\mathbf{k}`$. Glaze forecloses both options. If the rotation described below is switched off, a cheater offsets its score by 13 standard deviations, and if the shell is not forced, its false proof is accepted.<sup>[measured](../../code/experiments/attacks-glaze/variants/test-off-no-rotation.toml), [measured](../../code/experiments/attacks-glaze/variants/test-off-free-shell.toml)</sup>

Start with the direction. A standard normal vector is a uniform direction multiplied by an independent length [[Devroye 1986, section V.4.4](../../references.md#devroye86)]. The party commits to a direction $`\mathbf{a}`$ that it picks freely, and the group follows with a public coin toss whose outcome is a uniformly random rotation $`\mathbf{O}`$. Any fixed direction, once rotated, is uniformly distributed (Figure 1).

The range of the length, or radius $`\varrho`$, is divided into 63 intervals of known probability, the *shells*. The party commits to a secret index, which the coin shifts cyclically, and $`\varrho`$ must be inside the shell that the shifted index indicates.

Scaled to unit length, $`\mathbf{a}`$ becomes $`\hat{\mathbf{a}}`$. However the commitment was chosen, $`\mathbf{g} = \varrho\mathbf{O}\hat{\mathbf{a}}`$ is standard normal, save for the choice of $`\varrho`$ inside its shell. The proof of a score puts only an upper limit on the length of $`\mathbf{a}`$. A shorter vector would narrow a cheater's score, and that does the cheater no good.<sup>[proof](../../proofs/glaze.md#lemmas)</sup> At eleven signers the choice of $`\varrho`$ raises the threshold $`\Lambda`$ by 1%, and a second 1% is due to the tolerances in the proof of a score (the sum is 2 to 5% on the parameter sets used by the security proof). Bounding the length but not forcing the shell would raise $`\Lambda`$ by 45% for eleven signers (38 to 49% on those sets).<sup>[computed](../../code/calc/variants/glaze_levels.py)</sup> If the shell were picked after the toss, then at the present threshold and at 8 of 8, the probability that a given attempt ends in a release with the honest part of $`v`$ below zero would go from $`2^{-83}`$ to $`2^{-46}`$.<sup>[computed](../../code/calc/security/attacks-glaze-test-off.py)</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/glaze-latent-dark.svg">
  <img src="../../figures/glaze-latent.svg" width="640" alt="A committed direction is rotated at random by a coin, and its radius is forced into a thin shell, so the latent is standard normal whatever direction was committed.">
</picture>

**Figure 1.** How the latent is forced. Under the coin's random rotation the committed direction becomes uniform, and the radius has to be in the shell that the committed index, shifted by the coin, points to. The rotation is public and the shell is hidden behind the secret index. A cheater can barely raise its score.

## Proving the released attempt

Before the coin is tossed, all attempts must be bound. Just one is released, and a proof is needed for it and for none of the others. Glaze ties many attempts through plain hashes to one commitment made in a hash-based proof system (SmallWood; its costs appear below).

1. The attempts are gathered into *blocks*. Block by block, each party commits in that system to one random mask vector. The commitment also takes in the key bound $`\kappa`$.
2. For every attempt, the party subtracts the mask from its direction, shell index, share of $`E`$ and share of a further mask for this $`E`$, and hashes the difference with a secret salt.
3. One Merkle root over all the hashes is sent by the party.

Binding both the mask and the difference binds the values.

For an attempt that passes, the party opens just that attempt's difference, the *leaf*, which is uniform. It follows the opening with a proof of three statements on the committed mask. Its score equals the inner product above, for $`\mathbf{k}`$ formed from the committed $`\kappa`$ and padded to length $`B`$, a direction of bounded length and a radius in the shell that its shifted index names. The share of $`E`$ it added is the one it committed. Its share of the link, defined [under Signing](#signing), is formed from that committed share and the mask committed for it.

Opening twice would give up a difference of two secrets. In the implementation, all 257 entries of that difference appear in a second proof.<sup>[measured](../../code/experiments/attacks-glaze/tests/copies_proofs.rs)</sup> This limits each block to one proof. The witness comprises about 2,200 field elements. The proof does not tie $`\kappa`$ to the key, or the latent to the nonce, because a false tie there does nothing worse than spoil the signature.

## Sampling the exponential variable

$`E`$, too, is inexpensive for the MPC to produce. The MPC expresses $`E`$ as a multiple of $`\ln 2`$ plus a remainder.

- The multiple is the count of leading ones in a chain of fair secret bits. That count has the right distribution, as an exponential variable exceeds each further $`\ln 2`$ with probability one half.
- The remainder, somewhere in $`[0, \ln 2)`$, is looked up at a secret index in a public table of 128 values.

The table's values form a discrete set, whereas the test needs a smooth density. Some of the honest score is not disclosed by the revealed response: the contributions of the padding coordinate and of the slack between the key bound $`\kappa`$ and the size of the secret. This hidden noise, which the key check bounds from below, smooths the discrete distribution, and the entries of the table are set so that the smoothed distribution is exponential to 40 bits.<sup>[computed](../../code/calc/variants/glaze_ripple.py)</sup>

Preprocessing in the MPC is the same as in unaided Moulin, the lattice protocol for generating shared random values and products. There, one $`E`$ costs 1.4 to 1.9 kB, MACs included.<sup>[measured](../../benchmarks/designs/glaze-engine.md), [with the links](../../code/calc/variants/glaze_costs.py)</sup> Unaided Moulin's hidden test amounts to at least 26 kB. It requires 1,165 products of secret bits, with each product costing 22 B on average (one attempt, at 85,883 products, costs 1.93 MB).<sup>computed: [products](../../code/calc/moulin/counts.py), [bytes](../../code/calc/moulin/costs.py)</sup>

## Signing

A *pool* is a store of many blocks for one key and one signer set, and its values $`E`$ serve no other pool. A party runs each step of a pool, and each step of a block, once and in order. Steps 1 and 2 precede the message.

1. *Pool.* The signer set generates thousands of values $`E`$ with the MPC. After each party commits to its latents (direction and shell index) and to its shares of $`E`$ and of a mask for each, the set tosses, once, the coin that gives each party and attempt its own rotation and shift, and the pool its coefficients $`\lambda'`$. For each $`E`$ the set then opens a masked value, the MPC's mask plus $`\lambda'E`$, called the *link*. A cheater who saw $`\lambda'`$ before it committed could fit its share of the mask to a false share of $`E`$ and switch the test off. Before any block is used, each party checks all links with MACs, and a failed check ends the pool. The link's later job is to tie the committed shares of $`E`$ to those of the MPC.
2. *Commit.* Each party builds the nonces of a block and sends their rounded commitments masked by a one-time pad, with a commitment to that pad. Rime does the same.
3. *Reveal.* On approval of the message, each party tests that its commitment to its pad stands at its own place, binds the block to this message and to the commitments and [padded sums](../test-split/rime.md) it received, and opens the pad. Each party tests that every pad opens its commitment, and derives the challenges by public [steering](../../terms.md#steering), as in Rime but among admissible challenges only. An attempt with no admissible challenge is *void*, and the party sends 0 for it in step 4.
4. *Score.* For each attempt, each party sends its score plus its share of $`E`$. The coordinator sums these into $`v`$ and *selects* an attempt whose $`v`$ falls in the window.
5. *Prove* and *respond.* Each party tests that the attempt is not void, that its own score is listed at its place and that $`v`$ lies in the window, and proves its score. It verifies exactly one proof from each of the $`T - 1`$ others, on its own view, on the listed score and on a leaf that opens at its place to the root sent before the toss, tests that the shares of the link sum to the value opened in step 1, and only then sends its response under pairwise masks.

If no $`v`$ falls in the window, or the result violates the verifier's bounds, the coordinator moves on to the next block, and the summary reports the round counts as averages. Figure 2 depicts a run from start to finish.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/tour-glaze-dark.svg">
  <img src="../../figures/tour-glaze.svg" width="640" alt="Three lanes follow three signers. Ahead, each commits to its draw, key bound and share of a hidden number E, and one joint toss forces each draw. After approval each sends its score plus its share, and the sum v opens. Only an attempt with v in the window gets proofs, checks and masked responses. Three optimisations cut the attempts: one test on proved scores, a narrower key in ML-DSA-87's format and a centred row.">
</picture>

**Figure 2.** Glaze run by three signers, with three optimisations that lower the number of attempts: the joint test on proved scores, a narrower key in ML-DSA-87's format, and a centred row. The signers drawn jagged may cheat. Each *draw* consists of a direction and a shell index. The vector $`\mathbf{w}`$ is the sum of the commitments, and $`\mathbf{z}`$ that of the responses.

Not shown are the padding of the score, the MACs, the committed one-time pads and the checks on the key and the challenges. Masks are keyed on the messages seen. Each block belongs to one message and one proof, and no block is ever cloned. An optional [centred row](glaze-centred.md), whose costs appear below, must fix its basis before the pool's coin is tossed.

## Residual shares

The key here, like Rime's, is a sum of replicated *pieces*, short parts of the key that are each known to several parties. Because a share sums many pieces, it is long. A long secret increases $`B`$, the public length that sets the spread of the score, and thereby increases the threshold $`\Lambda`$ and the number of attempts.

Rime's [group estimates](../test-split/rime-wider.md) reduce the length of what is tested. Every group of parties computes, but never sends, a noisy sum of the pieces its members all hold. A signer responds with its full share, yet applies the test only to its *residual* $`\mathbf{x}`$, which is the part these sums fail to predict.

Since the test does not hide the predicted part, the proof grants the adversary the sums of all groups. The pieces are drawn wider to make up for this. As a result, the single piece the corrupt parties lack retains the width of a Gaussian secret, one whose MLWE instance has an estimated cost close to that of ML-DSA-65's instance.

Conditioning a Gaussian piece on noisy sums leaves it Gaussian; the same holds in Hint-MLWE [[Kim et al. 2023](../../references.md#klss23)]. This motivates the assumption in the summary, *MLWE on a grid*, whose integer secret is Gaussian around known fractional centres.

Up to 14 of 20, the variance of $`\mathbf{x}`$ remains close to twice the variance of such a secret. From 13 of 19 onward, the dealer of a dealt key additionally publishes a noisy sum of all pieces, which recentres the key (never at $`N = T`$). The key is then that noise up to its sign, so the dealer draws it once, publishes one such sum and erases the noise. A known noise gives a forgery at 13 of 19.<sup>[measured](../../code/experiments/attacks-glaze/tests/sources_dealer.rs)</sup>

## Security

Even without the key, a simulator has to produce responses. Imagine an *ideal* test that gives every sum $`\theta`$ of the $`T`$ scores the weight $`e^{\theta - \Lambda}`$, even when that weight is greater than one. The density of $`v`$ and the response under this test is independent of the key.

For a passing attempt, the real density is bounded by this ideal one. The real density falls below it chiefly where the scores sum to so much that the test accepts without reading the honest score. Two much smaller contributions come from truncating the chain of bits and the radius.

The size of the shortfall is governed by the cheaters' total. On average it is tiny, but it is larger after a rare coin outcome favouring the cheaters. For the proof, the real view must lie below a constant multiple of the simulated view at every point. With a fair coin toss, a simulator would need to account for the worst outcome. Ours instead biases the public coin that rotates each latent and shifts its shell, and accounts for nothing beyond the mean. It proceeds in three steps.

1. When the coin is tossed, it recovers the cheaters' committed values from their hash queries, so it can compute their best total for every rotation and challenge.
2. It samples the challenge beforehand, then draws the rotations and $`v`$ jointly. Rare cases with a large total receive slightly more weight, enough to cover the shortfall and no more.
3. Following Rime, it samples the response from the ideal distribution, solves for the honest commitment and programs the hash.

With this, the real view in each attempt lies below a constant multiple of the simulated view at every point, up to one additional factor on a release. This factor arises from the error of the smoothed table distribution and the truncation of the radius, and the proof bounds it as a Rényi divergence across no more than $`2^{64}`$ answered attempts. The threshold $`\Lambda`$ is chosen so the product of these constants remains under $`e^{0.28}`$ across $`2^{72}`$ prepared attempts, which is more than the $`2^{60}`$ demanded of a long-term key. For a dealt key the reduction loses 0.5 bit, plus an estimated 0.03 bit for keys that fail their check.<sup>[proof](../../proofs/glaze.md#theorem)</sup>

Key generation contributes further terms, along with one bit per doubling of its number of runs.<sup>[proof](../../proofs/glaze.md#theorem)</sup> When $`N = T`$, a proof on all rows is given [in a separate file](../../proofs/glaze-keygen-all.md#4-the-theorem). When $`N \gt T`$, [a five-round form](../../proofs/glaze-keygen.md) has a dedicated proof, for a key that names a centred row and assuming a premise about programs. This five-round form is implemented, and in it cheaters are able to retain a veto.

Counting gates, published estimators judge the hidden piece's MLWE instance to be a little more expensive than the standard one. For a dealt key, the paper proof's bound is therefore around 0.2 bit over a standard ML-DSA-65 key in gates, and 0.9 bit under it in the coarsest model.<sup>[estimated](../../security/margins.md)</sup> For the model's own dealer, the bounds proved in Lean lose 1.1 to 1.2 bits rather than 0.5, so in gates they come out about half a bit under the standard key. The estimate hinges on the heuristic that an attacker's advantage grows with its work.

The proof's remaining games come from Rime, except those for the preprocessing and the proofs, which contribute three kinds of term:

- the lattice terms of the preprocessing, incurred in every one of its runs;
- statistical terms of $`2^{-65.7}`$ across $`2^{64}`$ runs;
- $`2^{-191.9}`$ per hash query.<sup>[proof](../../proofs/glaze.md#theorem)</sup>

If $`N = T`$ and the pieces are sampled the way FIPS 204 samples a key, the signature distribution relies on the lattice problems of ML-DSA-65 itself. For this form, Glaze on standard pieces, there is [a sketch](../../proofs/glaze.md#stock-pieces) of a proof, covering a dealt key and with no parameter set; every piece must be fresh and must not be used for any other key or matrix.

## Cost

Each attempt costs a party 1.9 kB for the commitment and between 1.6 and 2.1 kB for the test, the attempt's share of the one-off pool traffic included.<sup>[computed](../../code/calc/variants/glaze_costs.py)</sup> For a release, a party sends one proof and receives $`T - 1`$.

Proofs are made with SmallWood [[Feneuil, Rivain 2025](https://eprint.iacr.org/2025/1085)]. At 192 bits a proof occupies 55.6 kB (55.5 by [the size formula](../../code/calc/variants/glaze_proof_size.py), which the figures below use), counting the leaf it opens, with each element packed into 44 bits.<sup>[measured](../../code/glaze/proof/benches/rows.rs)</sup> The reply in the implementation has looser packing and two added paths of the pool's tree. Together these make it about 2.6 kB larger.<sup>[computed](../../code/calc/variants/glaze_costs.py)</sup> The figures below do not include this overhead.

Figure 3 and Table 1 report the cost of a *later signature*, with a large pool's bytes amortised over its attempts. The *first signature* of a new signer set is costed after them.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/glaze-bytes-dark.svg">
  <img src="../../figures/glaze-bytes.svg" width="640" alt="Bytes per party and later signature against the number of signers. What Glaze sends lies below Rime from five signers on and below unaided Moulin up to fourteen.">
</picture>

**Figure 3.** Per-party bytes for a later signature as a function of the number of signers. Glaze spans five to fourteen signers. The points for Rime with share estimates, at 3 of 5, 4 of 7, 5 of 7, 6 of 9 and 7 of 10, are [computed](../../code/calc/rime/bytes.py). Glaze's values and the line for unaided Moulin are [computed](../../code/calc/variants/glaze_costs.py).

Table 1 sets aside one column for an option, a [centred row](glaze-centred.md). ML-DSA rounds each commitment into cells. With a centred row, a reduced public basis keeps one row of the commitment clear of the edges of its rounding cells. Wider nonces become possible, and fewer attempts fail. For this column we assume a measured pass rate, cells of 11 bits, and widths chosen for these figures. The option has its own theorem, parameter sets and code.

Sizes are in kilobytes per party. Rounds are averaged over attempts.

| $`T`$ of $`N`$ | attempts | kB sent; received | rounds | with a centred row |
|-|-|-|-|-|
| 5 of 7 | 7.7 | 104; 269 | 5.3 | 94; 257 |
| 6 of 9 | 12 | 131; 354 | 5.4 | 109; 332 |
| 7 of 10 | 18 | 165; 450 | 5.5 | 133; 411 |
| 9 of 13 | 41 | 311; 737 | 5.8 | 218; 617 |
| 11 of 15 | 90 | 624; 1,216 | 6.4 | 372; 910 |
| 13 of 19 | 249 | 1,659; 2,451 | 7.2 | 804; 1,511 |
| 14 of 20 | 375 | 2,492; 3,398 | 7.7 | 1,137; 1,903 |
| 8 of 8 | 12 | 128; 464 | 5.3 | 108; 440 |
| 16 of 16 | 100 | 687; 1,612 | 6.2 | 388; 1,215 |

**Table 1.** A later signature, per party, with commitments for spare attempts sent in advance.<sup>[computed](../../code/calc/variants/glaze_costs.py)</sup> The pool and the proof are measured on [the crates](../../code/glaze), and the rows are computed from them by [the cost model](../../code/calc/variants/glaze_costs.py), for pools of about 16,400 attempts; the centred column comes from [a separate script](../../code/calc/variants/glaze_centred_costs.py).

The table departs slightly from the proof and the specification on three points:

- In [the proof's parameter sets](../../proofs/glaze.md#theorem), the thresholds $`\Lambda`$ are 0.01 higher in the rows 5 of 7, 6 of 9 and 16 of 16, and 0.02 higher in the row 14 of 20, which raises the attempts in those rows by 1% and 2%.
- With these thresholds, the larger blocks of the specification would prepare 17% and 20% more attempts in the rows 13 of 19 and 14 of 20 than the cost model assumes, and would do so in fewer rounds.
- By the protocol's rule the format passes 0.9 and 0.8 percentage points more often in the rows 13 of 19 and 14 of 20 (0.726 and 0.681; the crate's example reports 0.724 and 0.682), and the table is correspondingly 1.3% and 1.1% too high in those rows.

By way of comparison, unaided Moulin sends between 3.3 and 3.4 MB per party over about 7 rounds in every row, on a standard key. In the 17 of 25 setting, [Moulin in blocks](block-sessions.md) sends 1.88 MB, preceded by a first signature of 249 MB.

Further reference points come from two published signers, with figures that we counted at ML-DSA-65. [*Triptych*](../../references.md#triptych) sends 249 MB at 16 of 16, nearly all of it offline. This is the per-party mean from its Table 6, multiplied by its 5.1 expected attempts, without the edaBits (preprocessed shared random bits) that its dealer distributes. [*Mithril*](../../references.md#mithril) sends 18 MB at 5 of 6, its costliest cell, and 3.8 MB at 6 of 6. These are its per-run figures of 9.1 and 1.9 MB, doubled for two runs.

On a pool of six blocks, each party in a new signer set sends 9.5 MB for a first signature at 8 of 8, and 9.5 to 10.1 MB from 5 of 7 to 11 of 15.<sup>[measured](../../benchmarks/designs/glaze.md)</sup> At 7 of 10, a first signature uses 9.6 MB.<sup>[measured](../../benchmarks/designs/glaze.md#bytes-first-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380)</sup> In that setting, the computed mean for unaided Moulin is 11.6 MB (11.2 [as run](../../benchmarks/designs/moulin-unaided.md#bytes-first-t7-n10-f6-batch4-key-standard)).

The *joined form* of Glaze, [a variant](glaze-joined.md) that brings further savings together under one theorem, can lower this initial cost in two ways. The pool can be made smaller, with [a pool of squares](glaze-small-pool.md), or a signer set can use [a lasting preprocessing key](glaze-lasting-pool.md), which lets it make its random values when the message arrives, after a set-up of tens of megabytes that is done once.

### Measurements

[The Glaze crate](../../code/glaze/core) was run with real proofs on a dealt key, its values $`E`$ coming from [the preprocessing](../../code/glaze/engine). Between 314 and 4,041 signatures were produced at each of six sizes, and four blocks of attempts were committed before each message. The rounds column gives averages over the runs, and the last column puts the attempts used next to those in Table 1.<sup>[measured](../../benchmarks/designs/glaze.md)</sup>

| $`T`$ of $`N`$ | kB sent; received | rounds | seconds of one core | attempts (Table 1) |
|-|-|-|-|-|
| 5 of 7 | 106; 279 | 5.1 | 0.49 | 7.8 (7.7) |
| 8 of 8 | 130; 481 | 5.2 | 0.67 | 12 (12) |
| 7 of 10 | 166; 465 | 5.3 | 0.80 | 17 (18) |
| 12 of 12 | 276; 901 | 5.5 | 1.4 | 34 |
| 9 of 13 | 318; 761 | 5.6 | 1.5 | 40 (41) |
| 11 of 15 | 670; 1,288 | 6.1 | 2.9 | 89 (90) |

At 11 of 15, the specification's larger blocks prepared 158 attempts per signature. The cost model counts 143.

Two changes would bear on the preprocessing that fills the pool:

- The pool can run on [the preprocessing over modules](../../proofs/glaze-modules.md), with a proof for each order of bytes, the same at all parties, that assumes [five named properties](../../proofs/moulin-engine-modules-bytes.md#1-what-the-proofs-read). This shifts the preprocessing's assumptions to MLWE at other parameters, in return for somewhat more bytes and a larger initial cost before a first signature. A form that uses a lasting preprocessing key [removes the ring](glaze-lasting-ladder.md#multiplication-from-module-lwe-samples) altogether.
- [Products by carries](../../proofs/engine-carries.md) would shrink the pool, and thereby a later signature.

Where $`2T - 1`$ parties preprocess and $`T`$ sign, [Pingo with helpers ahead](pingo-helpers-ahead.md) checks scores on shares, and its preprocessing needs no assumption beyond the standards.

## Preprocessing by oblivious transfer

The pool needs fewer than a hundred secret multiplications per attempt. A jointly secret nonce needs tens of thousands, and that gap leaves room for a far more expensive preprocessing. [Nunatak on oblivious transfer](../test-opened/nunatak-ot.md) describes one for Boolean circuits, with assumptions that reduce to the instance ML-DSA-65 is built on. The idea behind *Glaze on oblivious transfer* is to produce Glaze's exponential values $`E`$ with that preprocessing.

This form would sample each $`E`$ as a *two-stage coin*. Unlike the public coin that rotates the latents, this coin is kept secret.

1. Every attempt draws a coarse exponential. Its multiple of $`\ln 2`$ comes from a chain of fair bits, as in Glaze, and its remainder $`r`$ from seven uniform bits.
2. Attempts that pass, of which there are few, move on to a second, exact coin: a geometric number $`K'`$ that corrects the seven bits. Each $`K'`$ goes to one attempt, and an attempt never receives a second $`K'`$. Reusing a $`K'`$ bounds it, and thereby bounds $`r`$ and the released score as well. From many releases of that kind the honest share can be recovered.
3. The parties open $`K' - r`$ and go on only if it is non-negative.

Measured in steps of $`\ln 2/128`$, $`K'`$ reaches $`r`$ with probability $`2^{-r/128}`$, the weight an exponential would give $`r`$. Because $`K'`$ is memoryless, the value opened for an attempt that continues does not depend on $`r`$. Were the form built from standard pieces on a dealt key, the security of the whole signer would reduce to the lattice problems behind ML-DSA-65.

The form falls behind Glaze. Every pool runs a fresh set of base oblivious transfers, so a security bound would pay for them once for each pool, failed ones included. Besides, the form offers no hedge against bad randomness: bytes that others know give the nonce, and one release then gives the share.

## Limitations

- *A dealer, where one makes the key, is trusted.* If one error encrypts an honest party's share to a cheater, the key can leak, and at 5 of 7 the outcome is a forgery.<sup>[measured](../../code/experiments/attacks-glaze/tests/sources_dealer.rs)</sup> When a party receives several shares, one error that passes one of them to a cheater can leak the key in the same way, as happens [in the joined form](glaze-joined.md#limits), and here too 5 of 7 ends in a forgery. Sending a share on a cheater's channel has the same effect with one share each.<sup>[measured](../../code/experiments/attacks-glaze/tests/sources_dealer.rs)</sup>
- *No latent may ever be revealed.* Opening two leaves in the same block discloses the difference of two directions, all 257 of its entries, and the two proofs leak the latent itself.<sup>[measured](../../code/experiments/attacks-glaze/tests/copies_proofs.rs)</sup> From about 1,400 blocks of that sort one obtains the signer's residual $`\mathbf{x}`$.<sup>[computed](../../code/calc/security/attacks-glaze-two-leaves.py)</sup>
  - A process that answers twice after a clone or a reset loses its share this way, as in Rime. With $`T - 1`$ cheaters involved, or if every signer is cloned, this uncovers the share and ends in a forgery.<sup>[measured](../../code/experiments/attacks-glaze/tests/copies_uses.rs)</sup> Repeated random bytes, both at the start of a pool's MPC and at the later calls, have the same effect.<sup>[measured](../../code/experiments/attacks-glaze/tests/sources_repeat.rs)</sup> A repeat confined to the start lays open the pool's coins and MAC keys, and the check then lets false links through.<sup>[measured](../../code/experiments/attacks-glaze/tests/sources_engine.rs)</sup> [Over many releases the key is then lost](../../security/randomness-joint-test.md#glaze).<sup>sketch</sup>
  - In signing, bytes that the cheaters know cause no harm if a key that only the signer holds, and that each draw hashes, is kept secret, and if the bytes at the start of a pool's MPC never repeat under the key.<sup>[proof](../../proofs/glaze.md#the-hedge)</sup> That static proof applies to [quantum queries](../../proofs/glaze-quantum.md#2-the-theorem) as well. It takes the bytes of the dealer or of key generation as sound, and it covers keys generated on steps that no crate runs, both [at <i>N</i> &gt; <i>T</i>](../../proofs/glaze.md#key-generation) and [at <i>N</i> = <i>T</i>](../../proofs/glaze-keygen-all.md#4-the-theorem).
  - [A sealed form](../../security/randomness-joint-test.md#glaze) is neither specified nor built. It stays secure under cloning if each pool has an honest signer that is never cloned and whose draw never repeats. Where $`T - 1`$ of $`T`$ signers cheat, it consequently tolerates no cloning. [Its proof](../../proofs/resets-glaze-requests.md) is static and for a dealt key, remains valid [against quantum queries as well](../../proofs/glaze-quantum.md#6-the-sealed-form-and-adaptive-corruption), and needs timing that discloses no count, verdict or work. It lifts to [later corruption via a guess](../../proofs/resets-lift-glaze.md#3-glaze-in-the-sealed-form), if this signer is never corrupted or is [safe under link keys](../../proofs/resets-general.md#2-link-keys), which requires erasure, secret link draws and links taken before it is corrupted.
  - No step's timing may reveal the shell. If the time taken by each sample of a radius shows how many tries it needed, 31,000 releases expose the line of the residual at each root.<sup>[computed](../../code/calc/security/attacks-glaze-top-shell.py)</sup>
- *Uncaught faults.* Nothing tests a response before it leaves the signer. In the presence of $`T - 1`$ cheaters, one fault in the step that computes the response can expose the share and permit a forgery from a single release.<sup>[measured](../../code/experiments/attacks-glaze/variants/answer-faults.out)</sup> [A paper proof](../../proofs/glaze-faults.md) exists for a local test against one fault, but the test appears in neither the specification nor the code.
- *No party is identified.* A false commitment or response implicates no one. [Audits](glaze-audited.md) and [proofs on demand](glaze-named.md) would provide identifiable abort, but each exists only as a sketch. [Names on samples](glaze-lasting-forced.md) brings it to ML-DSA-87's verifier for a dealt key and store and with a board, and its argument is likewise only sketched.
- *Static corruption and classical queries.* Adaptive corruption is paid for by guessing the $`T - 1`$ corrupt parties among all parties that may sign, [which no classical proof that simulates without the key and runs the adversary once can avoid](../../proofs/glaze-guess.md#4-the-lower-bound) if every set of $`T`$ may sign. If only one such set signs under a dealt key, the guess amounts to the factor $`T`$.<sup>[proof](../../proofs/glaze-guess.md), assuming that honest pools become ready, that keys pass their check at the estimated rate and, on centred rows, that a file passes [Install](../../specs/glaze-centred.md#6-making-testing-and-installing-the-file)</sup> For quantum queries, modelling KMAC and the hashes as oracles, a bound exists for static corruption, or with the same guess, on [a dealt key](../../proofs/glaze-quantum.md#2-the-theorem) and, for one [description](../../terms.md#description), on keys from [five rounds](../../proofs/glaze-keygen-quantum.md) ($`N \gt T`$) or [Rime's rounds](../../proofs/glaze-keygen-all.md#6-quantum-queries) ($`N = T`$).<sup>proof</sup> For one deal, static, with proofs at 228 bits, the bound's terms in queries are $`2^{-35.2}`$ at $`2^{128}`$ queries in $`2^{64}`$ layers and $`2^{-3.2}`$ in $`2^{96}`$. At 192 bits it becomes vacuous as soon as the product of queries and layers exceeds $`2^{189.7}`$, or at about $`2^{144}`$ queries or more.<sup>[computed](../../code/calc/variants/glaze_quantum_terms.py)</sup> These terms are multiplied by the guess and by the runs of key generation, and solvers keep a database whose gates the bound leaves uncounted. [A bound in Lean](../../proofs/glaze.md#what-lean-covers-and-open-steps) exists as well, but it states no security level. Taking one standard ML-DSA-65 key as the reference, for a dealt key at 7 of 10 and with the database and look-ups counted as free, the paper bound is +1.0 and −0.3 bits at circuit depths $`2^{40}`$ and $`2^{64}`$ with proofs at 228 bits (−6.7 and −8.0 under the guess), and −25 and −33 with proofs at 192 bits. Modelling [a database in a circuit](../../security/margins-games.md#premises-that-move-a-level), with look-ups still free, moves the figures to about −34 and −58 at both lengths.<sup>[estimated](../../security/margins.md#variants)</sup> The Lean bound says nothing once the product of queries and their depth reaches $`2^{190}`$, or at $`2^{125}`$ queries and beyond. For proofs at 228 bits the two thresholds rise to $`2^{225}`$ and about $`2^{168}`$.
  - [Hardened forms](glaze-joined-hardened.md) of the joined form meet later corruption by a guess of the corrupt set; that they meet it without a guess is a conjecture. They add a level against quantum queries. If only $`T`$ sign, if all sign on ML-DSA-65's verifier, or if later corruption is handled without a guess, this level requires the reduction's quantum database to be free. They are safe under cloning as well, if each pool has one signer, and key generation one party, that is never cloned, corrupted or read and whose draw never repeats.
- *Further limits.* [Strong unforgeability](../../proofs/glaze-strong.md#2-the-theorems) adds one MSIS term if a message may receive one signature for each attempt that could still pass the test, on average at most 1.0 to 1.7 for a block named in advance (under quantum queries, for each attempt of a block). When only released attempts count, the price is a further 31.5 bits on SelfTargetMSIS at $`2^{30}`$ answered attempts.<sup>proof; figures [computed](../../code/calc/variants/glaze_strong.py)</sup> The key is not transferable to a new group. Through [a renewal](glaze-renewal.md), a different key built on [seeds shared by small groups of parties](glaze-group-keys.md) and ML-DSA-87's verifier can follow a few committees, if it is designed with this in mind. In the theorem, a message is taken as approved as soon as one honest party approves it. Under classical queries and static corruption, its bound holds as well in the setting where [every honest signer of a set must approve](../../proofs/levels.md#glaze). When there are $`T - 1`$ cheaters a set contains just one honest signer, so the two rules agree and no loss arises. In other cases the stricter rule loses a factor no larger than 20 on the specified parameter sets.<sup>proof</sup>
- *Growth.* The number of attempts is still exponential in $`T`$, and seeds grow as $`\binom{N-1}{T-1}`$. At 13 of 19 a party holds 18,564 seeds for pieces and derives noise keys for 12,616 groups. (The specified dealer works differently: it hands out a share and a residual for each set listed before the deal, and no other set can use the key.) Glaze itself stops short of 17 of 25. On ML-DSA-65 that size is beyond the proof's parameters, and the cost model estimates 11 MB there, three times the bytes of unaided Moulin. The design goes further with [the joined form](glaze-joined.md), with [ML-DSA-87's verifier](glaze-87.md), and [on samples](glaze-lasting-samples.md#six-optimisations-of-the-preprocessing-session), which reaches 17 of 25 on ML-DSA-65 at 2.2 MB.
- *The score's padding* accounts for about a sixth to a fifth of the exponent: $`B^2`$ lies [1.40 to 1.52 times](../../proofs/glaze.md#theorem) above the mean squared length that it covers, and the exponent grows almost in proportion to $`B`$. Hiding $`v`$ would not let the padding be dropped, since proofs are given only for a selected attempt, one whose $`v`$ fell in the window. By sacrificing attempts, a cheater can shift its score in them so that $`v`$ reaches the edge of the window, and then read the spread of the honest score off the verdicts. If there were no padding, that spread would depend on the key and the verdicts would leak information about it. In a run by seven cheaters at 8 of 8 with no release, $`2^{28}`$ and $`2^{30}`$ verdicts recovered $`\kappa^2`$ at the roots, up to a shift and a factor, with correlations 0.81 and 0.95. With the padding in place the correlation is −0.05.<sup>[measured on a model](../../code/calc/security/attacks-glaze-spectrum.py)</sup>
- *Downloads* consist mainly of proofs, of which a party receives $`T - 1`$ with each release.

## Other intermediate designs

In Glaze, each signer's nonce stays local and only the decision to accept is joint. Glaze is one of the designs that lie between Rime, in which each signer tests its response, and unaided Moulin, in which the entire nonce is jointly secret. The [lower bound for local nonces](../walls/local-nonces.md) does not rule out other designs. All it says is that, for proofs that simulate without the key in a Gaussian model, a joint test on unchecked scores has Rime's exponent $`T^{3/2}`$.

With fewer than 14 signers, two of these designs are less expensive than Glaze.

- [A pooled pick](glaze-pooled-pick.md). Each party proves all its latents before the message, which makes the padding unnecessary. The pooled pick sends far less than Glaze, but over dozens of rounds. Its argument is [a sketch](../../proofs/glaze-pooled-pick.md#theorem).
- [Its mirrored form](glaze-mirrored-pick.md) needs fewer rounds. It runs on ML-DSA-87's verifier and the narrower key. It is an idea, with no bound.

The other designs are worse than Glaze, or better only at Glaze's upper end and beyond.

- *A partly joint nonce.* The nonce is jointly secret on some of its polynomials and local on the rest. Each joint polynomial costs 95 kB or more per attempt (a mean over the 11 polynomials, with ring-LWE preprocessing in [blocks](block-sessions.md) of 238; 176 kB in batches of 32), compared with 3.5 to 4.1 kB for a whole attempt of Glaze. One joint polynomial lowers the bound on attempts for local tests by a factor of at most 5.9 at 13 signers and about 14 at 17 (14.4 to 14.5), which does not offset a factor of at least 24 in bytes per attempt. With two or three joint polynomials the joint part alone costs 2.3 MB or more at the bound, more than the 1.9 MB of a wholly joint nonce in blocks. With all six polynomials of $`\mathbf{y}'`$ joint and a key part that is free on them, the bound is void.<sup>[estimated](../../code/calc/bounds/reject-partly-joint.py)</sup>
- *[A staged nonce](staged-nonce.md).* The joint part of the nonce is generated only after the test on the local parts has passed. [With the blocks swapped](staged-swapped.md), the local parts lie on the wide block of the nonce and only the narrow block is joint. [A joint nonce on five of the six polynomials of <b>y</b>′](staged-rows.md) keeps a centred row local and extends the idea to 17 of 25; that form is a sketch.
- *A hidden choice among many challenges.* One nonce meets many challenges, and a hidden choice selects one. Every score must then be proved, with a joint distribution that is public and forced. [A form with a sketched proof](glaze-ranked-pick.md) compares the sums on shares, in seven more rounds for each block (nine instead of two), so a signature takes about three times the rounds. It saves nonces and adds to each nonce and each proof, so it can help only where nonces dominate the bytes.
- *Scores bound before the challenge but free in shape.* A cheater aligns its vector with a part of the challenge that it has guessed. We conjecture that the exponent $`T^{3/2}`$ remains, with a smaller constant ([the argument](../../proofs/lower-bounds/reject-gauss.md#inputs-bound-before-the-challenge)).
- *A Shamir key.* Its shares are not short. No test on local nonces lets a proof simulate passes without the key, [at a small error and without using the public key's <b>t</b>](../walls/short-shares.md).

## Related work

Moulin also reaches its decision by testing one scalar. Moulin derives that scalar from a score shared among the parties and opens it under a secret mask. In Glaze the scalar is a sum of local scores, opened without a mask. Three components are inherited from other threshold signers.

- Short replicated pieces with local rejection are taken from Finally! [[del Pino, Niot 2025](../../references.md#finally)] and Mithril [[Celi et al. 2026](../../references.md#mithril)].
- Pairwise masks are adopted from Threshold Raccoon [[del Pino et al. 2024](../../references.md#raccoon-t)]. Each mask is keyed on the messages that a party has seen, the same keying found in [[Espitau, Katsumata, Takemure 2024](../../references.md#tanuki)] and [[Katsumata, Reichle, Takemure 2024](../../references.md#krt24-static)].
- The joint accept bit before the response has its source in signers by MPC. It appears in [[Tang et al. 2023, section 1.2](../../references.md#tang23)] against a dishonest majority, and, for ML-DSA, in Trilithium [[Dufka et al. 2026](../../references.md#trilithium)], which has two signers and a helper, and in Quorus [[Bienstock et al. 2026](../../references.md#quorus)].

Signatures aside, parties in [[Yıldırım 2016, section 3.2](https://arxiv.org/abs/1604.07177)] release noisy log-ratios for one decision on their sum. In [[Brassard et al. 2016, section 3.3](https://arxiv.org/abs/1303.5942)] a leader tests local proposals without checking the parts.

For Glaze, the sources are grouped by component.

- *The latent and the padding.* Completing a covariance with added noise is the method of [[Peikert 2010](https://eprint.iacr.org/2010/088)] and [[Devevey et al. 2023](https://eprint.iacr.org/2023/1477)]. Noise of deviation $`D`$ and mean $`-D^2/2`$ on a log-ratio appears in [[Ceperley, Dewing 1999](https://arxiv.org/abs/physics/9812035)]. [[Seita et al. 2017](https://arxiv.org/abs/1610.06848)] pad a log-ratio's normal error, whose mean is zero in their setting, to a fixed variance, and solve for a table that this error smooths into logistic noise.
- *The joint coin*, which rotates a committed direction and shifts a committed shell index. Using a joint coin to force a committed sample is coin flipping into the well [[Goldreich 2002, section 2.3.2.1, after Blum](../../references.md#coin-well)]. In differential privacy it certifies noise [[Dwork et al. 2006, section 3](../../references.md#dkmmn06); [Biswas, Cormode 2023](../../references.md#bc23); [Bell et al. 2024](https://eprint.iacr.org/2024/938)]. [[Sabater et al. 2023](https://petsymposium.org/popets/2023/popets-2023-0058.php)] shift a committed index into quantiles.
- *Blocks and links.* The input step of proofs by vector OLE [[Yang et al. 2021, Figure 4](../../references.md#quicksilver)] is a witness minus a committed mask, with a public-coin version in [[Baum et al. 2023, section 6.1](https://eprint.iacr.org/2023/996)]. [[Alkeilani Alkadri et al. 2020](https://eprint.iacr.org/2020/007)] cover many attempts with one root. The link, which ties the committed shares of $`E`$ to those of the MPC, derives from [[Lycklama et al. 2024](https://arxiv.org/abs/2402.15780)] and from the input check of [[MASCOT, Protocol 3](../../references.md#mascot)].
- *The exponential $`E`$.* The chain of fair bits, built on Ahrens and Dieter's split at $`\ln 2`$ [[Devroye 1986, section IX.2.2](../../references.md#devroye86)], is that of [[Dwork et al. 2006, section 4](https://doi.org/10.1007/11761679_29)].

Glaze's two-stage coin on oblivious transfer assigns a coarse exponential to every attempt and an exact geometric correction only to the few attempts that pass. It is assembled from known components:

- A uniform value $`U`$ below $`m`$, plus $`m`$ times a geometric value, accepted with probability $`e^{-U/m}`$ [[Canonne, Kamath, Steinke 2020, Algorithm 2](https://arxiv.org/abs/2004.00010)].
- Von Neumann's generator, together with the memorylessness that renders the opened correction independent of the coarse remainder [[Devroye 1986, sections IV.2.2 and IX.2.1](../../references.md#devroye86)].
- Comparators that compute the digits of a geometric value [[Dwork et al. 2006, sections 4.1, 4.2 and 4.4](../../references.md#dkmmn06)].
- Canonne et al.'s sampler, run on Boolean shares [[Keller et al. 2024, Protocol 1](https://eprint.iacr.org/2023/1594)].
- Delayed acceptance, where an expensive factor is tested only if a cheap one has already passed [[Christen, Fox 2005, after Fox, Nicholls 1997; Banterle et al. 2019](../../references.md#delayed-acceptance)].

For this coin, the preprocessing on oblivious transfer is built from edaBits [[Escudero et al. 2020, section 3.2](../../references.md#edabits)] and the link of [[Lycklama et al. 2024, Protocol 4.2](../../references.md#lvkkh24)].

Further sources, including those of the MAC check on the links and of the rotation, are cited in [the proof of Glaze](../../proofs/glaze.md).

## Variants

The design and its proof reach 17 of 25 through either of two changes, [more signers than the threshold](glaze-more-signers.md) and [ML-DSA-87's verifier](glaze-87.md). When the majority is honest, the design also grows to that size on [a ramp key](glaze-ramp.md) (in outline). Like [Pingo](pingo.md), a majority can check scores on shares and do without proofs, with helpers as in [Pingo for helpers and larger groups](pingo-wider-check.md), or [before the message](pingo-helpers-ahead.md). If there are three signers and at most one of all $`N`$ parties is corrupt, it can [drop the proofs](glaze-committees.md).

Several forms reduce the bytes. [A short proof for each verifier](glaze-cheaper-parts.md), based on LPN, reduces the downloads. Two forms reduce the number of attempts: [a widened latent](glaze-shaped.md) and [a centred row](glaze-centred.md). Three forms shorten the proof of a score: [a lean statement](glaze-lean.md), [the joined form](glaze-joined.md), and [a tossed proof](glaze-tossed-proof.md) at the cost of two more rounds.

For a different goal, [a narrower key](glaze-narrower-key.md) on ML-DSA-87's verifier means fewer attempts at 17 of 25. The key is in ML-DSA-87's format, which makes it appear to be at category 5. An estimate, however, puts it at ML-DSA-65's level, and its security calls for an assumption peculiar to this form.

If a key is to have a limited lifetime, [a count for each signer set](glaze-set-counts.md) caps how often each set signs, which makes the key expire. Up to its count, a set signs almost as cheaply as a fixed set. For the count to hold, signers keep records on disk that must never be rolled back.

The proofs of some forms cover $`2^{44}`$ attempts per party, a number that goes uncounted. That falls short of the $`2^{60}`$ attempts for which a long-term key is proved. These forms appear [on a separate page](glaze-sized.md). One of them, [Glaze on a menu in fewer rounds](glaze-menu-rounds.md), trades bytes for rounds, starting at three rounds.

The full [protocol and proof](../../proofs/glaze.md) are in the repository, as are the [specification](../../specs/glaze.md), [code](../../code/glaze) and [benchmarks](../../benchmarks/designs/glaze.md).
