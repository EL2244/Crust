# Glaze with a tossed proof

One component of [the joined form](glaze-joined.md) of [Glaze](glaze.md), the proof of a score, is modified here, and everything else is left as it was. Familiarity with both of those pages is assumed.

The joined form derives two of the proof's challenges from a hash; here the signers toss them jointly. This limits a false proof to disabling Glaze's joint test once per block. The reduction absorbs that into a small factor on the adversary's advantage, and the additive term that remains lies [under 2<sup>−102</sup>](../../proofs/glaze-tossed-proof.md#4-the-theorem). With the two changes in place, the proof of a score can tolerate a soundness error in the region of $`2^{-85}`$ (in the joined form it is held to the region of $`2^{-192}`$), and it is correspondingly shorter. Each call becomes two rounds longer, and so does each pool. The setting and the assumptions are inherited from the joined form, with no additions.

## Setting

Glaze runs the rejection test jointly among its signers. A signer's *score* is its share of a number that the test opens. The signers prepare *attempts* before the message and collect them in a *pool*, one pool to each signer set; an attempt is one nonce used with one challenge. A pool splits into *blocks*, each holding the attempts that one *call* (one signing of a message) uses up. In a call, the signers prove their scores correct and check one another's proofs. In the joined form, these proofs are the bulk of what reaches a signer.

Proofs in the joined form get their challenges from a hash. A cheater can keep rehashing until a challenge suits it, and each soundness error must be in the region of $`2^{-192}`$ to hold up against that. When the signers toss the challenges jointly, a cheater is down to one try in each block.

## Soundness error of the score proof

A score is proved with a [SmallWood](../../references.md#smallwood) proof. A signer commits to a table of values through Merkle trees. Of the proof's challenges, two concern us.

- A *degree test* checks that the table's rows are polynomials of low degree, using random linear combinations of them.
- The proof ends by opening each tree at a few *positions*, and a false claim comes to light at them.

The other challenges stay hashed, and their errors sum to under $`2^{-196}`$ for each hash call. In the main case that remains, a false claim is a sent polynomial other than the correct one. Two distinct polynomials of low degree agree at few points, here at most 28 of 8,192. Ten distinct positions are opened, and a false proof passes only if all ten fall among those 28, which happens with probability $`\binom{28}{10}/\binom{8192}{10} \lt 2^{-84.5}`$. The degree test's error is far smaller, so $`2^{-84.5}`$ is the error to be accounted for. These two parts make up most of the proof, and both become smaller when a larger error is allowed.

## Protocol changes

**Degree test.** The signers toss the degree test in the pool, before there is any message. Each signer sends the roots of its trees. The signers then all open committed secrets, and the coefficients of the combinations are obtained by hashing these secrets. Each signer must also bind its answer to this test before the main toss of the pool — the random rotation of directions that Glaze performs at that stage. Failing that, one tree could hold two witnesses, and a cheater, having seen the rotation, would open whichever of them suits it.

**Positions.** Positions are tossed as part of the call. A call in Glaze finishes with two steps, Prove and Answer, in which each signer sends first its proof and then its share of the response. This variant puts four steps in their place.

1. *Fix.* Each signer hashes the first part of its proof and sends the hash. Excluded from that part are the answer to the degree test (bound already) and the values its trees will open.
2. *Toss.* The signer collects the hashes of all the others, and these become its *view*. Not until then does it open a secret that the pool bound for this block.
3. *Open.* The signer tests each secret against what the pool bound. The positions are computed as a hash of the view and all secrets. The signer makes one opening of its trees at those positions.
4. *Answer.* The signer checks the others' proofs and then answers under masks that fail to cancel unless all signers kept the same view.

## Security argument

A tossed coin leaves a cheater nothing to search over, so the cheater's error adds up only across blocks. Over its lifetime a key may see as many as $`2^{68}`$ blocks when 17 of 25 sign on ML-DSA-87 in blocks of 18 attempts, since [the joined form's theorem](../../proofs/glaze-joined.md#7-the-theorem) covers $`2^{72}`$ attempts. If it were counted as an additive term, an error of $`2^{-84.5}`$ in each block would contribute more than $`2^{-17}`$. Holding the term near $`2^{-67}`$, in line with that of Glaze's engine, would call for an error of $`2^{-135}`$ in each block and a longer proof. The rest of the improvement is a matter of bounding what a false proof is actually worth to the adversary.

### Freed releases

The joint test opens $`v = \theta + E`$, with $`\theta`$ the total of all scores and $`E`$ a secret, exponentially distributed value. The test accepts when $`v`$ falls in a window above a fixed level. The accepted attempt is then *called* and has its response released. We use $`v_H`$ for the honest part of $`v`$, made up of $`E`$ and the honest scores. A cheater with a false score that passes can move $`v`$ into the window irrespective of the value of $`v_H`$. A release brought about in this way is a *freed release*.

### Simulating a freed release

Glaze's simulator is given no key. It samples the response from an ideal distribution and lets $`v_H`$ have mass at least $`Ce^{-v_H}`$, where $`C`$ is a constant near 1, at any $`v_H`$ for which correct scores could move $`v`$ into the window. This is valid: the real joint distribution of $`v_H`$ and the response never exceeds $`Ce^{-v_H}`$ times the ideal distribution. This bound holds at all values of $`v_H`$, including those that correct scores never reach.

To check this, suppose $`E`$ is exactly exponential, and let $`\theta_H`$ be the sum of the honest scores. A particular $`v_H`$ arises only from $`E = v_H - \theta_H`$, a point at which $`E`$ has density at most $`e^{\theta_H - v_H}`$. Of this density bound, the factor $`e^{\theta_H}`$ is the weight that makes the response ideal, and $`e^{-v_H}`$ is what remains. From this, a freed release can also be simulated, provided the simulator gives its $`v_H`$ enough mass.

### Tilting the position coin

The tossed coin at issue is the one from which the positions are drawn. A value of it is *bad* if a false proof passes under it, or equivalently if all ten positions are among those where the false polynomial agrees with the correct one. The probability of a bad value is $`\varepsilon`$. Here the simulator tilts this coin, much as Glaze's simulator already does for rare rotations. With weight near $`\varepsilon G`$ it chooses an attempt. For that attempt it draws $`v_H`$ from $`Ce^{-v_H}`$, restricted to the range that honest scores can reach, and it makes the coin take a bad value. Over that range $`Ce^{-v_H}`$ has total mass $`G`$. The range begins [near −2.56](../../code/calc/variants/glaze_tossed_sizes.py) when 17 of 25 sign on ML-DSA-87: honest scores add up to less only with probability near $`2^{-90}`$. That puts $`G`$ at about $`e^{2.56}`$, or 13.

### Comparison of distributions

Fix a value of $`v_H`$ and a bad coin value whose true probability is $`p`$. The ideal response is common to both runs and can be ignored. In the real run this pair has mass at most $`pCe^{-v_H}`$. In the simulated run its mass is at least the product of the chances that the simulator

- makes the new draw, $`\varepsilon G/(1 + \varepsilon G)`$;
- chooses this coin value, at least $`p/\varepsilon`$;
- draws this value of $`v_H`$, $`Ce^{-v_H}/G`$.

This product is bounded below by $`pCe^{-v_H}/(1 + \varepsilon G)`$. In each attempt, then, the real distribution is at most $`1 + \varepsilon G`$ times the simulated one. Over $`2^{72}`$ attempts at $`\varepsilon = 2^{-84.5}`$, these factors have product [<i>e</i><sup>0.002</sup>](../../code/calc/variants/glaze_tossed_sizes.py) when 17 of 25 sign on ML-DSA-87.

The simulator cannot do this without knowing which coin values are bad. The cheater's table enters the tree by way of hash queries, and from those queries the simulator learns it and works out where a false claim agrees with the correct one.

### Scope of the argument

For the argument to work, each successful false proof must free exactly one release. It does not hold for the parts of the proof that are made once for a pool and reused by all of that pool's calls: the link, the digests and the proof on [the key block](glaze-lean.md). On those parts, one success is good for an entire pool. The same goes for challenges derived from a hash, since a search over them can be repeated.

## Costs and comparison

Received bytes account for [most of the saving](../../code/calc/variants/glaze_tossed_sizes.py). Sent bytes are almost unchanged, but two extra rounds are added to each call. When attempts are the main cost, as for ML-DSA-65 in larger groups, the joined form with smaller blocks does [about as well or better](../../code/calc/variants/glaze_tossed_sizes.py) with the same two extra rounds, and the two changes work together. [Moulin in blocks](block-sessions.md) sends fewer bytes on ML-DSA-65 at 17 of 25 ([its runs](../../benchmarks/designs/block-sessions-ring.md), beside row 213 of the same script).

## Limitations

- The view is kept first, and a block's secret is then opened once. If a signer is cloned and the clone opens the secret under a second view, the cheaters can run a search for positions, spending about $`2^{85}`$ hash calls on each release freed. The clone further opens its trees at new positions; two views reveal its secrets, as two proofs do in Glaze. We do not know whether Glaze's sealed form against cloning stays secure with the new rounds.
- Because the error is counted for every prepared attempt, the loss depends on the cap of $`2^{72}`$ attempts. Separately, $`G`$ rises with the number of honest signers.
- A cheater that has seen the positions can abort a call; doing so uses up the block and reveals nothing.
- The tossed challenges are for single messages only. A proof spanning two messages cannot use them, because one false proof would then free two releases.
- Glaze's limitations are inherited: the number of attempts grows exponentially, a large pool is needed for each signer set, cheaters are not identified, and the setting is static and classical.

## Related work

[SmallWood](../../references.md#smallwood) is the proof system. The approach here is that of [Hazay, Venkitasubramaniam and Weiss](../../references.md#hvw20), who toss a degree test and the opened positions among all parties with a statistical error. Counting a false proof as a factor instead of a term draws on [Kolesnikov et al., 2015](https://eprint.iacr.org/2015/055) and the leaky checks of [KOS](../../references.md#kos15) and [TinyOT](../../references.md#nnob12), which can fail where a failure is worth little ([the proof's sources](../../proofs/glaze-tossed-proof.md#9-sources)). The joined form discusses [common positions](glaze-joined.md#savings-left-out), in which all provers open at the same places. [Glaze's simulator](glaze.md#security) is the source of the tilted coin.
