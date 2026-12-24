# Glaze on a ramp

Glaze's joint rejection test is applied here to a key shared under an honest majority, in which fewer than $`T/2`$ of all $`N`$ parties may be corrupt. Thanks to the majority, each signer's protected part of the key can be narrow, and the joint test needs considerably fewer attempts to pass than it does in Glaze. The design that results, *Glaze on a ramp*, seldom improves on its neighbours. It sends fewer bytes in a narrow range only, and it receives several times more. It draws on [Glaze](glaze.md) and [the ramp key](../test-split/rime-wider.md#a-ramp-key-under-an-honest-majority).

Glaze tolerates $`T - 1`$ corrupt parties but needs many attempts to do so. Many committees assume fewer corrupt parties, namely that at most $`f \lt T/2`$ of the $`N`$ parties are corrupt. [Rime on a ramp](../test-split/rime-wider.md#a-ramp-key-under-an-honest-majority) exploits this assumption to make the secrets short, with each signer testing its own response. Glaze on a ramp retains Rime's ramp key, but in place of those separate tests it runs Glaze's single joint test on that key.

## Summary of Glaze

The sections below rely on these parts of Glaze.

- The *residual* of a signer is the part of its key share that must be protected by the rejection test.
- Each signer derives from its residual a local value of $`\theta`$, which is its contribution to the test. One joint test is applied to the sum of the local values, and every signer attaches a proof that its local value is correct.
- Local values are never sent in the clear but are masked by the signer's share of a secret exponential variable $`E`$, which is fresh at every attempt.
- An MPC generates the shares of $`E`$ beforehand and places them in a *pool* that signing draws on.

When $`T - 1`$ parties are corrupt, a residual must be wider than a hard key. Since the exponent in Glaze's count of attempts grows with the square root of the residual's variance, wide residuals mean many attempts.

## Narrower residuals under an honest majority

As with Glaze's key, the key is a sum of pieces, one per set of $`T - 1`$ parties, each held by the parties outside its set.

With $`T - 1`$ of the parties corrupt, a single piece lies beyond their reach, and that piece has to be a hard key in isolation. If only $`f`$ parties are corrupt, every piece held solely by honest parties is beyond their reach, and there are $`\binom{N-f}{T-1-f}`$ such pieces, 24,310 in the 17-of-25 case with $`f = 8`$. It suffices that their sum be hard, which allows each piece to be narrow.

Next, the ramp key strips away most of each share. As described for [the ramp key](../test-split/rime-wider.md#a-ramp-key-under-an-honest-majority), triples of parties share estimates, and a signer subtracts these, leaving the residual. Since the pieces are narrow, the variance of a residual is a small fraction of a hard key's, and the joint test passes in far fewer attempts.

## Hiding the residual

Nothing may ever reveal a residual this far from a hard key, and Glaze already guarantees that nothing does. The block's mask covers the intermediate values that depend on one signer's residual, namely the latent value and the ring element $`\kappa`$ that bounds the residual at each root. The share of $`E`$ covers the local value of $`\theta`$, and pairwise masks cover the response. Nothing is opened but sums over all honest signers, and the honest residuals add up to the hidden sum of pieces plus terms that the proof already concedes to the adversary.

There are two further, smaller gains from the honest majority.

- The threshold $`\Lambda`$ of the test has to allow for what corrupt parties can add, and it is slightly lower when $`f`$ parties are corrupt than when $`T - 1`$ are.
- A local value's proof requires only $`f`$ verifiers, as every set of $`f + 1`$ parties contains an honest one. The signers sit in [a cyclic order](glaze-more-signers.md#checking-proofs-on-a-ring), with each checking the proofs of the $`f`$ signers before it. Because a hash of the list of all local values labels the response masks, nothing is opened unless every honest signer accepts the same list. A signer accepts a list only if it holds exactly one entry for each signer, its own entry is the one it sent, the shares of the linking value below add up and the sum passes the test; an extra entry or an unchecked own entry gives an untested release.

## Preprocessing on Shamir shares

The mechanism that Glaze itself uses to fill the pool relies on ring-LWE. If $`T \ge 2f + 1`$, honest signers form a majority of the signer set. In that case the pool can instead be filled by the mechanism of [majority Moulin](moulin-majority.md), which works on Shamir shares of degree $`f`$ and over channels built on ML-KEM.

Each signer has to demonstrate that the share of $`E`$ it uses is the one output by the MPC. A masked linking value achieves this without MACs. Its shares are required to lie on a single polynomial of degree $`f`$, and since at least $`f + 1`$ of them are honest, any false share is detected.

Using Shamir shares brings a separate risk. Together, the $`f`$ corrupt shares and the value of $`E`$ determine the polynomial and hence every honest share. An honest signer sends the sum of its local value and its share. The local value is small, and there are only 1,664 possible values of $`E`$. This would let the corrupt parties try every value of $`E`$, subtract the honest shares that value implies, and keep the one that leaves small numbers, after which the released responses would reveal the key. This is prevented by two rules.

- **Pads.** The shares are masked with one-time pads that sum to zero across the signers. The share of $`E`$ and each of the four shares of the mask on the linking value each need a separate, independent pad, since otherwise opening the linking value would expose the pad on $`E`$.
- **Agreement on the coin.** Before sending any share of a linking value, the signers confirm to one another, using tags derived from the pairwise shared keys, that they hold the same outcome of Glaze's public coin. Opening shares under two outcomes reveals $`E`$.

The MPC must also hide $`E`$ on its own. Apart from the squares that give its random signs, every product opens under a fresh mask of its own, and no product touches the masks of the linking value. A mask left out or used twice is enough for the opened values to single out $`E`$ or narrow it to two candidates. Each party looks up degree, dealers, keys and threshold in its record of the key, and never in the coordinator's request. A pool is made by exactly $`T`$ parties of the key and stays in memory: it is never stored, copied or resumed. [The proof on fewer verifiers](../../proofs/glaze-variants.md#fewer-verifiers-for-each-proof) pairs each rule of the pool with the attack on it.

## Security

The argument is sketched below in three steps.

1. The ramp key generation produces a hidden sum that is Gaussian and has the width of a hard key, even conditioned on the estimates shared by triples.
2. Next, for any number of honest signers, the games from Glaze's proof simulate every release from the image $`\mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$ of that sum.
3. Last, that image is replaced by a uniform vector under MLWE with continuous errors, namely errors drawn from a real normal distribution. The [classification of assumptions](../ground/assumptions.md) places this on rung 3, MLWE at a distribution other than the one the standard uses. At that point a forgery solves SelfTargetMSIS.

For this game, a message is considered signed as soon as every honest party of a single signer set has approved it, which can be as few as $`T - f`$ approvals, or nine at 17 of 25.

The argument leaves one premise unproved. For the preprocessing mechanism of majority Moulin, a theorem states that its outputs can be resampled without altering the adversary's view, and a further step deals with its channels. Both results are proved for the programs and keys of majority Moulin. Glaze on a ramp assumes that they hold as well for the programs and keys it uses, and for the pads, the rounds and the size of the pool.

## Cost

With the joint test, the number of bytes each signer sends stays almost constant as the group grows. Received bytes, on the other hand, increase, because each signer downloads the proofs for the local values of $`f`$ others. Since the proof of a local value goes out after the message, the design is of use only where sent bytes are scarce and cost the same before and after the message.

Relative to neighbouring designs the advantage is slim. For small groups, Rime on a ramp is cheaper in both directions. By [an estimate](../../proofs/atlas-estimates.md#a-joint-test-beside-an-honest-majority-turns-on-the-price-of-a-proof), Glaze on a ramp sends fewer bytes only from 15 signers up, and only at 17 of 25 once both designs use a centred row; even there it receives several times as many bytes. In the 17-of-25 setting, the plain form of [Pingo](pingo.md#costs) uses fewer bytes in both directions.

## Limitations

- **Corruption beyond $`f`$.** One more corrupt party than $`f`$ defeats the test. With $`f + 1`$ corrupt signers, the coalition can read the exponential variables or, if its members are adjacent in the cyclic order, leave a local value unchecked. In that case the key leaks through the released responses, as though nothing had been rejected. With a pool filled by Glaze's ring-LWE mechanism (rung 4a), which hides $`E`$ from any $`T - 1`$ signers, and with $`f + 1`$ verifiers for each proof, so that an honest one checks each corrupt signer, the test stays in force. Even so, the additional corrupt party holds some hidden pieces, which costs the hidden sum part of its variance.<sup>[computed](../../code/calc/variants/glaze_ramp_one_more.py)</sup> The bound $`f`$ covers all $`N`$ parties, signers and non-signers alike.
- **Group size.** The design scales only a little past 25 parties. For each of the $`\binom{N-1}{T-1}`$ pieces it holds, a party stores a seed and checks a residual. That is 735,471 pieces at 17 of 25 and roughly 190 million at 23 of 34.
- **Each pool belongs to one signer set** and becomes unusable if any of its signers is absent.
- **Inherited limitations.** Every limitation of the two parent designs applies. As in Glaze, [no latent may ever be revealed](glaze.md#limitations). As on Rime's ramp key, [any 15 parties at 17 of 25 can recover the key](../../proofs/rime-wider-stores.md#3-the-rows). False commitments or responses do not identify a cheater. The key cannot be transferred to a new group, and no proof covers adaptive or quantum adversaries. During key generation a single corrupt party can shift the key and thereby keep a veto over signing. A failed run holds secrets of keys that are still live.

## Related work

Glaze on a ramp costs more as $`f`$ approaches $`T - 1`$, until it reaches the cost of Glaze.

Holder sets borrow their ramp structure from [Micali and Sidney, 1995](../../references.md#ms95). The cyclic assignment of verifiers follows [PeerReview](../../references.md#peerreview). Masks keyed on the view derive from [Espitau, Katsumata and Takemure, 2024](../../references.md#tanuki) (section 2.1) and [Katsumata, Reichle and Takemure, 2024](../../references.md#krt24-static) (section 1.2). Credit for the other components is given in the two parent pages.

With an honest majority, local values could also be checked on shares rather than with proofs, as [Boneh et al., 2019](../../references.md#bbcgi19) and [Yang and Wang, 2022](../../references.md#yw22) do. [Such a check](pingo.md) becomes much smaller when the shares are derived from seeds.
