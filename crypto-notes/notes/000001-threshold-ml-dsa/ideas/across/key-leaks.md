# Key leakage through check outcomes

A threshold signer can lose its key at a step well away from the signing equation. The case at hand is a natural resharing step for a Moulin key, on the MPC layer of [tracked Moulin](../test-hidden/moulin-tracked.md). The step is always correct when everyone is honest, and any wrong share trips a consistency check. The trouble is that whether the check fails depends on a secret, and a coalition below the threshold learns about four bits of the key from each [approved](../ground/definitions.md) resharing.

## The resharing step

The setting is a [refresh](keys.md) of a 2-of-3 key, which gives the same three parties fresh shares of that same key. We trace one coefficient $`s`$ of $`\mathbf{s}_1`$, and parties 1 and 2 are the dealers. Their old shares are a line evaluated at 1 and 2, with the key as the line's value at 0, and by interpolation $`s = 2s^{(1)} - s^{(2)} \bmod q`$.

Dealer $`i`$ samples a random line $`\phi_i`$ and, via the coordinator, sends receiver $`j`$ the word $`\phi_i(j) + \pi_{ij} \bmod q`$. The pad $`\pi_{ij}`$ is derived from a seed that only $`i`$ and $`j`$ share, and this keeps the coordinator from reading the lines. The analysis concerns receiver 3 only, and $`\pi_i`$ is short for $`\pi_{i3}`$, a residue in $`[0, q)`$. The coordinator passes on the sum $`x`$ of the two words, and a random linear check tests whether the received points are all collinear.

If the check passes, each dealer $`i`$ publishes the offset $`o_i = L_i s^{(i)} - \phi_i(0) \bmod q`$, using the Lagrange weights $`L_1 = 2`$ and $`L_2 = -1`$. Adding $`o_1 + o_2`$ to their points, the receivers end up with a new line that takes the value $`s`$ at 0.

The modular arithmetic is where the step goes wrong. The MPC layer adds vectors modulo a 44-bit prime $`P = 240 \cdot q \cdot 2^{13} + 1`$. That puts the sum of the words in $`\mathbb{Z}_P`$, and receiver 3 must convert back to residues modulo $`q`$. The notation $`v \bmod^{\pm} P`$ means the centred lift of $`v`$, the representative of $`v`$ in $`(-P/2, P/2]`$. Where $`\pi = \pi_1 + \pi_2`$ is the sum over the integers, the flawed step computes the receiver's point as

```math
\big( (x - \pi) \bmod^{\pm} P \big) \bmod q .
```

In honest runs $`x - \pi`$ falls between $`-2q`$ and $`2q`$, well below $`P/2 \approx 2^{43}`$. There the lift has no effect, and honest inputs pass all tests.

## The attack

The adversary corrupts the coordinator and party 2. Together they place $`x - \pi`$ in the neighbourhood of $`P/2`$, where the lift wraps, and arrange for the honest pad $`\pi_1`$ to settle whether it wraps (Figure 1). Party 2 holds back until party 1's word is in, then fixes its line so that the two words add to $`h + \pi_2 + \lfloor P/2 \rfloor`$ modulo $`q`$, with $`h = (q+1)/2`$. The coordinator passes on the integer

```math
x' = h + \pi_2 + \lfloor P/2 \rfloor, \qquad\text{so that}\qquad x' - \pi = \lfloor P/2 \rfloor + h - \pi_1 .
```

As a residue modulo $`q`$ the delivered sum is the correct one. Over the integers the picture differs: $`x' - \pi`$ is at most $`\lfloor P/2 \rfloor`$ exactly when $`\pi_1 \ge h`$, and otherwise the lift subtracts $`P`$. That subtraction leaves party 3's point off by one, as $`P = 1 \bmod q`$, and the check fails. In other words, a run passes exactly when $`\pi_1`$ lies in the upper half of $`[0, q)`$. A failing run ends with no offset published, and the coordinator drops it and tries again.

A passing run tells the adversary one bit of the pad, after which dealer 1 publishes $`o_1`$, a value that ties the pad to the key. Party 2 has its old share $`s^{(2)}`$ and, being a receiver too, the point $`\phi_1(2)`$. From the offset, $`\phi_1(0) = s + s^{(2)} - o_1`$, and a line is fixed by its values at 0 and 2, so

```math
\phi_1(3) = \frac{3\phi_1(2) - \phi_1(0)}{2} = \kappa - \frac{s}{2}, \qquad \kappa = \frac{3\phi_1(2) - s^{(2)} + o_1}{2} \bmod q ,
```

with $`\kappa`$ computable by the adversary. Party 1's word $`w = \phi_1(3) + \pi_1`$ passed through the coordinator, and from it the adversary also gets $`\bar\pi = w - \kappa = \pi_1 - s/2 \bmod q`$.

The quotient $`s/2`$ is to be read as $`s`$ times the inverse of 2 modulo $`q`$. As the coefficient is small, this value is near 0 for even $`s`$ and near $`q/2`$ for odd $`s`$. Away from the edges of the range, an even $`s`$ puts $`\bar\pi`$ in the upper half, where $`\pi_1`$ is, and an odd $`s`$ puts it in the lower half. In this way the check reveals the parity of $`s`$.<sup>[Lean](../../lean/Obstacles/ReshareLeak/Main.lean)</sup> In the Lean model there is one coefficient, an ideal check and no public key.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/key-leak-wrap-dark.svg">
  <img src="../../figures/key-leak-wrap.svg" width="640" alt="A shifted sum lands next to half of the large prime, so the honest pad decides whether the centred lift wraps. The side of the wrap, read against the value that the adversary computes from the word on the wire, gives the parity of the key coefficient.">
</picture>

**Figure 1.** Attack through the wrap. In the figure, the shifted sum $`x + mq`$ is the word $`x'`$ of the text above.

When one coefficient is shifted, half or so of the runs of a model of the step pass, with each passing run revealing a parity.<sup>[measured](../../code/experiments/reshare-leak/examples/demo.rs)</sup> An approval admits up to 64 runs, and the first run to pass ends the resharing. The adversary responds by shifting several coefficients in each run. If five are shifted, a run passes with probability $`2^{-5}`$ and each pass gives up five parities, and one approval is worth $`5(1 - (1 - 2^{-5})^{64}) \approx 4.3`$ bits in expectation. Starting with six shifted coefficients and shifting fewer as the runs left dwindle raises this to 4.6.<sup>[computed](../../code/calc/obstacles/key-leak.py)</sup> Each refresh, repair or committee change adds to the total leaked.

The wrap attack is a selective-failure attack of the same kind as [Manger's attack, 2001](https://doi.org/10.1007/3-540-44647-8_14) on RSA-OAEP and the attack by [Makriyannis, Yomtov and Galansky, 2023](https://eprint.iacr.org/2023/1234) (Section 2.2) on implementations of two-party ECDSA, in which each failed or valid signature reveals one bit of a share. Modular wrapping also underlies [the wrapped response](../test-opened/wrapped-response.md). Wrapping hides a secret when the value is uniform for a single modulus, and here the presence of two moduli makes it leak.

## Repair: an affine receive step

An honest sum from $`\nu`$ dealers is below $`\nu q`$. In the repaired step, the receiver rejects any delivered sum $`x \ge \nu q`$ before it subtracts the pads, and it computes the output $`(x - \pi) \bmod q`$ from the exact integer. A receive step is called *affine* if it is correct on honest sums and satisfies two conditions.

1. For any values of the secrets, changing the delivered value by $`e`$ changes the result by $`e \bmod q`$.
2. Whether the step refuses depends only on the delivered value and public parameters.

Under these conditions a shifted sum is equivalent to an additive error known to the adversary, and a simulator that holds no secret can compute the outcome of the check.<sup>[Lean](../../lean/Obstacles/ReshareLeak/Main.lean)</sup> A proof that leaves unspecified how residues are transmitted assumes such a step implicitly.

It is easy to overlook the second condition. Moving the range test to after the pads are removed gives a step that still outputs the honest point or refuses, yet the refusal leaks the same bit. Testing both conditions catches this variant. Types can also enforce the conditions. Each value is received, secret or mixed, and a mixed value supports neither a comparison nor a lift, so neither flawed version compiles, apart from the single exit from the types. [The demo](../../code/experiments/reshare-leak) contains the step, the attack, the repair and these tests.

The repaired step has two limitations. Because honest runs send the same bytes before and after the repair, a receiver running the flawed step still leaks and cannot be distinguished from one running the repaired step. In addition, the repaired step reduces a value that contains the pads, and a compiler can implement that reduction as a branch or a division on secret data.

Both conditions have precedents. For simple passively secure protocols, [Genkin et al., 2014](https://eprint.iacr.org/2015/154) demonstrated that an active attack amounts to an input-independent additive error on a wire. Authenticated garbling makes the abort independent of the honest party's input ([Wang, Ranellucci and Katz, 2017](https://eprint.iacr.org/2017/189), Section 3.1). The noninterference test of [Hriţcu et al., 2015](https://arxiv.org/abs/1409.0393) (Sections 2.3 and 2.4) compares what an observer sees of two runs from states that differ only in secrets, and DT-SIM ([Bates and Near, 2024](https://arxiv.org/abs/2403.04991)) uses a statistical test to search MPC code for leaks to passive adversaries.

Changing the modulus can be done safely. Moulin's [share conversion](../test-hidden/moulin-keys.md), for instance, opens the key minus a wide mask over the integers, after which every step is linear.

## A leak through later compromise of identity keys

A second leak arises when a resharing or key generation combines two features that are individually harmless. For identifiable abort, a failed run is opened when the coordinator requests it, meaning that each party reveals its seeds for that run and therefore its points. For crash recovery, a dealer stores its offset on disk and releases it only after every party has given a final consent, that is, a signature on the run under its identity key. A first consent is given before the dealer writes. Security relies on the claim that a party that has opened a run never consents to it. The claim holds for the party's process. For the party's signature, however, it holds only while the identity key remains secret.

A corrupt coordinator asks some non-dealing receivers to open a run while asking the dealers to finish it (Figure 2). If the identity keys of those receivers leak while the dealers still hold their old shares, the coordinator signs the missing consents, the dealers release their offsets, and the entire key is recovered.<sup>[proof](../../proofs/key-leaks.md#3-the-split-run); [measured](../../code/calc/security/attacks-moulin-tracked-resharing.py)</sup> If $`T - 1`$ receivers are corrupt, a single leaked identity key suffices.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/key-leak-split-dark.svg">
  <img src="../../figures/key-leak-split.svg" width="640" alt="One run of a resharing is opened toward some receivers and left waiting at the dealers. An identity key that is stolen later signs the missing consent, and the two halves give the key.">
</picture>

**Figure 2.** The split run, opened toward some receivers and pending at the dealers, is completed with an identity key that is stolen later.

For any rule of the form "a party never does X after Y", one should ask which evidence other parties act on, who could produce that evidence after a later compromise, and which erasure prevents it.

We give three countermeasures. The first, used by [Rime's key generation](../test-split/rime-keys.md), is to open nothing and forgo this method of identifying cheaters.

The second is to make the final consent valid only together with a per-run secret, which the party samples afresh and apart from its seed, commits to in its first message, reveals only with its final consent and erases before any opening, complaint or expiry. This requires a per-run deadline on the party's local clock, a per-approval expiry, identity keys that stay secret while an approval that names them is open or may be given and until its runs have stored their result or ended, fresh draws, erasure that is final, and no cloning of a running process.

The third, under the same premises and without added bytes, is to refuse to open a run once the first consent has been given. With this rule, a leaked key can still sign the final consent of a party that left without storing. Tests that can only be judged by replaying the run are also lost.<sup>[proof](../../proofs/key-leaks.md#3-the-split-run)</sup>

Under the second and the third rule a consent signs a view that binds the approval and the list of first messages, and a party gives its first consent only on a list that holds its own first message at its place. If the view leaves out the approval, two honest parties can sign one view under approvals that give them different places, and the key follows. Neither rule protects the key if an identity key leaks while other parties are still waiting.

## Classes of key loss

The two leaks above are part of a longer list, and most entries on it have to do with resharing, storage and time. [The attack pages](../../security/attacks.md) take rules out of the specifications one at a time, and [a proof file](../../proofs/key-leaks.md#4-three-short-cases) spells out the steps for rows 4, 5 and 7.

| Class | Example from our designs or their variants |
|-|-|
| The outcome of a check depends on a secret | the wrap attack above |
| Consent can be forged later | the split run above |
| A nonce, mask or seed is reused | a forked process and its parent answer two messages on one nonce, which gives $`c - c'`$ times the share |
| A check publishes a secret | if the public rows used to identify cheaters sum to the MAC key $`\Delta`$ times a public value, the coordinator learns each MAC key and [opens rejected responses](../../code/calc/variants/moulin_tracked_inputs_toy.py) |
| A value is accepted unchecked | a party reads its own correction back from the coordinator, and no digest of the replies is compared; the coordinator can then move the acceptance window so that responses failing the test are released |
| An operation runs without approval | the coordinator requests a resharing to one party at threshold 1, whose new share is the key |
| State outlives its epoch, or is cloned or rewritten | an old share left on disk, with $`T - 1`$ shares read before the refresh, gives $`\mathbf{s}_1`$; a writer who cannot read a share stored in the clear under a digest or tag finds it byte by byte from whether the load passes, if a failed load changes nothing |
| Honest implementations disagree, or a guard fails open | differing builds of [majority Moulin](../test-hidden/moulin-majority.md) [reveal](../../proofs/moulin-majority-sketches.md#faults-and-unequal-implementations) up to 32 equations modulo $`q`$ in $`\mathbf{s}_1`$ at each failed resharing, with no cheater; [a fault](../../code/calc/security/generator-lock-faults.py) can disable [Graupel's conditional release](../test-hidden/graupel-lock.md) |
