# Band checks on three offline helpers

Three helpers that are offline during signing can check a band of coefficients that is fixed only after the message arrives, and this page sketches how. The check lets Nunatak by three helpers do without any assumption beyond the standards. The pages it builds on are [three helpers](nunatak-wider.md#nunatak-by-three-helpers), [band opening](band-opening.md) and [the stored value on helpers](stored-value.md).

## Setting

In [Nunatak by three helpers](nunatak-wider.md#nunatak-by-three-helpers), three outside helpers hold the key in three pieces, two at each helper. They produce their material in batches before signing. Because they are offline by the time a message comes in, the message never reaches them. That design assumes that ML-DSA-65's lattice problems are hard.

[Band opening](band-opening.md) drops this assumption. It covers a rejected attempt (a nonce and the one challenge used with it) with masks broad enough that no lattice problem is called for. It takes the masks off only the few coefficients near the bound. Those few coefficients make up the *band*.

The catch is that the masks are opened before any check on them. A false mask in the hands of $`T - 1`$ cheating signers could let out an attempt that the rejection test refused, and so no opened mask may go unchecked. But the band becomes known only after the message, at a time when the helpers are offline. Putting a MAC on each coefficient would do the job, but it would weigh heavily on the helpers. Our approach uses one masked vector instead. It is prepared while the band is still unknown and checks whichever band arises.

## Masked values

Two values enter the rejection test. One is the response $`\psi`$, and the other is the *low part* $`\psi'`$, the second of the values read by the standard's test. Each is opened under a wide additive mask, and a tilde marks what is opened:

$`\tilde\psi = \psi + \nu`$ and $`\tilde\psi' = \psi' + \nu'`$.

A mask is a uniform residue modulo $`q`$ and is held in three pieces. A mask spread uniformly over all residues would pin down no coefficient. That is why the helpers' adder, the joint computation that adds the pieces together, reveals the top five or six bits of each mask. This confines each mask to a known public window.

The two values together have 2,816 coefficients, with a band on each. Between them the two bands never hold more than 152 coefficients, since a signer refuses any band above 70 coefficients on the response or above 82 on the low part. These caps bound the number of masks that a single attempt can open, so that the masks left unopened retain their entropy. They sit well above [the mean band sizes](../../code/calc/variants/stored_value_band_costs.py), roughly 46 and 49 coefficients.

## Checking the band with a vanishing polynomial

The coefficients are indexed $`n = 1, \dots, 2816`$, and $`Z`$ is the polynomial whose roots are the positions in the two bands. The pair of masks is $`\bar\nu = (\nu, \nu')`$. Once an attempt appears to pass, the signers open

$`\mathbf{o}_n = \bar\nu_n + Z(n)\varrho_n`$

with $`\varrho`$ a fresh uniform vector drawn from the batch. Since $`Z(n) = 0`$ on the bands, $`\mathbf{o}_n`$ there coincides with the mask. Off the bands, it is uniformly masked.

Computing a MAC on a complete vector needs only one inner product with a key $`K`$. The trouble is that the tag needed here is $`\langle K, Z\varrho\rangle`$, and $`Z`$ becomes known only after the message. Expanding $`Z`$ gets around this. With $`Z = \sum_iz_iX^i`$ written out, and with $`n^i\varrho`$ the vector whose entry at position $`n`$ is $`\varrho_n`$ times $`n^i`$, the tag becomes

$`\sum_iz_i\langle K, n^i\varrho\rangle`$,

which is a public linear combination of tags that the band does not affect. A band at positions 2 and 5 gives $`Z = X^2 - 7X + 10`$, so the tags for the powers 2, 1 and 0 are weighted by 1, $`-7`$ and 10. Because the degree of $`Z`$ cannot exceed 152, the helpers make 153 tags, one to a power, long before the band is determined. The name we give this construction is the *vanishing mask*.

## Linking the two openings

Consistency is required between the opened response and the opened low part. The low part, for its part, must be tested while the response stays shut. Both requirements are met by one stored value $`\mathbf{V}`$, which is prepared along with the batch.

In addition to the masks, $`\mathbf{V}`$ includes two other terms. In Nunatak the nonce is linear modulo $`q`$ in its residue and in the low bits of its pieces, and the low bits of each piece are known only to that piece's two holders. The *dither* $`U`$ is the sum of those low bits. The rounding of $`\mathbf{w}`$ has a second dither, $`U'`$. The response and the low part satisfy

```math
\tilde\psi' = 2\mathbf{A}\tilde\psi - 16c\mathbf{t} + \mathbf{V}, \qquad \mathbf{V} = \nu' + U' - 2\mathbf{A}(\nu + U) + \text{a public term} \pmod q .
```

The identity does not depend on whether the response wraps. Each signer's share of $`\mathbf{V}`$ is a stream expanded from three short keys. While the low part is under test, the keys have not been opened, and the stream conceals the signer's share of $`2\mathbf{A}\tilde\psi`$. After the keys are opened $`\mathbf{V}`$ is known, and $`\tilde\psi`$ can be solved for from $`\tilde\psi'`$ with five rows of $`\mathbf{A}`$. The helpers reject a key whose matrix has rank less than 5 in an NTT slot, because checking $`\tilde\psi`$ depends on this rank.

The opening of $`\mathbf{V}`$ has to wait until the challenge $`c`$ has been fixed. For the security argument, the coefficients have to fall into the band independently, and a challenge that depended on $`\mathbf{V}`$ would violate this.

## Signing

A *lock* is a message that opens a pad only when the values shown to the signer are correct. Every lock moreover absorbs the errors of the locks before it, with the effect that after one false value no later mask opens. Since a corrupt helper knows some of the lock keys, the tags of the third lock are additionally blinded, and only the first two locks remove those blinds. When the low part is opened first, an attempt has seven steps:

1. On an approved message, three seeds open the high bits, which each signer hashes to $`c`$. A signer takes a batch only on the verdicts of both helpers that evaluate the adder, which cover digests of the masked high bits and of the top bits of each mask, and it tests each such value that it is shown against its digest. The first lock covers the seeds.
2. The low part $`\tilde\psi'`$ opens.
3. The band of the low part opens. Each signer computes the band locally from $`\tilde\psi'`$ and sends its shares of the matching masks under a pad that the first lock opens. This step rejects most attempts.
4. $`\tilde\psi`$ is obtained by opening $`\mathbf{V}`$.
5. A second lock opens the response's band. Steps 5 and 6 take the low part and $`Z`$ from the signer's own record and never from the coordinator. Otherwise this lock could open after a false low part had kept the first lock shut, and a coordinator-chosen $`Z`$ would release the response of a refused attempt.
6. Opening $`\mathbf{o}`$ checks the masks of both bands in one step.
7. With $`\mathbf{o}`$ in hand, each signer runs the test and, only on a pass, sends a third lock, which opens $`\nu`$ and the dither and, with them, the response.

A mask that an attempt leaves unused is available to a later attempt, which is never the case for a nonce.

The alternative schedule opens both values in the same round. As soon as the challenge is fixed, a signer sends its share of $`\tilde\psi`$ along with the three keys of $`\mathbf{V}`$. Fewer rounds and bytes are needed, but each attempt uses up one mask of the response.

## Security

We sketch the argument, which follows [the proof of band opening](../../proofs/band-opening.md#one-oracle-call-an-attempt). An accepted attempt is one pass, on the same nonce, of the standard signing loop (FIPS 204 without modification). The reduction calls its signing oracle at most once in any attempt and draws the masks around the oracle's answer, which it shows only if it fits. Averaged over the public matrix $`\mathbf{A}`$, all other views are statistically close to uniform, since the unopened masks contain more entropy than the commitment.

The argument holds for every fixed hash function $`H`$ and never programs $`H`$. It assumes the unforgeability of the standard signer with $`\mathbf{t}`$ public and a regular matrix for two Fourier sums, both on rung 1, the rung of the standards. The reduction ends at an idealized signer, one that publishes $`\mathbf{t}_0`$ and draws its nonces uniformly. The signatures are distinguishable from a single signer's, as is also true of [band opening](band-opening.md#cost). Beyond that signer, the argument also depends on the engine, key generation and the machinery (ML-KEM, the PRF, links, MACs, hash collisions, repeated fresh values, and random oracles apart from $`H`$, one of which the proof programs). It treats preprocessing as ideal, including its adder for masks of this width, and assumes static corruption and classical queries to the programmed oracle.

## Cost and comparison

The advantage over Nunatak by three helpers lies in the assumption, which moves from ML-DSA-65's lattice problems to the standards only, while the hash stays unprogrammed and the helpers remain offline at signing. In exchange, [by our count](../../code/calc/variants/stored_value_band_costs.py), the helpers send more, and the number of rounds increases. Each signer's traffic stays roughly at the level of the base form.

Some of this overhead comes from the order in which values are opened. The [staged openings](stored-value.md) approach opens the top bits of the low part first, at lower cost. Adopting it here would need a proof for a band selected by a cheater. Giving such a proof is an open problem.

[Frazil for outside signers](../test-hidden/outside-tables.md#costs) is much lighter and also tolerates one corrupt outsider out of three, yet it programs the hash. The design of this page relies only on the standards, leaves the hash unprogrammed, and tolerates a corrupt helper together with $`T - 1`$ corrupt signers while the helpers are offline at signing.

## Limitations

- Every step executes only once, against the record of the signer concerned, and a mask that has been used is never freed for reuse. A second run of step 3 opens every mask of the low part, a second run of step 6 on a different band opens every mask, and reusing a mask exposes rejected responses. Step 5 behaves the same way, and [such openings reveal the key](../../proofs/band-opening.md#what-an-engine-must-do).
- Each key must stay with a single schedule and a single check, since answering one request under both schedules exposes $`\mathbf{s}_1`$.
- The key is held jointly by any two helpers, and equally by $`T`$ signers of one batch. With [unsent bits](nunatak-unsent-bits.md), three online servers that count approvals withstand the same corruptions and rely only on the standards. The helpers' contribution is that they stay offline during signing and never see a message.
- Records and batches are kept in memory only. A restart discards every batch, and none may come back. A cloned signer answers twice, and such repeats give the key.
- The argument is for a single run of key generation. After seeing the seed of the matrix, a corrupt helper can abort the run and so choose among matrices, and every doubling of the number of runs costs one bit, or two on the ML-KEM terms.
- The set of signers is fixed beforehand, every member must respond, and an abort identifies no cheater. Any party on the network path can exhaust the set's masks.

## Related work

[The dealt band](dealt-band.md) is the source of chained locks and of opening two bands one after the other. Masks with opened top bits originate in [cores with the hash left alone](nunatak-plain-cores.md). The dither inside $`\mathbf{V}`$, its short keys and the inversion from five rows are borrowed from [the stored value on helpers](stored-value.md#including-the-low-digit-in-the-stored-value). [Quorus 2.0](../../references.md#quorus-2) proves that rejected attempts are statistically simulatable.

A fresh random multiple of the vanishing polynomial of a set preserves the values on that set and hides all other values. The same device appears in [private matching](../../references.md#vanishing-psi) (Freedman, Nissim and Pinkas, 2004, section 4.1). KZG batch proofs use that polynomial to open a chosen set ([Tomescu et al., 2020](https://eprint.iacr.org/2020/527), section 2.2), while [Ranellucci et al., 2011](https://eprint.iacr.org/2011/324) rely on cover-free families to open a few values of a committed string. In [unaided Moulin](../test-hidden/moulin-steps.md#variants), keyed powers wait for a set chosen later, in that case for a hidden point. In this design, the tags on $`n^i\varrho`$ let a single shared MAC on a vector follow such a set.
