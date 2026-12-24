# Nunatak beyond three parties

Below are two ways to extend the binary addition of [Nunatak](nunatak.md) to groups of more than three parties. Nunatak is cheap, but it is limited to three parties. The structure of its preprocessing does extend to larger groups: one binary addition, performed by an adder that takes neither the key nor the message as input.

- *Nunatak with leaders* has all $`2f + 1`$ parties of a group add $`f + 1`$ numbers; $`f + 1`$ of the parties sign.
- *Nunatak by three helpers* gives the addition for any group to three outside parties, and opening linear values is all the signers do.

The core of both designs, like Nunatak's, draws its security from the lattice problems of ML-DSA's proof, with a reduction to a standard signer and three MLWE terms per attempt. Leaders tolerate $`f`$ corrupt parties, and three helpers tolerate one corrupt helper together with $`T - 1`$ corrupt signers, in both cases with the coordinator and the network. Neither design programs $`H`$, the hash of the signature. Three helpers need one more random oracle, which the proof programs at two hidden seeds of an attempt. The security argument proceeds along the lines of Nunatak's.

## Number of summands

For five parties, two of which may be corrupt, a replicated value consists of ten pieces. Each piece corresponds to a pair of parties that must not know it, and the three parties outside that pair hold it. The straightforward approach makes each piece a summand of the adder, at no cost in extra messages. Yet each piece contributes one step of rounding error and a short mask, and room for all of them must be left in the public test. Ten masks make the test pass so rarely that many attempts are needed for a signature. Leaders are a means of lowering the number of summands.

## Nunatak with leaders

In Nunatak with leaders the pieces are collected into $`f + 1`$ summands. The protocol has $`f`$ *leaders*. The first leader sums all pieces known to it; of the pieces left, the second sums those it knows; and so on. One piece is left over, known to all parties other than the leaders. In the case of 3 of 5, six pieces go into the first leader's sum and three into the second's; the tenth is the piece withheld from both leaders, and the three other parties hold it. Any set of $`f`$ corrupt parties is missing one piece, and to them the summand holding that piece is uniform.

A leader draws one mask for its summand and enters its sum bit by bit: each bit is published with a random bit as its mask, a bit that the leader knows and that all parties hold in shares. The adder must then evaluate $`f`$ AND gates at each bit position, and one AND costs each party one bit.

### Encoding without a range check

A 23-bit string can encode a number larger than $`q`$, and showing that it does not would cost more bits. The design avoids this with an encoding that requires no range check. Interpreted as an integer $`F`$, the string encodes $`F - \lfloor F/2^{10} \rfloor`$. The encoded value is linear in the bits and nondecreasing in $`F`$, with maximum $`2^{23} - 2^{13} = q - 1`$. (In a toy version with four bits and $`q = 13`$, the values of $`F - \lfloor F/4 \rfloor`$ are 0, 1, 2, 3, 3, 4 and so on up to 12.) No string encodes anything but a residue, and its top bits still function as an index.

### Consistency of bits and residues

A leader who cheats could enter bits that do not match its residues. Direct comparison is hard because the bits are defined modulo 2 and the residues modulo $`q`$. One check in the exponent verifies all of them in a batch, and it runs in two steps. In the first, random linear combinations reduce every relation between bits and residues to one integer equation, $`\sum_j w_jx_j = Z`$, where the bits $`x_j`$ are shared and the weights $`w_j`$ are public.

The second step lifts this equation into the exponent. Here $`\omega`$ is a generator of the multiplicative group of $`\mathrm{GF}(2^{256})`$, a field of characteristic two in which bits are native. Because each $`x_j`$ is 0 or 1, $`\omega^{w_jx_j} = 1 + x_j(\omega^{w_j} - 1)`$ is linear in $`x_j`$, and the equation takes the form $`\prod_j\omega^{w_jx_j} = \omega^Z`$. For a false equation to pass, the difference between its two sides must be a multiple of the order of $`\omega`$, and the chance of that is at most $`2^{-189}`$ per call of the hash that draws the weights ([Lemma A2](../../proofs/nunatak-wider.md#a2-one-link-for-all-bits)). The leader's proof to the other parties concerns this one product.

Private edaBits ([Escudero et al., 2020](https://eprint.iacr.org/2020/338)) have the same structure of inputs, a check and an adder, and edaBitE ([Baum and Beckmann, 2026](https://eprint.iacr.org/2026/2473)) has the same check.

### Cost

The cost escalates rapidly with the size of the group. The seeds that a party holds scale in number as $`\binom{N-1}{f}`$, and the $`f + 1`$ masks make the test pass less often. At 3 of 5 a signature needs 6 attempts and 0.1 core-seconds of work from each party. At 9 of 17 it needs 15 attempts and 4.5 core-seconds from each party.<sup>[estimated](../../code/calc/variants/seed_leaders_costs.py)</sup> Such growth makes the method a tool for small groups. The preprocessing leans on the standards alone (ML-KEM, a PRF, collision-resistant hashes and a random oracle other than $`H`$), and no outside party takes part. [Cores with the hash left alone](nunatak-plain-cores.md) match it in this reduction, in machinery on rung 1 and in needing no outside party.

Consider the proved engine with lasting tag keys and $`f + 1`$ fixed signers. There the leaders communicate less than the cores at 3 of 5 and at 4 of 7. At 5 of 9 they communicate less in schedules of fewer than 37 rounds, give or take (33 on circulant codes). For longer schedules at 5 of 9, and at every size from 7 of 13 up, the cores equal them or do better.<sup>[computed](../../code/calc/variants/leaders_rivals_costs.py)</sup>

[Rime](../test-split/rime.md) gets by with $`T`$ parties online. At 3 of 5 it costs less if [the accept bits go first](../../benchmarks/designs/rime-flags.md#bytes-later-t3-n5-f2-set65), which is a weaker notion: an attempt that has been announced is treated as signed. With [share estimates](../test-split/rime-shorter.md), which assume lattice problems at other parameters, it costs less through 4 of 7.<sup>[computed](../../code/calc/rime/options.py)</sup> [Helped Moulin](../test-hidden/moulin-helped.md) finishes in fewer rounds but moves several times as many bytes.

A natural hope is to economise by reusing the low bits of a rounding, bits that a rejected attempt kept hidden. The sum would then have to be opened under a reusable mask, and with binary shares that opening is as expensive as the comparison it avoids. With the hash programmed, a coarse opening is good enough, and [the saving becomes worth making](nunatak-cores.md).

## Nunatak by three helpers

In this variant, three helpers fill the roles of $`D`$, $`E_1`$ and $`E_2`$. As before, they hold the pieces $`A`$, $`B`$ and $`C`$ in pairs. They run the adder, and its results are distributed to the signers as shares. Thanks to seeds, this transfer stays small.

### Distribution by seeds

For every piece, a signer shares a seed with the two helpers that hold it and expands the seed into a pseudorandom stream. A piece of the nonce is then *defined* as the sum, over the signers, of their streams for that piece. Either holder can compute it. Each signer gets its additive share of the nonce, the sum of its own three streams, with nothing sent. A computed value like $`\xi'`$ gets one correction published by the helpers, equal to the value less the sum of the signers' streams for it. Every message from a signer bears a one-time mask of this sort, so no keys are needed among the signers.

### Location of the key

The key can sit in one of two places.

*With the helpers*, it takes the form of Nunatak's three pieces. Each batch is accompanied by newly distributed shares, a signer keeps three seeds, and the threshold $`T`$ is a rule that honest helpers enforce.

*With the signers*, it takes the form of Shamir shares and the helpers hold no piece. This form is a sketch.

### Conditional release for each piece

The coordinator sums the signers' messages and sends the sums back. A false sum could let a rejected attempt slip through. In Nunatak, a signer verifies a tag before it reveals its masks. No signer verifies a tag here. Instead, the design uses *a conditional release for each piece*. The final opening discloses the values that convert $`\psi`$ to $`\mathbf{z}`$, namely the low bits $`\mathbf{u}_J`$ and the mask $`\mathbf{m}_J`$ of every piece $`J`$. Both are seed-derived. A seed $`R`$ is released as $`R + \langle K, x - x' \rangle`$, with $`x`$ the value actually opened and $`x'`$ the value reported to the signers, and all of $`K`$ is known only to the two holders of piece $`J`$. If the values are correct, the second term is zero. After a false report, a uniform mask still hides the seed. One more term, computed on a hash of each signer's view, cancels only when all honest signers were given the same values.

Every piece requires a release, since a corrupt helper holds two of the pieces and knows their keys. Yet the attacker does not have the third piece, both of whose holders are honest. The release on that piece is sound, while the other two guard seeds the attacker knows already. [The accept labels of tracked Moulin](../test-hidden/moulin-tracked.md) build a MAC error into a release by the same method. [Openings in stages](stored-value.md) lower the signer's byte count in exchange for extra rounds.

### Verdict on a batch

The *verdict* of a helper is its conclusion that every proof in the batch passed. Although the signers have no role in this check, they must learn its verdict unless the tags wait for it. Suppose they never learn it and the helpers' tags on the prepared values are sent before the check ends. A cheater can then input a shifted value. The check fails among the helpers, yet the signers release rejected attempts under valid tags.<sup>[measured](../../code/calc/variants/three_helpers_toy.py)</sup> This design adopts both rules. The two helpers that perform the check send their tags only after finishing it. Every signer puts a fresh random value of its own into the batch identifier. It acts on a batch only on the strength of MACs that those two helpers send once their check is over, each under a key that no other helper holds.

### Comparison with three signing servers

The drawback of this design is the trust it needs. Two of the three helpers obtain the key, immediately if the helpers keep it and after one signature if the signers do. With the same trust assumption, a simpler alternative exists. Three servers hold the key, run Nunatak and sign on $`T`$ signed approvals. The helpers beat that alternative in two ways. They never see the message, and they need not be online at signing. In four ways they do worse:

- $`T`$ corrupt signers can read the key.
- The approvers are named in no signed record.
- Every named signer has to be online at the same time.
- Each signer sends many times more bytes.

### One dealer

*Nunatak by one dealer* keeps just one helper. It holds one summand, and the signers hold the other, which comes from a key of their group. For security, the dealer must collude with no signer, and [the protocol](../../proofs/nunatak-wider.md#b2-one-dealer) is given only as a sketch. Each term that a signer adds to a sum must carry a pad from the signers' pair keys and, before the message arrives, a second pad from the group's key. If the pad from the signers' pair keys were missing, cheating signers would read the key, and if the pad from the group's key were missing, the dealer would. Each sum must carry a tag under the group's key too, or a dealer in control of the network releases rejected attempts. Trilithium has a helper like this for two signers. By contrast, [unaided Moulin](../test-hidden/moulin-unaided.md) dispenses with a helper but is considerably more expensive.

## Limitations

- In each batch a response from all preparers is mandatory, and with leaders at $`N = 2f + 1`$ [a resharing](../../proofs/nunatak-wider.md#a4-parameters-and-variants) needs all $`2f + 1`$ old parties and so cannot replace a lost preparer. The signer set is fixed in advance. An abort does not say who caused it.
- Long-lived seeds rebuild old nonces, even after a restart. A signer therefore takes part in a batch that names a nonce for reuse only if that nonce is in its memory, marked free (neither spent nor dropped). A cloned signer still holds the nonce as free. It then answers two challenges with one nonce, and beside $`T - 1`$ corrupt signers this reveals the key, [with leaders](../../proofs/leaders-joined.md#2-the-theorem) at $`T = f + 1`$ and [with three helpers](../../proofs/nunatak-helpers.md#5-limits-and-attacks).
- The argument is restricted to static corruption and classical adversaries. Guessing the corrupt set gives adaptive corruption at a loss that grows with the group, [8 bits for leaders at 5 of 9](../../proofs/nunatak-wider.md#a3-signing).
- [Nunatak's repair and refresh](../../proofs/nunatak-refresh.md) replace a helper, and when they have run, all signers register new seeds. The procedure is a sketch. If the helpers keep the key, the key does not outlast the loss of two of them.

## Credit

The release used for each piece is that of the second SPDZ paper ([Damgård et al., 2013](https://eprint.iacr.org/2012/642), section 5.1, Figure 10), where the parties compute shares of a MAC error and test it for zero without opening the key. [Gertner et al., 1998](../../references.md#cds) also contains a release where a secret is learnt only if a condition holds. We cite it in Aiello, Ishai and Reingold's restatement (section 2.3, and section 3.1 for equality). The proofs credit further work: [leaders and one dealer](../../proofs/nunatak-wider.md#credit) for summands, adder and dealer, [three helpers](../../proofs/nunatak-helpers.md#7-credit) for helpers and releases, and [the engine on seeds](../../proofs/seed-engine.md#credit) for the check in the exponent.

## Proofs and related pages

[Leaders](../../proofs/nunatak-wider.md) · [the form with the hash programmed](nunatak-cores.md) · [three helpers](../../proofs/nunatak-helpers.md) · [robust forms](../test-hidden/robust-packed.md)
