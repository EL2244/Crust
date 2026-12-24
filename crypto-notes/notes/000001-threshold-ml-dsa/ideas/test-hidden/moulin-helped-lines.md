# Helped Moulin on lines

A combination of two changes to majority Moulin is sketched on this page: [signs on lines](signs-on-lines.md), which reworks how a batch of nonces is generated, and [helped Moulin](moulin-helped.md), which reworks what happens after the batch. For background, see those two pages.

## Setting

Of $`N`$ parties, $`T`$ sign. At most $`f`$ parties are statically corrupt, and because $`f \le T - 1`$, it may be that only one signer is honest. Over all $`N`$ parties the honest ones are nonetheless a majority, since $`2f + 1 \le N`$. No trust is placed in the coordinator. At 13 of 25, say, $`f = 12`$ and $`2f + 1 = 25`$, and the majority needs every party.

The setting is helped Moulin's committee model, in which many parties prepare nonces for later use and a small group signs. The output is a standard ML-DSA-65 signature that FIPS 204 verifies with no modification to the verifier.

## Combining the two changes

Moulin produces its nonces in *batches*, made from random signs. Helped Moulin sticks with the original form, *fresh signs*, in which each sign is used once.

With signs on lines, each sign is reused along a line of entries in the batch. A batch generated this way is named a *block*. The 240 attempts in it share their signs, an *attempt* being one nonce used with one challenge.

The two changes largely touch different stages. Signs on lines alters how the batch is generated, and thereby the window that the test uses. Most of what Helped Moulin alters happens after the batch. This division means the two can be combined with a task of their own and no sealed layer, subject to rules on the tasks that a party admits, on the degree of the sharing and on the test's window (see [the join](#joining-the-proofs) below). When they are combined, all preparing parties help build one large block. That block backs many signatures, and each of these needs a good deal fewer bytes than a signature on fresh signs. With 13 of 25, a later signature costs the busiest party 509 kB, down from 1,370 kB. A helper puts 70 MB into a block, the block is good for about 137 signatures, and it comes out ahead from the 52nd signature onward. At 9 of 25, with packed batches of 1,200 attempts, which the argument below does not cover, a later signature costs 193 kB in place of 379 kB.<sup>[computed](../../code/calc/variants/helped_lines.py)</sup>

## The dither in the wide profile

Lines save the most in their *wide profile*, which uses a sign for 35 entries, one in each direction. The *dither*, the random term added when the batch is rounded, must be wider in this profile.

If the dither came from the signers, then in the case where every signer but one is corrupt, an honest signer would in effect have to provide all of it single-handedly, and signatures would need more attempts.

Helped Moulin, in contrast, adds no dither after the batch. The batch is prepared by at least $`\max(T, 2f + 1)`$ parties, and $`2f + 1`$ of them round it and add the dither in its third round. With at least $`f + 1`$ of these honest, the variance is shared among them, as in majority Moulin.

## Joining the proofs

Before the key enters, a block amounts to majority Moulin on lines, run among the preparing parties. It outputs what any batch outputs, and also the MAC keys and one-time masks that helped Moulin deals to the signers.

After that point, helped Moulin runs with no modifications. The helpers leave their deposit as they do in helped Moulin, and the $`T`$ named signers follow with four rounds of signing under [the helpers' cover](moulin-helped.md#online-signing-in-four-rounds), a mask made from MACs that is zero on a true pass and uniform otherwise. The deposit and the simulator of those rounds are both independent of how the nonce was generated. So the argument for [signs on lines](signs-on-lines.md) and [the proof for helped Moulin](../../proofs/moulin-majority.md#8-the-variants) should join at the outputs of the batch, for static corruption and classical queries. This join is a sketch, and so is its first half: [the proofs on lines](../../proofs/signs-on-lines.md) cover the nonce and the signing layer, and not the batch that prepares a block, whose sizes also lie above those for which majority Moulin bounds the error of its check.

A block repays its cost only over many signatures. For that reason a new signer set begins with a small batch of fresh signs. The coordinator also returns to fresh signs after a failed set, and stays on them, without cutting the set, while the chosen set is larger than the parties accept for a block. A key ends up signing with both kinds of nonce, for at most $`2^{60}`$ attempts of each, and both kinds enter the count: their losses compose, so that a core advantage of $`2^{-128}`$ becomes about $`2^{-126.6}`$. After an honest party has opened its piece of the coin for the public signs, a block is counted as 240 attempts, whether or not they are used. One MAC key serves a whole block, so false values in the four rounds add $`2^{-167.7}`$ per block, or $`2^{-115.6}`$ at $`2^{60}`$ attempts, over ideal channels.<sup>[computed](../../code/calc/variants/helped_lines.py)</sup>

The join depends chiefly on one rule. In majority Moulin most signers are honest, and that is why it shares at the lower degree $`\lfloor (T-1)/2 \rfloor`$. This setting allows a corrupt majority among the signers, and a dishonest coordinator could ask for a batch at that degree. A party must refuse such a request, and it reads $`f`$ and $`T`$ from its stored share, never from a request, since a false $`f`$ gives the key and a false $`T`$ a forgery. With that degree at 6 in the 13-of-25 example, the 12 corrupt parties could read the mask under which the key is loaded, and through it the key. A party must also read the test's window from the batch in use, given that blocks and batches on fresh signs have different windows. Each party takes this form, with the profile of 35 directions and the largest set on which it runs a block, from its operator and never from the coordinator. The task of a block carries a name of its own and the profile, which fixes the window, the thresholds and the dither, and the identifier of the run binds both. A party admits a block only under this name, on a stored share of helped Moulin, with this profile and 240 attempts, and on sets that pass [the tests of helped Moulin](../../specs/moulin-helped.md#1-sets): at least $`\max(T, 2f + 1)`$ parties, with exactly $`T`$ distinct signers among them. It refuses every task of majority Moulin, on lines or not, and every packed task.

## Limitations

- **Lines run without a sealed layer.** In helped Moulin on fresh signs, a *sealed layer* shields a party that is cloned or reset. The combination goes without one in every run of the key, key generation, resharing and batches on fresh signs included, for lack of a theorem that covers such a layer around a block, and a party refuses a task that asks for a sealed layer. This departs from [the specification of lines](../../specs/signs-on-lines.md#8-the-batch), in which a party serves a block only under the layer. If an honest share holder, helpers included, is cloned or reset even once, or repeats a seed even once, its share becomes known. These exposures accumulate: at 13 of 25, 12 corrupt parties need only one exposure to learn the key, and 13 exposures give it to the coordinator with no corrupt party. The claim does not extend to a key generated with such a layer.
- **At $`N = 2f + 1`$, as at 13 of 25, each block needs all parties.** With one party absent, no new block can be made. A party that keeps deviating can stop all signing, and no identifiable abort singles it out.
- **A block belongs to one signer set.** A deviation, a restart or a lost signer can waste it. One false term in a deposit spoils all four-round phases of a block, so the coordinator counts all attempts since the last signature and ends the block at 32, a count that an honest block reaches with chance about $`2^{-32}`$. It is as secret as a share of the key, at a helper too, and is kept in memory only: a block read back from a store gives the key.
- When one key has several committees, their operators must configure this form identically, and nothing in the protocol checks that they have.
- The sketch does not cover packed batches, the strong form, quantum queries or adaptive corruption.

Relative to helped Moulin on fresh signs, each signature involves fewer bytes once a block is built. In return the combination sacrifices the sealed layer and some availability, and each preparing party must first build a large block.

## Related designs

For small groups, signing is lighter in [Rime](../test-split/rime.md) and [Nunatak on cores](../test-opened/nunatak-cores.md). Under the same assumptions, [Frazil, in its form for when few signers stay online](frazil.md#signing-with-f--1-signers), has less traffic: with seeds, which add minutes of computation, and with pair keys, for a dealt key with no spare party. [Moulin in blocks](block-sessions.md) brings lines to unaided Moulin, with no helpers. It tolerates 16 corrupt parties at 17 of 25, but leans on ring-LWE, a studied problem that ML-DSA does not assume (rung 4a on [the assumption ladder](../ground/assumptions.md)).

The committee model, where many parties prepare and few sign, is the model of [TALUS](../../references.md#talus). [Signs on lines](signs-on-lines.md) and [helped Moulin](moulin-helped.md) credit the other sources.
