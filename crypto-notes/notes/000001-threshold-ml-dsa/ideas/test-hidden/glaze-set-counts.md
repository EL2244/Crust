# Glaze with a count for each signer set

We change [Glaze](glaze.md), built on [the key on small groups](glaze-group-keys.md), so that any 17 of 25 parties can sign with rests close to those of a fixed signer set. The downside is a key that ends.

In Glaze, the response of each signer hides a short vector, the signer's *rest*, beneath that signer's nonce. A signature needs a number of attempts exponential in the length of the rest. A rest can be short when the signers are always the same set. Letting any 17 of 25 sign forces a longer rest, and just a few signer sets drive that growth. This variant limits each signer set to a counted number of signatures. Those few sets may then switch to a test that hides less of the key, and the rest shrinks to about its length for a fixed set.

## Partial cancellation in rare signer sets

The key on small groups gives each small group of parties a noisy copy of the key, and a signer's rest is a weighted sum over the copies it holds.

The analysis takes the worst case, in which 16 of the 25 parties are statically corrupt and the coordinator is untrusted. Of the seventeen parties that sign, $`t`$ are honest, and $`t`$ can be any number from 1 through 9. No signer knows $`t`$, so a weight depends only on the size of a group and on how many of its members sign. Weighted this way, each honest rest carries a fraction $`p(t)`$ of the key that varies with $`t`$, and the honest rests carry $`t\,p(t)`$ of it in total.

The *shift* is the product of the challenge and the key, and the response must hide it. The joint test cancels precisely the portion $`t\,p(t)`$ of the shift that the honest rests carry. For a long-term key, none of the shift may be left uncancelled:

```math
t\,p(t) = 1 \quad\text{for every } t \text{ from 1 to 9.}
```

To meet it for all nine values, copies are needed for groups as large as nine parties, and each additional group size adds to the length of the rest.

Unless $`t\,p(t)`$ equals 1, a signature centres on $`1 - t\,p(t)`$ times the shift, with only the $`t`$ honest nonces to blur it. For the coalition such a signature is a noisy measurement of the key. The measurement's *precision*, the reciprocal of its variance, is

```math
\frac{(1 - t\,p(t))^2}{t}
```

taking as unit a measurement of the full shift through one nonce. A larger leftover shift raises the precision, and a larger number of honest nonces lowers it. Precisions of separate measurements add, as they do for repeated measurements. As in [Rime under two counts](../test-split/rime-capped.md#testing-part-of-the-shift), the proof has a *budget*: a fixed total precision, the most it can leak. The noisy copies take from this budget, because the proof discloses the difference between each copy and the key, and that is deducted from the same total.

When one count covers the key, the coalition directs the budget to the most precise measurements, which come from sets with one or two honest signers. Separate counts for the signer sets prevent this, because those sets are rare. Among the $`\binom{25}{17}`$ = 1,081,575 sets, the number with $`t`$ honest signers is $`\binom{9}{t}\binom{16}{17 - t}`$. One honest signer occurs in just 9 of them, two in 576, and five, six or seven in 82%.

In view of this, copies are kept for groups of one, two and three parties only. Apart from the signer, these groups name zero, one or two parties, so $`p`$ is a polynomial in $`t`$ of degree two. We choose it so that $`t\,p(t)`$ is about 1 where sets are plentiful and strays from 1 only in the rare sets, each of which is restricted to its counted number of signatures.

## Counting by pools

Glaze prepares its coins in *pools*, each of 16,400 or so attempts and each the work of one engine session for one set. This makes the pool the natural unit of count for a set. A set that has exhausted its pool is *spent*, and it will not sign again. The protocol gets three new rules.

1. *Mark.* A party allots one pool to each set, and before doing so writes a mark for that set to its local disk.
2. *Ledger.* How precise a measurement is depends on its challenge $`c`$. At a root $`\zeta`$ of $`X^{256} + 1`$ the precision is proportional to $`\lvert c(\zeta)\rvert^2`$. Within a pool the party adds up these values root by root over the challenges it has answered. It adds the values of a challenge before it answers, and answers only if every sum stays within a bound. That puts a ceiling on what the signatures from one pool can reveal.
3. *Lanes.* A pool's attempts are grouped in blocks, each assigned to one of two lanes. When a party binds a block to a message it abandons its unanswered block on that lane, and in this way a pool never has more than two blocks awaiting answers. No two steps of a pool run concurrently.

The proof draws the answers to all measurements from yet another noisy copy of the key. Any block still waiting for an answer has a *slot*, a portion of that copy's precision set aside for that block. The ledger puts a bound on the precision used by answered blocks and the lanes put one on how many slots are open, while the mark allows each set one pool, so the three rules together bound what is asked of the copy. The copy then goes into the reduction to MLWE with the other copies.

Two moments are available for writing the mark.

- *Early*, between the engine making the pool's coins and the pool's public toss. Writing the mark here also limits the attempts that the proof must cover to about $`2^{20}`$ sets of $`2^{14}`$ attempts, a total of $`2^{34}`$. Glaze's level, by comparison, is set for $`2^{72}`$. In this form the joint test may pass more often, and signers send fewer bytes.
- *Late*, at the moment a party first binds a block to an approved message. Signers send more, but a set is not spent by a request for a pool alone.

Sets of 23 or more need no count. If 16 parties are corrupt, such a set has at least seven honest signers, so $`t`$ has at most three possible values, and a different weighting of the same copies makes $`t\,p(t) = 1`$ hold exactly. No party serves sets of 18 to 22. A party must also refuse a set that is one party short or includes a party twice, because under the weights for 17 two responses on such sets [determine the key](../../proofs/glaze-set-counts.md#5-what-dropped-rules-give-away-and-limits), and most rests of a short set pass the key check.

## Cost

Any 17 of 25 parties can sign with rests similar to those of a fixed set. These rests are far shorter than under Glaze's usual key on replicated pieces. [The proof](../../proofs/glaze-set-counts.md#4-the-theorem) gives checked parameter sets for sets of 17; those for sets of 23 or more are open. In comparison with [Glaze](glaze.md), the design forgoes the most important property, a long-term key. Each set signs a bounded number of times, and that puts the design in the class of [keys that end](../walls/leaks-and-counts.md), designs in which a key's signatures are bounded in number. The opposite case is FROST's long-term key, with signers that keep no counts.

## Limits

Security hinges on the marks. Each party sets them to zero once, in the act that stores the key, and they are never rolled back. A rollback makes every count usable again, and without counts a coalition learns the key from signatures of many sets. It follows that each party's record must come through every crash, copy and restore of its machine intact. A party restored from a backup, or one that has lost its disk, no longer serves sets of 17. A machine restored to a time before it stored the key can be walked through the recorded messages to the same key with marks at zero, and no mark on its disk prevents this.

Outages eat into the key. On a restart the pool is lost, and once its mark is written the set is spent. A cheater in the set can also spend it. So can the coordinator, by way of one approved message at one member or, in the early form, one approved request for a pool. A set pays for all of its pool up front. This means a set that signs only a few times pays more per signature than the mean, even with a small pool, and is then spent. The limits of [the key on small groups](glaze-group-keys.md#limitations) remain in force, one party's ability to veto key generation among them.

## Application to local tests

In [Rime under two counts for any set](../test-split/rime-capped-any.md) each signer tests its own piece, with proofs from hashes alone, but large groups are out of its reach. There each honest signer's part should be exactly $`1/t`$ of the key, and $`p(t)`$ is the part that it carries. With per-set counts and pair keys (copies held by pairs of parties), [the same bound on the leak](../../proofs/glaze-set-counts.md#2-what-a-release-shows) applies, and the idea is that Rime comes close to a fixed set if each set signs rarely enough.

With only a total count, a smaller improvement is still possible. A measurement with $`t`$ honest signers has precision $`t\,(1/t - p(t))^2`$ and uses one count at each of those $`t`$ signers. Hence each count costs $`(1/t - p(t))^2`$ regardless of $`t`$, and $`p(t)`$ may differ from $`1/t`$ by a fixed margin on either side. [Lemma 2 of the proof](../../proofs/glaze-set-counts.md#2-what-a-release-shows) bounds the leak in this case, and carrying it into Rime's proof is open.

## Credit

Partial tests, ledgers and slots come from [Rime under two counts](../test-split/rime-capped.md#credit). The hash-based scheme of [Kelsey, Lang and Lucks](../../references.md#kll22) keeps a counter at each party for every coalition it belongs to. Privacy accounting maintains a budget similarly, per [individual](../../references.md#privacy-filter) or per [block under queries on overlapping sets](https://arxiv.org/abs/1909.01502).
