# Glaze, joined and counted

Two ways of lowering the cost of [Glaze](glaze.md), [the joined form](glaze-joined.md) and [a count for each signer set](glaze-set-counts.md), are used together here, with the key shared as in [a key on small groups](glaze-group-keys.md). We name the combination the *counted form*. Its cost is below that of the joined form, but its key can sign only a bounded number of times. The three pages linked above are prerequisites.

Each Glaze signer draws its own nonce, and whether the group's response may be released is decided by one joint rejection test. For that test, every signer supplies a *score* (a value computed from the nonce it drew) and proves the score well formed.

## Components

This page involves two forms of Glaze. In the *unjoined form*, MACs protect the links. The joined form makes the proof of a score shorter and the nonces wider.

The other two components were built for the unjoined form.

- In a key on small groups, the key is Shamir-shared. A signer answers with its share, masked by values drawn from *pair keys*; a pair key is held in common by two parties.
- In a count for each signer set, any set of exactly $`T`$ signers may sign only a bounded number of times. This shortens the vector a nonce has to hide. Instead of one seed for each of the 735,471 sets that contain a given party at 17 of 25, a few hundred shared seeds suffice. At $`N = 25`$, sharing seeds by pairs leaves a party with 24 of them, and sharing them by triples leaves it with 276.

The counted form is the joined form with the key on small groups and the count applied to it. It uses the same signing messages as the joined form.

## The count

A signer set prepares its attempts in advance, collected as a *pool*. A pool is split into many *blocks* of attempts, and each block comes with its commitments. When the commitments are in, the set tosses a joint coin for the pool. For this, each party reveals a secret, and the rejection test uses the coin that the secrets determine together. Signing happens later, when a block is *bound* to a message. Binding commits the block's attempts to signing that message.

The count gives each set of 17 among 25 exactly one pool, and after that pool is spent the set cannot sign again. During a pool's use, each party records it in a ledger held in memory, and the ledger stops the pool at its limit.

So that this holds across restarts, each party stores a *mark* on disk. The mark is a bit for each set the party belongs to, $`\binom{24}{16} = 735{,}471`$ bits altogether, or about 92 kB. Each party writes the bit before replying. No party logs every signature, and the parties do not have to agree on a total.

The key specifies when the mark is written, and there are two choices:

- an *early mark* goes to disk just before the party reveals its secret for the pool's coin;
- a *late mark* goes to disk when the party first binds a block to a message.

What an attacker observes is different in the two cases. With an early mark, no pool's coin is seen before its set is marked. This keeps the total number of attempts small and lets the constants be relaxed further, as explained below. With a late mark, the coordinator sees a coin before it spends a set, and it can pick among many tossed pools.

## Adapting the components to the joined form

In the joined form, the key on small groups and the count call for changes in four places: the modulus of the shares, the order of answers, the coin, and the placement of marks.

Shares get a new modulus. Responses in the joined form are sent modulo the prime $`2^{20} - 3`$, a modulus large enough to hold a response that leads to a valid signature. The key is accordingly shared modulo this prime, which here replaces ML-DSA's $`q`$, and the points of a deal or of key generation are drawn below it. Shares appear in no other step of signing.

There is also the order of answers. The proof has to answer signing requests while not holding the key. When a count is in force, signatures are each a noisy view of the key, and the proof answers them all from one noisy copy. Within that copy, a block awaiting answers takes up a *slot*, and there is a fixed number of *lanes*, which caps how many blocks may wait at the same time.

For that cap to hold, no honest signer may answer on a waiting block until all the other honest signers have bound it. In the unjoined form this order comes from a rule about foreign scores. If an honest signer answers alongside a score that its honest owner never sent, the proof stops, and a score goes out only after binding. The joined form has no rule of that sort. It does, however, have one-time pads. A signer tests the opened pads of all the others before proving its score, and a pad is opened only when its owner binds the block. In this way the same order is enforced.

As for the coin, the joined proof swaps the fair joint coin for a biased one, block by block, as soon as a pool's commitments are in. No key is read in this step. Slots are opened later, when a block is bound to a message, which keeps the two steps from interacting.

Finally, the marks are placed differently. The coin toss now happens inside the MPC session that Glaze runs for preprocessing, and the early mark follows it into that session.

## Parameters under a count

Glaze's constants are sized for $`2^{72}`$ prepared attempts and $`2^{64}`$ signatures. With a count, the number of signatures shrinks a great deal, and with an early mark so does the number of attempts.

The bound on signatures bears on the exponential variable. The rejection test calls for an exponentially distributed value, and Glaze reads it from [a comb of points](glaze.md#sampling-the-exponential-variable), a set of evenly spaced values. Hidden noise inside the honest score smooths the comb into an almost continuous density. The error that remains, the *ripple*, is charged to the proof once per signature, and a very small term is charged per attempt. If signatures are few, a larger ripple can be tolerated, and a coarser comb or less hidden noise is then enough. This is true for an early mark and a late one alike.

The bound on attempts governs the other constants. With an early mark, at 17 of 25 there are about $`2^{20}`$ sets with [about 2<sup>13</sup> attempts](../../proofs/glaze-counted.md#6-the-rows) in each, which makes about $`2^{33}`$ attempts altogether. The level of the test, the length of the chain of bits from which the exponential variable is built, and the slack granted to a score are all set for that number. The preprocessing terms and the errors per hash call do not change. With a late mark the coordinator can choose among tossed pools. On that account these constants stay at $`2^{72}`$, and fewer signatures can come from one pool.

## Security

[The argument](../../proofs/glaze-counted.md#5-counts-conditions-on-a-row-and-the-theorem) reduces, as for the key on small groups, to MLWE with continuous errors (MLWE at a distribution that the standard does not use, rung 3 of [the ladder of assumptions](../ground/assumptions.md)) and to SelfTargetMSIS, the problem underlying the security proof of ML-DSA. The mechanism that computes the signature, score proofs and preprocessing among its parts, depends on the same assumptions as Glaze's (rung 4a). The argument treats the deal's ciphertexts, links, signatures and keyed tags as ideal, with no term for them in the bound, and it takes hosts that keep the duties on marks, uniform bytes, and exact draws or programs that meet stated bounds. Its constants are computed, and one share, that of admissible challenges, is measured. There are [parameter sets](../../proofs/glaze-counted.md#6-the-rows) for 13 of 19 and for 17 of 25. They target the stock ML-DSA-65 verifier and assume exactly $`T`$ parties signing, as many as $`T - 1`$ parties under static corruption, and a coordinator that is not trusted. On [ML-DSA-87's verifier](glaze-87.md) the design runs too, with a narrower key that reaches ML-DSA-65's level and falls short of category 5.

## Cost and comparison with Glaze

With ML-DSA-65's verifier, the count does away with most of what the joined form sends when there is no count. Proofs that a signer receives account for most of the traffic that is left. A good fit for the early-mark form, which prepares few attempts, would be [a tossed proof](glaze-tossed-proof.md), with errors incurred once for every prepared attempt. There is no joined version of such a proof.

The argument concerns a dealt key, and its extension to key generation in five rounds is [a sketch](../../proofs/glaze-counted.md#5-counts-conditions-on-a-row-and-the-theorem). That key signs a bounded number of times, and the marks must outlast every restart. In [Glaze](glaze.md) the key is long-term, key generation without a dealer falls within the proof, and sets need no marks. While its pools last, the counted form sends fewer bytes, at the expense of the key's lifetime and of independence from a dealer.

## Limitations

- Marks are never allowed to roll back. After a restore from backup, a copied store or a lost disk, a party must stop signing. No step detects marks restored from a copy, and they give a set [a second pool](../../proofs/glaze-counted.md#7-what-dropped-rules-give-away-and-what-a-caller-must-keep). In the absence of marks, a coalition learns the key from signatures by many sets.
- There is no way to renew a spent set, and a restart loses the set's pool. The coordinator, or a cheater within the set, can exhaust the pool irreversibly, either across successive blocks or in a single stroke under an early mark. Any deviation makes the group abort, but the abort does not say who deviated. No message is needed to spend under an early mark, so callers must approve each request for a pool. A small share of honest preprocessing sessions fail after the early mark too, and each such failure spends the set.
- A set must have exactly $`T`$ signers to be served, and each party tests this size. The key check does not replace the test, since the rest of a set one member short [often passes it here](../../proofs/glaze-counted.md#7-what-dropped-rules-give-away-and-what-a-caller-must-keep), and the signatures of such sets reveal the key. From eighteen remaining parties come eighteen sets of 17, each with its own pool. A pool is sent in advance, so a set that uses little of it pays more for each signature.
- Masks must not fail at any time. As [for the key on small groups](glaze-group-keys.md#limitations), one pair key that leaks, combined with the stored state of $`T - 1`$ parties, uncovers the key after a handful of responses drawn from three sets.
- A host (the machine with one store, with all parties and processes that use it) must take each public key from exactly one deal or run of key generation, for all its parties, as [in Glaze](../../specs/glaze.md#11-what-the-caller-must-ensure). Without that, an approval meant for a false deal signs under the true one.
- Key generation can leave one party holding a veto. The fix applied [for the key on small groups](glaze-group-keys.md#limitations) depends on shares modulo $`q`$, but the shares here are modulo $`2^{20} - 3`$.
- This form inherits the limitations of [the joined form](glaze-joined.md#limits) and of [the key on small groups](glaze-group-keys.md#limitations): the dealer is trusted, nonces must stay secret, processes must not be copied, weak bytes are handled by no lemma, a lost store is beyond repair, and the check across all sets is lengthy.
- The argument handles static, classical adversaries and a dealt key. The design identifies no cheaters, and the argument leaves strong unforgeability aside.
