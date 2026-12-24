# Outside helpers on cores

In the threshold signer for ML-DSA-65 presented here, helpers without any share of the key prepare the randomness of each signature in binary. Any $`T`$ of $`N`$ signers then produce a signature that an off-the-shelf FIPS 204 verifier accepts, and the security proof works without programming the hash. [Helped Gyre](gyre-helped.md) is the starting point for the design and should be read first.

## Setting and related designs

A group signing for an unmodified FIPS 204 verifier must decide, attempt by attempt (an attempt being one nonce used with one challenge), whether the response may be released. When it may not, the group must disclose nothing. A large part of the work behind this decision can happen before the message arrives, in a batch, a joint run that prepares material for several signatures. Who runs the batch, and how, sets the trust assumption and the cost.

Three prior designs are relevant:

- **The stored value on helpers** uses three helpers to prepare for the signers and is secure against one corrupt helper.
- **[Helped Gyre](gyre-helped.md)** copes with many corrupt helpers, but its helpers compute on bits modulo $`q`$, at high cost.
- **Binary batches** ([helped Gyre on adders](gyre-helped-adders.md) and [cores with the hash left alone](nunatak-plain-cores.md)) do the preparation in binary at a fraction of that cost. The security argument is a sketch for the adders and a proof for cores, and both involve the signers in the preparation.

Outside helpers on cores keeps the binary batch but hands it to a committee of helpers, set apart from the signers, and the batch reads no key. The signers are online twice for each batch, to reserve its items and to take them, and they complete each signature.

The batch outputs preprocessed digit values, which are the "cores" in the name. A preprocessed digit value is a random value with its rounding summed in binary once, during the batch, keeping this addition out of signing. Blocks are the unit of work. An unopened block, one whose value is still hidden, can be reused.

## Parties and shares

Of the $`M`$ helpers, at most $`h`$ are corrupt, and $`h \lt M/2`$ (working in $`\mathrm{GF}(32)`$ limits the helpers to 31, or to 27 when five wires are packed). The signing set, any $`T`$ of $`N`$, is named before each batch, and the items of the batch serve this set only.

In the binary designs above, the masks that hide the secret values sat with the signers. Here a public rule gives each nonce a set of $`h + 1`$ helpers, and each of them holds a short mask of its own. With at most $`h`$ corruptions, one of these masks stays hidden.

The signers hold shares of a stored value, a vector of masks that maps the response to its low part. Each sends the top bits of its share of that low part.

## Signing

At the end of a batch, the $`h + 1`$ helpers deliver their Shamir points and their masks to the coordinator. Each item travels encrypted under keys the helpers share with the signers, and no two kinds of item use the same kind of key:

- the nonce, under streams derived from shared keys;
- the stored value, under a subkey for each signer;
- the high bits $`\mathbf{w}_1`$ and the masks, under short seeds.

A signer then works through a fixed order of steps:

1. On an approved message it opens the seeds of the high bits, and no others. Told $`\mathbf{w}_1`$, it fixes the challenge, once.
2. Going block by block, it sends the top bits of the low part, with each block marked as spent before it is sent.
3. It marks every item of the attempt as spent, the nonce and all blocks included.
4. Only then does it send its subkeys and the remaining bits.
5. Told the response and the low part, it closes the attempt and runs the tests. If they pass, it releases the seeds of the masks under locks, which are MACs that open them only on true values.

The order protects the key. Without the mark on the nonce, one nonce answers two challenges and the key follows. Without the marks on blocks, $`\mathbf{s}_2`$ follows. Locks sent before step 3 show cheaters linear equations in the key ([the attacks](../../proofs/stored-value-cores.md#6-rules-and-what-breaks-without-them)).

## Additional protocol rules

**A second MAC key.** The stored value on helpers uses three helpers, and every seed of $`\mathbf{w}_1`$ has an honest holder, which is why a MAC on the seeds there also authenticates $`\mathbf{w}_1`$. In this design, by contrast, each seed is known to a single helper, and that helper or the coordinator could supply a signer with incorrect high bits. For this reason each signer holds a second MAC key, in a binary field, and the helpers compute its tag on the correct bits. This tag enters a second lock of the release, so the masks stay shut after false high bits.

**Reservation before a batch.** Nonces and blocks that remain unopened are reused, and a failed batch may open them. Consequently, a helper does not start a batch until every signer has reserved these items for that batch and confirmed the reservation under a MAC. A request names each item once. A signer takes the items of a batch only on the MACs of all $`M`$ helpers, and otherwise drops them. A restart drops all items and records. In a toy at full-size parameters, one spoiled batch could reveal the key if the confirmation was omitted or if items were still unreserved when it was given ([measured](../../proofs/stored-value-cores.md#6-rules-and-what-breaks-without-them)).

## Security

[The proof](../../proofs/stored-value-cores.md#5-the-theorem) begins by treating the batch and key generation as ideal functionalities; [a second argument](../../proofs/outside-joined.md#1-helpers-on-cores) composes them with [the engine on seeds](../across/seed-engine.md), and with the engine on slots and on unpacked dealt values. Packed dealt wires lie outside it. It shows that the sums of honest messages are all that matters. From that point it follows the argument for cores with the hash left alone, plus one extra case. In that case the stored value may be opened while honest signers hold different views of the attempt, and it is then uniform under the same MLWE term.

The assumptions are:

- the security of a standard ML-DSA signer with $`\mathbf{t}`$ public;
- a regular public matrix, the condition used in Gyre's reduction;
- three instances of ML-DSA-65's MLWE problem per prepared attempt (the same lattice problems that underlie ML-DSA-65), with the hash $`H`$ not programmed.

The surrounding machinery also brings in ML-KEM, a PRF and hash functions other than $`H`$, one of which is programmed; these are covered by the standards themselves. Streams from AES in counter mode add [a term](../../proofs/cores.md#3-the-batch-on-seeds). Corruption is static and extends to $`T - 1`$ signers, the coordinator and $`h`$ helpers.

The three MLWE instances in each prepared attempt cause a genuine loss in the bound. At the mask widths of [cores with the hash left alone](../../proofs/nunatak-plain-cores.md#4-the-theorem), MLWE with the parameters of the masks offsets this loss in quantum core-SVP, leaving not one bit spare ([estimated](../../code/calc/variants/stored_value_cores_costs.py)). The comparison is for one key generation and $`2^{64}`$ prepared attempts, whether approved or not (approximately $`2^{61}`$ signatures). With cost measured in quantum gates, the same widths miss by roughly 3 bits ([estimated](../../code/calc/margins/masks.py)).

## Cost and comparison

During signing, helpers are offline and never see the message or its digest. Signer traffic is small, and the binary batch costs much less than helped Gyre's computation on bits modulo $`q`$.

A helper's cost depends on which keys the batch derives its randomness from:

- *Seeds of sets* need the fewest bytes. Every set of $`h`$ helpers is assigned one seed, which all helpers outside that set hold, so no $`h`$ corrupt helpers know every seed. The seed count grows fast. With 13 helpers and 4 corrupt, each helper holds 495 seeds, corresponding to the sets of four among the other twelve helpers.
- Keys shared by each group of five helpers need more bytes.
- Keys between pairs of helpers need the most.

Cores are not always the cheapest batch under this signing layer. [A count of bytes](../../code/calc/variants/stored_value_cores_costs.py) sets them beside leaders and beside servers that hold the key. Because cores keep residues unpacked, a batch that packs them could demand less from a helper when pair keys are used. With seeds of sets, the form with leaders under the same signing layer demands less from a helper when few helpers are corrupt, whereas cores cost less when many are. Helped Gyre keeps its advantages of tolerating adaptive corruption and of fixing its signers after the batch. With [reuse of nonces](../../proofs/gyre-helped-variants.md#5-reuse-of-nonces), a helper there would send roughly 1,090 kB among 13 helpers and 690 kB among 25 ([estimated](../../code/calc/variants/stored_value_costs.py)). Servers that hold the key tolerate the same corruptions in half the rounds.

The comparison is different if $`H`$ may be programmed. [Sealed attempts on helpers](../test-hidden/sealed-scalar.md#outside-helpers-that-hold-no-key-between-batches), which run Moulin's single-scalar test, stay much cheaper for signers, and Serac and Frazil, whose helpers hold the key, cost less on both sides.

## Limitations

- **Any $`h + 1`$ helpers can recover the key** from one signature, and they already hold it at key generation. Recorded transfers can be decrypted under the long-lived pair keys and nonces can be reconstructed from seeds of sets, so a compromise at any later time is all that is needed.
- **$`T - 1`$ cheating signers learn the key from a cloned or reset signer, and $`h`$ corrupt helpers can learn it from a helper cloned within a batch.** A signer whose salts repeat acts as a clone, and on the engine a cloned dealer of a batch reveals its values with no cheater at all. Several signatures can come out of one approval.
- **Spoiling a key at generation can escape detection.** A key generated on the engine is not published until every signer and every helper has reported it over authentic links, stating the lists of parties and who made their keys, and the publisher has tested these reports ([publishing](../../proofs/outside-joined.md#1-helpers-on-cores)). Short of this, a key can be published that a signer does not have or that the adversary knows. The reports do not stop one helper, or the network, from raising the degree of the shares so that no $`T`$ signers together hold the key. A trial signature made after key generation vouches for nothing beyond the set that made it, and a corrupt signer can hide the fault in it.
- A pool is usable by one signer set only, and all helpers must return. One cheater can spend or stall it, and an abort identifies nobody.
- For adaptive corruption there is [a sketch](../../proofs/outside-adaptive.md#8-helpers-on-cores), under one further rule: the rows that open for each helper take a pad among the helpers of the nonce, and the masks are added in a ring that holds their sum. Queries to oracles other than $`H`$ are classical, strong unforgeability is not considered, and the signatures can be distinguished from those of a single signer.

**Credit.** The design combines the stored value on helpers with helped Gyre, helped Gyre on adders, the preprocessed digit values of Nunatak on cores, and [the engine on seeds](../across/seed-engine.md). Nonces, blocks and the joint parts of masks are Shamir-shared.
