# Robust Serac

The reader is assumed to know [Serac](serac.md).

Eight rounds make up a signing run of [Serac](serac.md), and the resulting signatures target the FIPS 204 verifier in its published form. Any one cheater can bring the protocol to a halt, and Serac cannot trace the halt back to a particular party. In the variant called robust Serac, a coordinator works with $`3f + 1`$ key holders, of whom at most $`f`$ are corrupt. Unforgeability is preserved even when the coordinator is among the corrupt parties. Any group of $`2f + 1`$ holders, or a bigger one, can do the preprocessing. Any $`2f + 1`$ members of that group may act as signers, and each batch of attempts records which. In runs where the coordinator is honest and links are timely, a false message that spoils a batch or an attempt ends in the coordinator naming a cheater or flagging one as late. The exception is a false message in a release, which at worst forces a slower release. False noise and false lists are caught only as often as audits occur. The coordinator then proceeds to sign with the rest. The design is built from three mechanisms:

- each signer's noise is computed from the seeds, to allow resampling and checking;
- each response is bound by a masked commitment, under which a false response fails to satisfy a linear equation;
- a start token makes cores reusable once a cheater has been identified, and the honest party in the overlap of two sets frees nonces and [test kits](serac.md#computing-the-test-and-releasing-the-response).

## Why Serac cannot identify cheaters

Every Serac signer adds a noise term of its choosing to the value it enters, and none of the checks ever looks at that noise. If eight cheaters each add a few standard deviations at one coefficient, their combined noise pushes the response over the verifier's bound, although each individual cheater's noise is consistent with honest sampling. Robust Serac leaves signers no such private choice. It is for the same reason that robust Yedoma can identify cheaters: none of its parties makes a private choice that matters.

## Noise derived from the seeds

Because Serac's noise is independent of the key, nothing requires its randomness to be private. Robust Serac derives it from a *noise key*, obtained by summing one value from each seed the signer holds. The signer knows this key. Shares of it are held by the other signers, and they allow a bit-for-bit recomputation of the noise.

Before the message arrives, Serac prepares *attempts* in *batches*. An attempt pairs one nonce with one challenge. Every so often the coordinator chooses a prepared attempt to *audit* rather than to use:

1. All signers drop the attempt's core and nonce from their supply, in order that neither can ever be used to sign. A signer refuses to audit an attempt that it has started.
2. In a *consistency round*, each signer checks that all signers hold the same view, and this confirms that every one of them has dropped both. A signer sends its noise key only after it has passed this round. An audit that skips any of these rules reveals $`\mathbf{s}_2`$ or allows a release on a nonce that has been shown.
3. The coordinator tests the noise keys that were sent against the shares of the other signers, under random weights that it draws after it has them. Using these keys, it recomputes every signer's noise and compares it bit for bit with what that signer entered.

Noise that does not match is *false noise*, and the signer who sent it is identified.

A batch that fails may be opened in the clear, so no batch may read the key. The one step that depends on the key (the masked opening of the product of nonce and key) is split off into a separate short run, whose mask is never opened. Nor may a party open a batch that another party will use. As in [robust Yedoma](exact-robust.md#locating-the-fault-in-a-failed-batch), a party closes a batch when its last consistency round passes, uses it only once all preparers have closed it, and opens it only if it has not closed it itself. Without this rule a core that has been opened serves an attempt, which reveals $`\mathbf{s}_2`$.

One more value needs opening. Pads that a signer shares with other signers also enter its masked term, and they cancel when the terms are added. Two cheaters who share a pad that only they can compute could use it to decide how their terms round, and in this way put more hints into the signature. To stop this, the pads are derived from per-attempt keys that are themselves determined by the seeds, and an audit opens them too.

## Masked commitments to the response

An audit can be run only on an attempt that will never sign. The noise of a released attempt covers a share of the key and must stay hidden, which rules out recomputing it to detect a false response.

Each signer commits instead, in advance, to a *list*, defined as the signer's part of the nonce minus a mask derived from the seeds. Until a request arrives, the list is uniform, at a cost of one hash. A failed signature triggers a *dispute*, in which each signer reveals its list and proves one linear claim, opening neither its mask nor its share:

```math
\text{response} - \text{list} = \text{mask} + c \cdot \text{share of the key} .
```

The others hold points of the mask, which is derived from the seeds, and of the signer's share of the key, which is in turn shared among them. So the claim is tested as in [robust Yedoma](exact-robust.md#proving-a-partys-messages), with no need for a range proof. The signer signs a summary of the claim, each holder answers with one masked point and only on a valid signature, and the coordinator reads the result from $`2f + 1`$ points that fit. A signer proves a claim only on values that it has sent, since its signature lets anyone test guesses at them. The response travels under pairwise masks, and the claim must strip these off. To do that, each pair reveals one randomly weighted sum of its mask, under cover of one more mask derived from the seeds.

A cheater might commit to a false list that is consistent with a false response. Audits guard against this by checking the list against the recomputed nonce too, and a false list is caught at the audit rate. Since two lists revealed under the same mask would reveal the key, a mask is used only once. There are eight masks in a batch. A signer commits to a list for every attempt and every mask, and an audit or a dispute picks an unused mask at random.

## Reusing preprocessed material after a change of signer set

In what follows, *items* means the preprocessed material (cores, nonces and kits). The signer set changes whenever a cheater is identified. Serac ties every item to one set. Cores depend on this, because an attempt opens in stages, its high bits first and then its low part one block after another, and a block of the low part can open while just one honest party takes part.

Here is a case with four parties, where party 3 is corrupt. An attempt has been prepared for the set $`\lbrace 1, 2, 3 \rbrace`$. A dishonest coordinator allows parties 1 and 3 to open one block of it and sends nothing to party 2. If the block could then move to $`\lbrace 2, 3, 4 \rbrace`$, none of the honest parties in the new set would know it had been opened. It would be opened a second time under another challenge, revealing $`\mathbf{s}_2`$ on this block.

Against this, each signer reveals a *start token*, which is the preimage of a hash, with its first message on an attempt, and no low part opens until every token has arrived. Two sets of $`2f + 1`$ parties always have an honest party in common; in the example, party 2. When a new set asks for the items:

- if party 2 has not revealed its token, it closes the attempt and keeps the token back; the attempt then never reaches its low part, so its items may be assigned to any set;
- if it has revealed its token, it lets a block move only into a batch that every signer of the old attempt helps to prepare, which ensures that party 1 is present and can refuse a block that has been opened.

Identifying a cheater after the message arrives means losing the prepared attempts, which are cheap, and the current batch, if there is one. Most other cores are still usable, as are all unused nonces and kits. No token is needed for nonces and kits, as their use requires all honest signers and any two sets share an honest party.

## Signing, security and progress

A release is Serac's release round, run under locks. Should that round end with no signature, a slower release takes over, in which a consistency round checks the reported values, the verdict is opened, and the responses come next under masks. A rejection of their sum by the verifier starts the dispute. A false refusal is a lie too, so attempts that signers refuse at the challenge or at the window are checked in a consistency round. If this round or that of the slower release fails, one more round follows that checks no value and confirms that the parties all hold the same view. Only after it has passed this round does a signer claim points and pads in the clear.

The argument for unforgeability is the one made for Serac. It is stated for Serac's long-term key, in a model of static corruption with classical queries. [A further proof](../../proofs/robust-seeds-adaptive.md#6-robust-serac) generalises it to adaptive corruption and quantum queries, with Keccak producing the streams. Identification and progress are an open problem once queries are quantum. An audited attempt has had nothing opened since its batch, and the attempt's core is uniform. These two facts leave the reduction free to put off sampling until the audit. Only at that point does it draw the nonce and the noise, and it makes the core consistent with what the batch has revealed. Lists, the proofs of linear claims and the masked sums of pairwise masks are uniformly distributed, and claims in the clear follow from values that have already opened. The bound from Serac applies ([Theorem 6](../../proofs/serac-robust.md#5-the-theorems)), enlarged by a term for the signatures on claims for each holder and set-up, by terms for oracle calls, below $`2^{-125}`$ at $`2^{128}`$ calls, and by at most $`2^{-265}`$ for each hidden value.

Progress is driven by the audits. An attempt carrying false noise is audited with probability $`\rho`$, and if it is not audited it may reach a release. These two rates set the number of releases that a cheater spoils before it is identified.<sup>[proof](../../proofs/serac-robust.md#5-the-theorems)</sup> The count uses no bound on the noise and no lattice assumption beyond those already made. Counting puts the release rate at about 0.28, so that at $`\rho = 1/64`$ a cheater spoils about 17 releases on average before being identified.<sup>[estimated from counts](../../code/calc/variants/names_serac_costs.py)</sup>

## Limitations

- Progress needs a clock and an honest coordinator that has private randomness. Audits detect false noise only while cheaters cannot foresee which attempts will be audited. The signer keeps no counter, so callers must cap its attempts, releases and batches over all restarts. The bound on forgery holds under these caps, and progress stops at them.
- Detection of false noise is only probabilistic. Until it happens, one cheater can block every signature. A cheater can also force the slower release without being identified.
- Unless honest implementations all sample noise identically, bit for bit, and number their wires identically, an audit identifies an honest party. This form lacks robust Yedoma's [test on the origins of wires](exact-robust.md#limitations), which leaves a single holder with a differing implementation able to reveal the key.
- The key is revealed by any $`f + 1`$ stored states, and by a cloned signer acting with $`f`$ cheaters.
- On identification nothing is refreshed: an identified cheater remains counted among the $`f`$ for the lifetime of the seeds. Silence leaves no certificate, and the identifications reside only in the honest coordinator's memory.
- Setup and key generation cannot proceed unless all parties or a dealer take part, and neither step identifies any party. The keys for signing claims must be held in the same secrecy as the seeds. In a dealt profile they must originate outside the deal. The danger is that one false key for claims, together with $`f`$ cheaters, reveals all keys on the setup.
- Work on seeds, pieces and points must run in time independent of them, the answers to proofs of linear claims included, since timed refusals of strings there reveal the key.
- A failed batch of attempts forfeits the cores that it names. A restart wipes a party's items, and a late party's return forces the entire supply to be regenerated.
- No claim is made for strong unforgeability, and one approval can give rise to several signatures.

## Comparison

Robust Serac needs, as Serac does, a seed for every set of $`f`$ holders. Among 25 holders that is over a million seeds, which makes 25 the largest group it can handle. [Robust Frazil](frazil-robust.md) and robust Serac both proceed after misbehaviour, and [our classification](../ground/assumptions.md) ranks their assumptions on the same rung. The two are broadly comparable at seven parties, and beginning at ten parties Robust Frazil sends less in runs where all parties respond ([the comparison](../../proofs/frazil-robust.md#7-what-it-costs)). [A variant of it on pairwise keys](../across/large-robust.md) scales to 200 holders. Robust Serac is at home in a small group.

Robust Serac takes Serac as its base. Its consistency rounds, its proofs of linear claims and its rule for splitting a failed batch into parts in the clear are those of [robust Yedoma](exact-robust.md).
