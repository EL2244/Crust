# Certifying short-lived Nilas keys under a long-term key

This page composes two threshold signers. The *root*, a threshold signer with a long-term key, signs a certificate for each short-lived key of [Nilas](nilas.md). Verifiers are then left with one key, while most signatures cost the same as in Nilas. Our name for the composition is *Nilas under a root key*. Readers are expected to know [Nilas](nilas.md) already.

## Construction

Most of our threshold signers that keep one long-term key make each signature expensive. The exceptions are [small groups](../across/small-groups.md) and [turns under encryption](../test-hidden/graupel-turns.md). Nilas is cheap, but its verifiers hold a member list, and for every key they also check $`T`$ *vouches*. A vouch is a signature with which a member, under its identity key, endorses the new short-lived key.

Each scheme makes up for the other's drawback. The root checks the vouches and signs one certificate for the new key, after which the *certified key* signs messages the way Nilas does. A verifier holds one ML-DSA-65 public key and a clock. As on any certificate path, it checks two off-the-shelf FIPS 204 signatures: the root's signature once for any given key, and the certified key's signature on each message.

Delegation to a cheap key is one way of amortizing. A signature on [a Merkle root](../test-hidden/obstacles.md#batch-signing-as-a-baseline) also authenticates many messages, but all of them must be known when it is made. A certified key lets the messages of its batch arrive later.

## Approval rules

A root signature says little about who agreed. An [approval](../ground/definitions.md) is an honest party's assent to a request. For a root of threshold $`T_0`$ facing $`f`$ corrupt parties, $`T_0 - f`$ honest approvals are all a signature needs, and at $`f = T_0 - 1`$ that is one. That is why a lone honest approval must already imply an honest share in the new key.

To that end, each of the root's parties runs an *approver*, a small program that keeps the member list and holds no secret. When handed a new key and its vouches, the approver:

1. runs Nilas's check on the vouches;
2. checks the dates against its clock;
3. constructs the certificate itself out of the hash of the list, the new key and the dates;
4. approves that string and no other.

Three more rules close off one forgery apiece.

- **There is exactly one way to parse a certificate.** Without this, an approved string could name two keys.
- **On no other path does the root sign strings of the certificate form, and it never signs a digest $`\mu`$ passed to it.** ML-DSA's signature is computed over this digest of the message, which some interfaces accept from outside. The digest hides what is being signed, so without this rule a message could pass for a certificate. The one place where $`\mu`$ enters is a helper inside the root's own scheme, which holds no approval and takes $`\mu`$ as that scheme specifies.
- **No key or seed is common to the two schemes.**

## Security proof

Any forgery arrives with a certificate that passes verification under the root key. Two cases arise:

- if no honest approver let that string through, the forgery breaks the root;
- if one did, that approver saw $`T`$ vouches on the key, and the forgery breaks Nilas.

The two cases correspond to two readings of the same game (Figure 1). Hence the probability of a forgery is at most that of a forgery in the root's game plus Nilas's bound. The first term is bounded by the root's own proof ([which roots serve](../../proofs/nilas-root.md#4-which-roots-serve)). Each of the two reductions calls the adversary a single time and programs no hash function.<sup>[proof](../../proofs/nilas-root.md#2-the-theorem), [Lean](../../lean/NilasRoot/Statement.lean "NilasRoot.Main.composes")</sup> Lean [bounds the root's term](../../lean/NilasRoot/Main.lean#L38 "NilasRoot.Main.moulinMajorityBound, stockBound") for one standard signer with ideal draws and, under static corruption and against classical adversaries, for majority Moulin, also [with the root's key counted from its birth, whatever commands to move it follow](../../lean/NilasRoot/Refused/Main.lean#L10 "NilasRoot.Refused.moulinMajorityBound"); for the remaining roots the Lean result goes only as far as the probability of a forgery in the root's game. For non-leaking instances and for forgeries on lists of one threshold, a refinement proof transfers the sum to [the code](../../code/nilas-root) of the approver and the plain verifier, with the root treated as a model.<sup>[Lean](../../lean/ties/Refine/NilasRoot/Statement/Stock.lean "Refine.NilasRoot.secureStock, secureStockQuantum")</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/root-two-views-dark.svg">
  <img src="../../figures/root-two-views.svg" width="640" alt="The same game drawn twice. With Nilas's parties and the approvers inside the dashed line, the adversary attacks the root, and a certificate that no approver passed is a forgery. With the root's parties inside, it attacks Nilas, and the approvers' record supplies the vouches.">
</picture>

**Figure 1.** In each reduction, the scheme inside the dashed line is run honestly and the other is attacked.

The composition demands little from either scheme.

- **The root can get by with the weakest notion:** no signature on a string that no honest party approved.
- **Hash functions can be common to both schemes.** Each bound is then taken with the other scheme's calls included in the query count.
- **Stronger models transfer.** Security of both schemes against quantum hash queries, or of both against adaptive corruption, passes to the composition.
- **Nothing new is assumed.** The assumptions are those of the root and of Nilas ([MLWE, SelfTargetMSIS](../ground/proof-recipe.md), [unforgeability of ML-DSA](../ground/assumptions.md)), and in our classification of assumptions the design ranks with whichever of the two is farther from ML-DSA.

A verifier is assured that every signer whose identity key and memory were never read approved the message, but the certificate no longer names those signers.

## Choice of root

The cost of one message is a Nilas session plus the cost of a new key, spread across the messages that key signs. Most roots prepare their attempts in batches. *In stock* is our term for a batch that persists in memory from day to day. On an outage-free day, a key that lives for one day signs 1,440 messages at one message each minute. If its batch is in stock, even the most expensive root adds to each message about half as many bytes as Nilas does.<sup>[computed](../../code/calc/short-keys/root_costs.py)</sup>

Where keys end early, the roots diverge. In a simple model, each party is down 1 percent of the time, with each outage lasting a minute. On average a party then fails once every 100 minutes, so across 17 signers some signer fails once every $`100/17 \approx 6`$ minutes. With these figures a key signs about six messages, and a loss may also spoil the batch the root had prepared. Unless a standby key was already certified, the message after a loss must also wait for the root to run its rounds. In short, outages decide which root a group can afford.

- **[Rime](../test-split/rime.md)** equips a small group with a fixed key. Starting with the second message under a key, the composition costs less than Rime used alone.<sup>[computed](../../code/calc/short-keys/root_costs.py)</sup>
- **[Packed Moulin](../test-hidden/moulin-packed.md)** costs the least of these roots for a large group that keeps its assumptions close to those of ML-DSA. Its tolerance is 8 corrupt parties out of 25, not 16.
- **[Gyre](../test-opened/gyre.md)** has a proof, unique among these roots, that cheating signers cannot stall it. The proof assumes that the coordinator is honest, that $`T`$ honest parties answer in time, and that honest approvers hold the same lists and judge the dates the same way.
- **[Unaided Moulin](../test-hidden/moulin-unaided.md)** remains secure with as many as $`T - 1`$ corrupt parties. An abort names no cheater, so a handful of cheaters can delay new keys.
- **[Graupel](../test-hidden/graupel.md)** sends few bytes and does its heavy work once per key, and for both reasons it is a good fit for frequent losses. Each new key still costs seconds of that work, and every party must hold a public file of [269 MB](../../benchmarks/designs/graupel.md#table-bytes-t17-n25-f16-block7-threads8). No cheater is identified when it aborts, and under every signature sit two more assumptions, [its generator](../test-hidden/graupel-seed.md) and [circular security](../ground/assumptions.md).

## Limitations

- **A key held only by the adversary can be certified by one misled approver.** This happens if that approver holds a false member list and, in addition, either $`T_0 - 1`$ parties in the root are corrupt or the root satisfies only the weakest notion. Where a root tolerates only $`f \lt T_0/2`$ corrupt parties, as packed Moulin and Gyre do, $`T_0 - f`$ misled approvers are needed beside $`f`$ corrupt parties. For such roots, though, the root key itself can be reconstructed from any $`f + 1`$ shares. At each approver, the pairing of list and root key is a trust anchor.
- **Under any root, stolen identity keys get keys certified.** Where $`T`$ identity keys are corrupt or stolen, such a key is certified and no approver need be misled. Date-checking approvers refuse a back-dated key. Reads of [unopened offers](nilas.md#limits) combine in the same way: $`T`$ offers of one list read at any times, or fewer along with corrupt parties, get such a key certified.
- **A lost signer forces a run of the root.** A refusal is treated as a loss. In this way the coordinator, or one cheater whom it keeps readmitting, can impose the full cost of the root on every message. Cheaters able to stall the root block new keys.
- **Keys cannot be revoked.** A key that ended early or was stolen is still accepted until its last date, and verifiers that replay past dates accept it indefinitely.
- **A certificate is no evidence that its list generated the key.** With several lists at the approvers, a verifier must compare the hash of the list. Comparing hashes is not enough: $`T`$ dishonest parties of list A can vouch for a key generated by list B and have it certified as a key of A. To counter this, an application that attributes messages to a group signs each message along with the group's name, and the verifier tests that this name is that of the group whose certificate it checked. TLS meets both duties. A key certified by two roots signs for both of them: no vouch or message names the root.
- **More logic is needed at the verifier.** For every new key the verifier parses a certificate, and it must have a clock. This logic is already present in an X.509 path. Within X.509, section 3 of [RFC 9881](https://www.rfc-editor.org/rfc/rfc9881.html) requires the root to sign under the empty context string of ML-DSA (the label that distinguishes the uses of a key), and the root signs nothing else under that string. [RFC 5280](https://www.rfc-editor.org/rfc/rfc5280.html) keeps a self-signed anchor outside the path (section 6.1), but a validator may skip the check of the anchor's signature. So a verifier must refuse the anchor when it is offered as the certificate under test, and in either format a certified key that equals the root key. A validator does not read the kind of key. So if the root also certifies other kinds, the weakest kind counts unless the application tests the kind. A certified key is unusable in a protocol that has room for one signature under a fixed key and no more.
- **Every party of the root needs storage that neither a restart nor a restore can roll back.** This storage contains the operators' confirmation that a key is a root, the counts and caps, and a mark for each retired list. Without that mark, a restored backup can bring a retired list back, after which $`T`$ leaked identity keys of that list get keys certified until its last date. An instruction to retire that is held back delays the mark. [This storage](../../proofs/nilas-root.md#7-tables-of-inputs) is the host's to build: the crate does not hold it, and the Lean theorems do not model it.
- **The composition inherits the limitations of the root,** its model of corruption and of quantum queries among them. A lost or stolen root key cannot be replaced at the verifiers, and commands that generate or transfer it bypass every approver. Approvals fall under the second rule above in the same way. That rule binds from the first use of the key and for as long as a verifier holds the key, so operators must accept a key as a root only if its honest holders have kept that rule from the start. A key already in regular use under the empty context does not qualify.
- **The theorems assume true records.** A committee that is unfit to hold the root can, at an honest host, leave a false record under the root's public key. A root withstands this only if its bound continues to hold [beside second committees](../../proofs/second-committees.md#1-the-answer). With the duties stated there, the property is proved for Graupel, Gyre and both forms of Moulin above, and for suites 1 and 2 of Rime when $`N \le 5`$. Whether it holds for Rime beyond these is unresolved.

## Related work

The pattern is that of X.509 paths, of [delegated credentials](https://www.rfc-editor.org/rfc/rfc9345) and of [Algorand's voting keys](https://developer.algorand.org/docs/get-details/algorand_consensus/). As on the [Internet Computer](https://docs.internetcomputer.org/references/ic-interface-spec/certification/), threshold keys are used at both levels, although the keys it certifies are long-lived. A path of $`T`$ certificates cannot replace the root, since [any one authority on a stock path](../../proofs/lower-bounds/copies.md#6-cold-starts-and-roots) can certify a key it holds.

On-line/off-line signatures share this structure. Each of the schemes listed next handles one message at a time.

- [Even, Goldreich and Micali, 1989](https://link.springer.com/chapter/10.1007/0-387-34805-0_24) sign a one-time key beforehand.
- Following [Shamir and Tauman, 2001](https://www.iacr.org/archive/crypto2001/21390353.pdf), [Crutchfield et al., 2006](https://people.csail.mit.edu/cyc/papers/oots-pkc06.pdf) let any threshold scheme sign in advance a chameleon hash based on discrete logarithms.

With a single signer, [Albrecht et al., 2025](https://eprint.iacr.org/2025/117) certify a Falcon-style key for up to eight messages.

An issuer, itself a short-lived key, could be inserted between the root and the keys. That adds a third signature. The issuer, however, has exactly $`T`$ holders too, and ends at the first loss among them. The missing piece is a key that survives a loss. [Flurry](flurry.md) is such a key, under a similar approver. For a chain, [range keys](../chain/range-keys.md) provide a robust form of it.
