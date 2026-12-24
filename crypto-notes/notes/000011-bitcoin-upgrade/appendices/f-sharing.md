# Appendix F. The sharing rule

[Chapter 10](../10-shared-signatures.md) lets inputs under one SHRINCS key share a signature. Here we state the rule, prove that it authorizes nothing extra, and trace its effects. We take the leaves to follow today's Taproot scripts ([BIP 342](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki)) in their sighashes and in how they leave room for upgrades. The narrower rules of [Chapter 7](../07-rules.md#a-key-in-the-wrong-leaf) only make more scripts fail, so the theorem holds under them too. The theorem and the statement on malleability also have [Lean proofs](../lean/README.md).

## The rule

A script's signature check takes a key and a *signature argument*. Under our rule, a nonempty argument begins with its *sighash type*, the byte that says which parts of the transaction are signed. Two new flags in that byte give the argument three forms, with sizes in bytes:

```
ordinary    type | signature
record      type+0x10 | key (48) | n (1) | n sighashes | length (2) | signature
reference   type+0x20 | input index (2) | witness element index (2)
```

Under a [hybrid key](../01-output.md#terms), each form is followed by its elliptic-curve signatures, which are not shared. The rule is for concatenated hybrids, whose parts all sign the sighash.

A check under SHRINCS key $K$ computes its sighash $m$ as in BIP 342, including the flags. An ordinary signature must verify on $m$. A reference reads the record from the start of the named witness element. Given a record, directly or by reference, the script aborts unless:

1. the record's key is $K$;
2. its list $L$ contains $m$; and
3. its signature verifies on $H(K, L)$, a SHA-256 hash with a new tag.

An argument cannot have both flags, and must end where its form ends. With the flags cleared, its type is one of Taproot's seven, and the default type 0 is written out. Integers are little-endian, and a list has at most 255 sighashes. The element index counts all of the input's witness elements, script, control block and annex included. A reference aborts if an index is out of range, or if the element does not begin with the type of a record. $H$ takes $K$ and then the sighashes in their listed order, so its input fixes both. Every check of a nonempty argument, in any form, is charged to the input's budget for signature checks, as in BIP 342. Our [model](#tests-and-weights) charges the argument's length, and at least 50, which is no less than [Appendix E](e-validation.md#charges) asks for a SHRINCS part.

## It authorizes nothing extra

A sighash is computed from a *description* of a spend: the type with its flags, the signed parts of the transaction, the input and its annex, the leaf and the position of the last `OP_CODESEPARATOR`. That description is what a signer approves. It is hashed by nested SHA-256 calls on unambiguous encodings, so two descriptions with one sighash give a collision.

**Theorem.** Let $K$ sign only on request, and let an attacker request ordinary signatures and records, supplying the description behind every sighash. The probability that a check under $K$ passes on any other description is at most that of a SHRINCS forgery plus that of a SHA-256 collision.

*Proof.* The check exhibits a signature on $M = m$, or on $M = H(K, L)$ with $m \in L$. If no request produced $M$, this is a forgery. Otherwise, barring a collision, the request had the same form, since the tags differ, and in the second form the same list. Either way, $m$ is also the sighash of a supplied description, which is a collision. ∎

Each request becomes one SHRINCS request, so a record uses one state or counts once toward the key's limit on signatures, and the argument holds for many keys at once. For signers that meet its conditions, [Appendix G](g-many-keys.md#the-theorem) bounds the forgery, by about $q/2^{127}$ for $q$ classical queries. With these uses of SHA-256 as a further random oracle, and $q$ also counting the hashes of requested descriptions and lists, the collision adds $q^2/2^{257}$, or $O(q^3/2^{256})$ for quantum queries by Theorem 3.1 of [Zhandry](https://arxiv.org/abs/1312.1027). Anything else that $K$ signs needs a tag or a context string of its own.

## What signers must do

The theorem has the signer see every description, so a signer must compute every listed sighash itself. It should list only one transaction's sighashes, since publishing a record releases them all. A record's signature is on $H(K, L)$, so a stateful signer that signs again from the same state ([Appendix D](d-hybrids.md#letting-one-part-sign-the-other)) must sign the same list in the same order. Any other list needs a new state.

Whoever accepts a pre-signed transaction must check that it contains every record it refers to.

## Effects on the rest of Bitcoin

**Soft forks.** An input reads another input's bytes, but does not depend on how that input's script is run. Later upgrades therefore remain soft forks.

**Merging.** The position in a reference is unsigned. Transactions signed with `SINGLE|ANYONECANPAY`, which lets others add inputs and outputs, can therefore be merged and their references renumbered.

**Validation time.** Nodes cache verified records, never references, so references add at most one verification per witness element in the transaction.

That work can all fall on one input, where it is harder to spread over cores. [Antoine Poinsot bounds](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/200) one input's verifications by caching each valid signature. A script cannot contain its own signatures, so each new one must be among the input's limited number of arguments. A script can contain references, however, so one input can trigger the verification of every record, outside that bound. The limit on checks per input of [Chapter 6](../06-validation.md#one-input-runs-on-one-core) still holds, since a reference counts as one check and has at most one record verified. The total is small too. Every record that lists a sighash weighs at least 635 WU, so references in a full block cause at most 6,300 verifications. They cost under two million hashes in either signing mode ([`check.py`](../scripts/sharing/check.py)).

**Size.** Records reach 14 kB unless the list's length $n$ is capped. A cosigner can pad their own list by 8 kB, which lowers the transaction's fee rate. So can anyone with a hybrid's SHRINCS key alone, though they cannot change an argument's form, which the other parts sign.

**Malleability.** A script may leave things open to third parties, as it can today: an element that nothing checks, or a signature that it can do without. We set those aside. Compare the signers' witnesses with others, valid for the same transaction, that run the same checks on the same elements and differ only in nonempty arguments of SHRINCS checks. If each signature scheme is strongly unforgeable, third parties cannot make such witnesses, provided that:

1. each key signs a sighash at most once, alone or in a list, and signs none for this transaction that its checks leave unused;
2. each record that a check reads appears in one element only, whatever its type byte; and
3. where a script checks one SHRINCS key twice without an `OP_CODESEPARATOR` in between, each of these checks is under a hybrid with an elliptic-curve part that signs, for this input and separator, only the sighash that the check uses.

*Proof.* Take a check under $K$ in the new witnesses. By the theorem, $K$ signed its sighash $m$. By 1, a check under $K$ passes on $m$ in the original witnesses. Since $m$ names the input and the separator, this is the same check if the script checks $K$ there only once. Otherwise the elliptic-curve part of condition 3 signed $m$ too, which makes $m$ the sighash that the check had. So the argument keeps its type and flags. Strong unforgeability and 1 fix the signatures, and the list if there is one. The exact lengths then fix an ordinary argument or a record. Hence the same elements begin with records in both sets of witnesses, and by 2 a reference has only one to name. ∎

Each condition is needed. An unused sighash or a repeated key lets a relay replace a reference with the record, and a second copy of a record lets it repoint references. An element that nothing checks lets it make that copy itself. The three hybrids on one SHRINCS key of [Chapter 1](../01-output.md#why-whole-leaves-are-disabled) can satisfy condition 3 through their elliptic-curve parts.

**The opt-out.** Sharing also applies to the opt-out leaf of [Chapter 3](../03-tripwire.md), because nodes cannot tell it from any other hybrid. Each further such input would weigh 488 WU without a salt, rather than 1,001. Since its SHRINCS secret is public, anyone can pad its record as above, even if its signatures [have one size](b-tripwire.md#details-of-the-opt-out-leaf).

## Tests and weights

[`model.py`](../scripts/sharing/model.py) implements the rule in a model validator with ideal signatures. It reproduces the identifier of a Taproot script spend from Bitcoin's chain, and the sighash on which its signature verifies. With Taproot's keys put in, it also matches BIP 341's wallet vectors and 198 spends from Bitcoin Core's tests ([`bips/`](../scripts/bips/README.md)). [`check.py`](../scripts/sharing/check.py) fuzzes it, starting from honest transactions that satisfy the three conditions on malleability and repeat a key in a script only across a separator. A million mutated transactions produced no unauthorized spend, malleation or soft-fork violation. The same fuzzer does find failures when the rule is weakened:

| Weakening | Example of what goes wrong |
|-----|------|
| Nodes collect the list as scripts run | Defining an `OP_SUCCESS` splits the chain |
| The flags are unsigned | A relay replaces references with copies of the record |
| The record's key is unchecked | A thief lists a victim's sighash in the thief's own record |
| Only the transaction is signed, not each input | The signature also spends an input that the signer took for someone else's |

[`mutants.py`](../scripts/sharing/mutants.py) makes 29 harmful changes to the model, one at a time, and the tests notice each. Three harmless changes pass.

The weights here and in Chapter 10 come from this model, in which a SHRINCS-only leaf has the 16-byte salt of [Chapter 4](../04-backup.md).

## A spare leaf

Old nodes accept any nonempty signature for a key of a reserved type and charge it 50, as BIP 342 does for unknown types, but enforce the rest of the script. A fork can raise that charge but not lower it. After its salt, a spare leaf has this for each signer, with `OP_CHECKSIG` as its last opcode:

```
OP_SHA256 <hash of the signer's secret> OP_EQUALVERIFY
<reserved type | SHRINCS key> OP_CHECKSIGVERIFY
```

Until a soft fork enforces the type, the signers' secrets alone can spend. Each must therefore be as hard to guess as a key (32 random bytes in our model), come from the signing device and be guarded like a key, and the leaf must not be used before then.

The reserved type must be set aside for SHRINCS keys, or for the hybrid that the leaf holds, before outputs are made, and the leaf is used only when the fork's activation is too deep to be reorganized away. A revealed secret opens every leaf that it locks, wherever signatures are not yet enforced: under another reserved type, or on a chain that split off without the fork. So a signer needs a different secret for each type. One secret for each output, derived from the seed, costs no weight and exposes only the coins being spent.

The script holds only hashes of the secrets, so cosigners can all see it, and this works when all of them must sign. A threshold can use one spare leaf for each set of signers, three for 2-of-3, as BIP 342 describes for ordinary keys. Each hash lock adds 68 WU per input. With one spare leaf, it and one other have Merkle paths 32 bytes longer. Our model tests a 2-of-2 spare leaf that gains shared signatures by soft fork.

Old nodes also limit the size of a script's arguments, and a record must fit. A limit of 5,974 bytes, enough for the largest ordinary signature, leaves a stateless record room for four sighashes, and a hybrid's for none. Twenty need 6,469 bytes and a full list about 14 kB, so the output type's first rules should allow for that, as [the rule for large items](../06-validation.md#making-room-for-large-signatures) does. Otherwise records need another place, such as outside the witness, as for a lower weight ([Chapter 10](../10-shared-signatures.md#can-this-be-added-later)).

The same idea should admit a scheme designed later, whose keys a wallet cannot yet compute. In sketch, the leaf would hold a dedicated one-time key in place of the wallet's SHRINCS key. That key would later certify exactly one key of the new scheme, for 548 more bytes per signature, plus the new key.

---

[Contents](../README.md#contents)
