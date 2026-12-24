# Terms, turns and a key for each term

To the chain whose committee signs with [lists of votes](simplex-lists.md), this specification adds terms, turns and a fresh vote key for each term. It sets out what blocks carry, when the last block of an epoch is a turn, how members switch to fresh keys and erase the old ones, and how a node passes a turn. The [proof for lists](../proofs/simplex-lists.md) and the [proof on adaptive seeds](../proofs/adaptive-seed.md) take these rules, and the duties of a node in section 5, as given. Turns, strict entry, erasure and the origin of listed keys fall within the proof for lists, which assumes that each term has few faulty members. A [second proof](../proofs/simplex-terms.md) generalizes it to nodes that follow this specification, with premises about the engine, the stores and operators, and deduces the bound on faulty members in each term from a bound on break-ins. A [third](../proofs/simplex-progress.md) bounds progress under stated timing rules. These terms, items and duties are the base of the specifications of [lists](simplex-lists.md), [proved lists](proved-lists.md), [Freshet's bytes](freshet-bytes.md) and the [Commonware interface](commonware-interface.md). The code is in [chain-epochs](../commonware/epochs).

The list specification supplies the notation, messages, lists, headers and the light client. Sign(i, body) is member i's signature, made with its running key, on message(dom, i, body), and dom is the domain of the term.

## 1. Parameters

| Name | Meaning |
|-|-|
| L | heights in an epoch, at least 2 |
| R | a term of R epochs ends in a turn once enough keys are posted; 0 turns this off |
| W | the last W heights of an epoch carry no item, 1 to L - 1; posts, ready marks and changes all move the next committee, so it is known W blocks ahead |
| max-members | the most members of a committee, 4 to 1,024; the fewest are 4 |
| max-items | the most items in a block, at least 1 |
| max-payload | the most bytes of the application in a block above genesis |
| extra | bytes that go with each vote key for a service beside consensus; 0 in this text |
| options | 4 times the number of the form of certificates and services, plus 2 for [labels](proved-lists.md#2-what-validators-add), plus 1 if extra bytes must be distinct, plus 2^34 for [rule 3 on addresses](proved-lists.md#2-what-validators-add) as an option of its own; 0 in this text |

The payload of genesis is a launch nonce of 32 bytes followed by these eight numbers as u64. A node refuses to start on other numbers, on extra bytes that its form finds malformed, on repeated extra bytes where these must be distinct, or on repeated addresses under the option of 2^34. It tests them against the genesis given by its operator, so a walk from a trusted turn also needs the true genesis. The source of a trusted turn names the digest of its genesis, and a node [refuses to start on another one](../commonware/epochs/src/node.rs). Without this test, a member that walked on a false genesis counts as faulty, and together with one silent member of four [the chain stopped](../code/calc/security/attacks-lists-terms-limits.py): in a model run it stood at height 10 after 20 further views, against 25 with the test ([test](../commonware/epochs/tests/turns.rs)). The forms are lists (0), proved lists (1), Freshet (2), prepared lists (3) and listed keys for a root (4). Settings inside a form, such as a plan of sessions, are not among these numbers, so operators must set them alike.

## 2. Blocks

A block holds its height, parent and dom, a list of *items*, the *next* committee or none, and a payload. The other fields of the header are computed:

    next = D(committee), or zeros
    body = H("simplex-lists/data", 0 || H("simplex-lists/data", 2 || items || committee || payload))

A chain that serves clients on proofs adds a label to turns and a second signature to posts ([proved lists](proved-lists.md)). The option on addresses adds this signature with no label.

A block gives each identity of a committee or a change in full, as the network names it and in strictly ascending order. Items, committees and payload use Commonware's codec, and the [vectors](../commonware/epochs/vectors/terms.txt) fix the bytes. A block above genesis with a payload of more than max-payload bytes does not decode. There are three kinds of item, with the first byte 0 for a post, 1 for a ready mark and 2 for a change, and a block holds at most one change.

| Item | Fields | Signed by |
|-|-|-|
| post | index i, key pk | Sign(i, kind 5 on pk) |
| change | sequence number, and for each next member its identity with a key or none | a list of T signatures of kind 6 on the digest c |
| ready mark | position j in the recorded change | the key that the change lists at j, on message(dom, j, kind 7 on c) |

    c = H("simplex-lists/data", 1 || u64(sequence) || entry_0 || entry_1 || ...)
    entry = id || 0,  or  id || 1 || pk        (id is the identity digest)

Where bytes for a service go with each key, a post also carries the next key's signature on the same message. This signature fails under a [blank](definitions.md#blank-keys) key. The operator refuses a genesis that lists a blank key. No identity key signs an item, so a member approves a change only after it has learned from each named party, outside the chain, that the listed key is its own. Its node refuses a number more than one above the height of its newest final block (Approve, section 5), since a recorded change with the largest number and a missing ready mark would [bar all later changes of the term](../commonware/attacks/tests/epochs/members.rs). [Table B of the proof](../proofs/simplex-lists.md#8-inputs-of-the-parts-with-no-code) lists in full the tests made before an approval, with the duties that the crate leaves to operators and hosts, and it binds also where this specification says less. Among them, each party that a change lists with a key, the approver included, confirms this key for the running domain and can withdraw it, and an approval is sent only under the domain for which the tests were made, and only if no listed key has been withdrawn. A change is one example of a membership rule; another chain may take its members from stake or a contract.

## 3. The state and the test of a block

The state after a block holds the term (K and dom for the next height, and the first epoch of K), a posted key or none for each member, and the recorded change with its ready marks, or none. It also holds the extra bytes of K, of each post and of each mark. After genesis and after a turn it holds the new term with the extra bytes of its K and nothing else, so the block of a turn gives the whole state.

```text
ApplyItem(state, item):
 post:   refuse unless i < N, member i has no post, the first signature passes under the key of i in K,
         and a second one stands exactly where the chain asks for it and passes under the posted
         key; record pk
 change: refuse unless it has 4 to max-members entries, each identity outside K has a key,
         its number exceeds the recorded one, and check(K, dom, kind 6 on c, T, list) holds;
         record it with no ready mark
 ready:  refuse unless the recorded change lists a key at j, j is not marked,
         and the signature passes; mark j

NextCommittee(state, e), for the last block of epoch e:
 1. the recorded change is ripe if each key that it lists is marked ready
 2. names ← those of a ripe change; else those of K, if R > 0 and e + 1 ≥ first epoch + R;
    else return none
 3. the key of a name is the one that a ripe change lists, else its post, else its key in K;
    its extra bytes are those of its mark if a ripe change lists a key, else of its post, else those in K
 4. a key is carried if K lists the same key for the same identity
 5. return none if more than f keys are carried (f of K); else return the names with their keys

Step(state, parent, block):
 1. refuse unless the header follows the parent's, and the block has at most max-items items,
    and none in the last W heights of an epoch
 2. at a last height: refuse unless its committee, extra bytes included, is NextCommittee(state, epoch);
    return the new term on a turn, else the same state
 3. else refuse a block that names a committee or holds more than one change; apply the items
    in order, and refuse the block if one of them is refused
```

A validator notarizes a block only if Step passes on the state of its parent, which is the inline mode of Commonware's marshal. On a chain with a form, Step also refuses a block that holds a post or a mark whose extra bytes the form finds malformed, or that fails the form's own tests, and a node refuses such an item in a message. A leader fills its block with the valid items that it has received, and runs Step on it too, since Simplex does not ask a leader to verify its own proposal.

Keys are carried for liveness. If a new key had to stand in every place, even where nobody holds one yet, then [f slow honest members and f corrupt members that fall silent](../code/calc/security/attacks-lists-terms-rules.py) would [stop the chain permanently](../commonware/attacks/tests/epochs/posts.rs). With at most f keys carried, each turn replaces at least f + 1 honest keys, or retires their holders. The cap counts a key only under the same identity, so Approve refuses a change that lists a running key under another name.

Keys may repeat. A rule against repeats would [let a corrupt member copy an honest post](../code/calc/security/attacks-lists-terms-rules.py), [post it first and so bar it](../commonware/attacks/tests/epochs/posts.rs), leaving the honest member on its old key. A member that lists another member's key is corrupt, and the index in each message prevents it from reusing that member's votes. The bounds therefore count members, not keys, and a member that lists a weak key, one under which others can sign, also counts as corrupt. A service that cannot tolerate equal keys takes the option on addresses, where the signature under the posted key keeps such a copy out of each committee. The option tests no change, so a service that reads keys from a recorded change that is not ripe must still tolerate a copy there. Where posts carry one signature, a corrupt member can still [post a copy of an offered key](../commonware/attacks/tests/epochs/posts.rs). If a turn then seats the copy without listing this key for its holder, Approve refuses the key for the holder, who must offer a new one. A node that missed that turn keeps a recorded or marked offer until it has caught up. For a node outside the committee that the members no longer admit, a newcomer or a removed member, the operator destroys the key store, so that the node offers from an empty one.

Ready marks [serve progress](../code/calc/security/attacks-lists-terms-rules.py) first: a change waits until each honest holder of a listed key follows the chain. They also tell a node that skips turns whether its offered key may have been seated (Joining). Where bytes go with keys, only the mark ties them to a listed key, since c does not cover them.

## 4. What a node keeps

The *key store* holds three seeds: the running key, the next key with the domain in which it was drawn, and a key that was offered for a change or for genesis. It also notes the height of the turn that the keys have reached, whether the running key may have voted in that term, and whether the offered key has signed a ready mark in it. It stays out of backups. The *chain store* holds blocks, Simplex's record of votes, the state, the term before with the node's own attestation, and each attested turn. The key store takes 16 fresh bytes at the first start, and each part of the chain store that the node opens carries them in its name, so a new key store opens an empty chain store, while a service names its own stores. The key store notes the digest of genesis in the write in which it first reaches a turn above genesis, and the digests of genesis and of the node's identity in the write in which it first seats a key, draws one or notes a ready mark. The chain store notes the digest of genesis. A node that finds another identity or genesis in a store does not start. [The crate keeps the key store in two files](../commonware/epochs/src/store.rs), each with the number of the write, these bytes, the two digests, the record and cSHAKE256 of all these under the label simplex-terms/keys, and writes the older file first. Both files have a fixed size and are written in place, each write goes to both, and a start writes the record again, since a crash between the two leaves one old copy. A key counts as erased only once both files are written without it, and only on storage that overwrites in place. A write is on disk before the step that follows it. Whoever can write either store counts as corrupting the member, since neither has a keyed check: [a planted next key is posted under the true key, and a cut record gives a second vote](../commonware/attacks/tests/epochs/restores.rs) ([definitions](definitions.md)).

A node forms each key that it posts or offers by Draw, from 64 fresh bytes, which it overwrites at once. The record is that of the key store, with the running, next and offered seeds, the secrets beside them and the notes. All parts have fixed lengths.

```text
Draw: (seed, secret) = the first 64 bytes of cSHAKE256, under the label simplex-terms/seed, on
      fresh bytes || record || id || digest(genesis) || digest(newest final block)
```

The first 32 bytes are the seed of the vote key, and the other 32 are the secret of a service, if there is one (section 8). With raw bytes as seeds, a source that repeats two terms apart would bring back an erased key, which the cap on carried keys does not see, and the same bytes at two members would give them one key ([test](../commonware/epochs/tests/repeats.rs)). With Draw, bytes that repeat give new keys unless record, name and block repeat too, and known bytes show no key while a seed of the record is unread.<sup>[proof (Lemma 0)](../proofs/simplex-terms.md#1-the-model)</sup>

Each store holds a counter. A node raises both to one above the counter of the key store, that of the chain store first, before each start of an engine, including after a restart, at a turn, and at a fixed interval while its key store holds a running key. At each raise the key store also notes the running epoch, if a record of the node's votes in it is on disk. A node with a running key opens this record before the raise that precedes its engine, so the epoch is noted before the first vote. Without this note, a member whose record of votes was lost [in view 1 of an epoch](../code/calc/security/attacks-lists-terms-limits.py), before the first raise, kept its key and signed two blocks, and on Freshet's chain [a forgery passed](../commonware/attacks/variants/freshet-late-note.out); with it [the key is erased](../commonware/epochs/tests/turns.rs).

```text
Settle(K, turn):
 1. if the keys have reached a higher turn, change nothing; the node signs nothing in this term
 2. the held key that K lists for this identity, if any, moves to the running slot
 3. erase an earlier running key unless K lists it for this identity, and a next key that was drawn under
    another domain
 4. if the turn lies above the noted height, clear the notes on a ready mark and on votes; note the
    height of the turn; note that the running key may have voted if an engine starts next (Pass, a
    start of the node); steps 2 to 4 are one write
```

Step 4 clears the notes only on a turn above the noted height. If each turn cleared the note on votes, T known keys could [attest a header at the height of their own term's turn](../code/calc/security/attacks-lists-terms-limits.py), and a member whose machine nobody had entered, after halting and coming back on an empty chain store, voted twice. With the rule [it erases its key](../commonware/epochs/tests/entry.rs).

## 5. The steps of a node

```text
OnFinal(block), for each final block in order, with the i, K, dom and term of the state before it:
 1. wait while the node waits for Pass; state ← Step(state, newest final block, block); take the
    first finalization held at or above the block's height inside its epoch, going up by parent
    digests; if there is none, wait, and ask peers for one of the epoch's last height that passes
    Check and whose payload is the digest of the header of a block of this height; drop any other
    answer. If Step refuses, a held block above does not name the one below as its parent, or the
    finalization names another epoch or another block: stop the engine and end the signing key,
    mark the chain store as dead with the duty to ask for the turn, end each secret of a service,
    ask peers for a turn that the client's Turn accepts in the term that the node is in, above the
    turn of that term, Settle on it, and halt
 2. if the block is a turn, or a setting of the node names this height: a ← Sign(i, kind 3 on the header)
 3. if it is a turn: stop the engine; store the state, the old term and a; raise the
    counters; drop the signing key, and keep its seed; send a to all; wait for Pass
 4. else store the state if it changed or the epoch ended; send a if there is one;
    at a last height, start the engine of the next epoch
 5. acknowledge the block to marshal

Pass, once the node holds valid attestations of the turn from T distinct indices under the
old domain, one for each index, and Assemble(K, T, ...) gives a list, for the old K and its quorum T:
 1. store the turn: header, list and committee
 2. Settle(new K, turn)
 3. start the engine of the next epoch, as a voter if a running key is held

Duties, in a term that the node has entered:
 1. if a change is recorded or a forced turn is due, and member i has no post:
    Draw one next key for the term (section 4), store it, and send its post
 2. if the recorded change lists the offered key for this identity: note the ready mark in
    the key store, then send it
 3. repeat each own item until a final block holds it

Approve(change), on the call of the operator, who makes the other tests of Table B:
 1. refuse if the node waits for Pass or holds no running key, or if ApplyItem would refuse
    the change for its entries or its number
 2. refuse if the number lies more than one above the height of the newest final block, if K lists
    a key of the change under another identity, or if the change lists for this identity a key
    other than the offered one
 3. return dom, i and Sign(i, kind 6 on c)

OnTurn(header, list, K'), from a peer:
 1. let dom be the domain that the node is leaving if it waits for Pass, else the one it is in;
    drop the message with no blame unless header.dom = dom
 2. block the peer unless Check(K, dom, attest(header.height, digest(header)), T, list) passes, for the committee K of dom and its quorum T,
    and next = D(K')
 3. if it is the turn that the node waits on: Pass
 4. else if the node waits on no turn and OnFinal has not reached the height of header: ask for the
    finalization of the epoch's last height
 5. else the node is on a false branch: stop the engine and end the signing key; unless it waits
    on a turn, mark the chain store as dead with the duty to ask for the turn; end each secret of a
    service; Settle(K', header); mark the chain store as dead with no such duty, and halt
```

All parties pass a turn only on T attestations: members who stay, newcomers, followers and clients. This is *strict entry*. A member who leaves goes on serving blocks and turns.

Simplex accepts any digest as the root of an epoch and any scheme for its voters, so [the proof](../proofs/simplex-terms.md#2-a-node-plays-the-game) rests on the following duties of a node:

1. The engine of an epoch starts from the last block of the epoch before, which the node has taken as final, or from genesis. One engine runs at a time, and each epoch has a record of votes of its own.
2. Its voters and domain are those of the newest turn that the node has passed. No engine runs under a domain after the node has taken the turn that ends it.
3. The payload of a proposal is the digest of the block's header. A node takes one block at a height, and a conflicting finalization for a height that it has passed changes nothing. It takes a block, waits and asks its peers, or halts, as step 1 of OnFinal says.
4. A member attests only a header that it has taken as final and that names the domain under which it signs, and one header per height.
5. The node erases a key only by Settle, by the rule on restarts, by a walk from a trusted turn and by a new offer, which replaces an earlier one, never on a timer. After a fault in signing, no vote key of the process signs again.
6. A node starts under one name and on one genesis. The stores refuse a start under another name or genesis (section 4). A key store that names no owner yet takes the chain on which it first reaches a turn above genesis, and the name and chain under which it first seats, draws or marks a key, also wrong ones, and a first key in it then serves no other.

**Leaders.** The leader of view v in epoch e is member (e + max(v, 2)) mod N, so the leader of an epoch's first view leads the second too. A fresh engine skips a leader that it has not heard yet, and by the third view it has heard each member that is on time.

**Restart.** A node resumes after its newest acknowledged or stored block. It waits for Pass if the turn of the stored term is not genesis and is not stored, and else runs Settle on this turn and starts the engine. If the chain store is empty (it is emptied whole, with its blocks and finalizations), or its counter is neither that of the key store nor one above it, or the noted epoch is above the one that the node resumes, or is this one and has no record of votes, then the record of votes is lost or old, and the node first [erases a running key that may have voted](../commonware/attacks/tests/epochs/restores.rs) and clears the noted epoch. If the counters failed the test, it then sets both to one value above both. A posted key then gives the member its place back at the next turn, and without one it needs a change. A node with no running key keeps a record of the epoch apart from that of its own votes. After a halt a node starts on an empty chain store, with its key store. A node that has lost its key store starts on an empty chain store too. A start on a dead chain store makes the test of the counters, with its erasure, and runs no engine. If the mark bears the duty to ask for the turn (step 1 of OnFinal, or step 5 of OnTurn cut short), the node then [asks for the turn again and runs Settle on it](../commonware/epochs/src/node.rs). A node that T keys have misled, and that crashes inside a halt before this mark, can keep its key until it starts on an empty chain store. The first key of a node is put into an empty key store before the first start, and each other copy of its seed is destroyed. An offered key is not replaced while a recorded change or the committee in office lists it for this identity, nor in the term in which it signed a ready mark.<sup>[proof (Lemma 3)](../proofs/simplex-terms.md#3-restarts)</sup>

**Catching up.** A node learns the voters of epoch e + 1 only from the final last block of e. It holds messages of epoch e + 1 for its next engine. On traffic of a still later epoch, on an attestation at or above its epoch's last height, and in each interval, it asks peers for that block's finalization. The request stands until it is met, so each node sends a few small requests for each timeout, and can fetch the last block of an epoch twice. After a time with no new block it also asks one peer for the first turn above its term's start. A node that waits for Pass then asks instead for the first turn at or above the height of the turn that it waits on, and sends its stored attestation, if any, to all again. The [proof of progress](../proofs/simplex-progress.md#1-the-model) rests on its own rules for the engine, on timers within its bounds, on the request in each interval, and on a node that fetches the blocks of an epoch and passes a turn faster than the chain can run an epoch. Its bound on turns at epochs of practical length also needs all certificates for the next engine to be held, which the code, with one bounded queue for each channel, [does not keep against a corrupt member](../proofs/simplex-progress.md#1-the-model).

**Joining.** A newcomer walks by the client's Turn from genesis, or from a turn of its own launch that its operator trusts and that a later turn has followed, takes a turn only above the height that it has reached, keeps each turn and runs Settle on it (first of all on genesis, then on a trusted turn, and if the trusted turn lies above the term that its keys had reached, it erases, before Settle on that turn, an offered key that signed a ready mark in that term unless the trusted turn lists it for this identity, which can cost it a place in a recorded change), fetches the block and the finalization of the newest one, checks both against its header, stores the state before any block, finalization or record of votes, and starts there. A walk runs only while the chain store holds no state, after the erasure of the rule on restarts, and the node runs Settle once more before its first engine starts. A walk from genesis that ends with no later turn starts at genesis, which has no finalization. Else the block must have the digest of the newest turn, and the finalization must name this digest and the epoch of the turn's height, and pass Check on its finalize body under the domain, the committee and the quorum T of the term that the turn ends. If no peer gives them, it looks for later turns again, and from then on it also asks the members that the newest turn names and those of the term that it ends for its block and finalization, and keeps their late answers. It keeps from each peer one late answer with no block that shows a turn above the newest, and one late answer with a block, which it tests as the block and the finalization of the newest turn. A peer that answers in time that it has no later turn, while one exists, [leaves the newcomer in an old term](../code/calc/security/attacks-lists-terms-limits.py), where the first limit below applies until it has caught up. Silence ends no walk, and a block that is held back does not hold one ([tests](../commonware/epochs/tests/entry.rs)). A newcomer may also fetch each block from genesis on.

## 6. Messages beside consensus

| Message | Fields | Rule of the receiver |
|-|-|-|
| item | scope, item | The scope is dom, or H("simplex-lists/data", 3 \|\| dom \|\| c) for a ready mark. Another scope is dropped with no blame, and a false signature in scope blocks the sender. Posts and marks count only from their signer. |
| attest | height, digest, index, signature | It is checked against a header that the node has taken, and one on another header is dropped with no blame. Four that come early are kept for each member, at rising heights and from that member only. |
| want | height, flag | The answer is the first stored turn above the height, with its finalization and block if the flag is set; else the attestations of a turn that waits, if there is one, and then nothing. A peer gets eight answers per interval. |
| turn | header, list, committee; finalization and block, or none | OnTurn |
| nothing | height | It ends a walk once all peers in a row have shown nothing new. One that comes late, or from a peer that has let a request at this height lapse, counts after a second round. Silence ends no walk. After two silent rounds above a turn, the walk also asks the members on both sides of this turn in one round, which the first timely nothing ends. |

## 7. Costs

A turn puts N posts and one committee into blocks, and each member sends its post (5,315 bytes) and its attestation (3,370 bytes) to all, in [the encoding of messages](../commonware/epochs/src/wire.rs). The table gives bytes, from [the encodings of lists](simplex-lists.md): 200 for a header, 2 + 2,000 N for a committee, 2 + ⌈N/8⌉ + 3,309 c for a list of c signatures and 16 for the two views of a finalization. In blocks a post takes 5,266 bytes and a committee of fewer than 128 members 2 + 1,984 N, with identities of 32 bytes. [A script](../code/calc/chain/clients.py) computes the rows for clients.

| N | 4 | 10 | 25 | 37 | 64 |
|-|-|-|-|-|-|
| a client's first read: trusted turn, committee, one header | 18,348 | 43,585 | 106,677 | 157,150 | 270,715 |
| a later header of the term, on a finalization | 10,146 | 23,383 | 56,475 | 82,948 | 142,513 |
| the same, on f + 1 attestations | 6,821 | 13,440 | 29,987 | 43,224 | 73,008 |
| a turn, for a client | 18,132 | 43,369 | 106,461 | 156,934 | 270,499 |
| a turn, in blocks | 29,002 | 72,502 | 181,252 | 268,252 | 464,002 |

Inside an epoch a block follows its parent after two link delays. The first block of an epoch takes three, since it waits for the finalization of the last one, and the first block of a term takes four, since it also waits for the attestations.

## 8. Limits

The key counts in the first two limits are for N = 3f + 1. When N takes another value, N - 3f keys [fill the role of the one late or fresh key](../code/calc/security/adaptive-lists-old-keys.py).

- At any time, f + 1 keys complete a finalization on a skipped block. A list is completed by old honest votes on the block of a skipped view, f corrupt keys and one key that leaks late, taken together. This can [mislead a lagging node](../commonware/attacks/tests/epochs/old_keys.rs) about blocks within a term and up to the turn, or stop it until it starts on an empty chain store. It does not open a term if the late key leaks after f + 1 unexposed members have erased theirs. If the leak comes earlier, the bound of f is broken and [two turns can gather T attestations](../commonware/attacks/tests/epochs/turns.rs).
- Progress is no evidence that f + 1 honest members have erased. The f corrupt members, f carried keys and one fresh key can [run the next term](../commonware/attacks/tests/epochs/old_keys.rs) while others lag, and T newcomers can do the same while no old key is erased. A member that crashes, or shuts down before Pass, never erases.
- [A break-in lasts until a change heals it.](../code/calc/security/attacks-lists-terms-limits.py) The thief gets the running key, a stored next key and an offered key, which can outlast turns, and can [post first in each term](../commonware/attacks/tests/epochs/posts.rs). The victim recovers by withdrawing a key that it has offered, starting on an empty key store, which [opens an empty chain store](../commonware/epochs/tests/turns.rs) (section 4), [emptying each store of a service](../proofs/varve-terms.md#8-limits) and offering a new key. The chain store is empty only if the thief cannot foresee the 16 bytes of its name, so under a source that repeats or is known the operator also removes the partitions of the chain. A key store with no seed holds no secret, so this offer rests on the source alone, and bytes that repeat give the offer of an earlier new store again if the newest final block is the same, as at genesis or a trusted turn. After that, the members record a change numbered above each change that lists the old key. The victim sees the foreign post. If the thief also took the identity key, the change must name a new identity.
- A committee that shrinks can carry more than its new f keys, the cap being the old f: a committee of four that follows one of ten [can carry three of its four keys](../code/calc/security/attacks-lists-terms-limits.py). Members that approve a smaller committee must count carried keys and lasting break-ins against the new f.
- [If an adversary can keep honest posts out of blocks, stolen keys stay alive.](../commonware/attacks/tests/epochs/posts.rs) When a victim's post is dropped, its key is carried, and [if f + 1 keys are carried, no turn is valid and the term runs on](../code/calc/security/attacks-lists-terms-limits.py). The keys of corrupt members that post no new key also count, so together with f of these, either one dropped post or one honest member that cannot post is enough. If that member cannot sign at all, a new change needs a corrupt member to approve it. A claim about thefts spread over terms must therefore assume that each honest post becomes final before its epoch goes quiet and is not displaced where a chain adds such a rule, and it must also assume recovery from outside.
- Each turn must gather T attestations. [With more than f members lost at a turn](../commonware/epochs/tests/hostile.rs), the chain needs a checkpoint from outside ([play](../code/calc/security/attacks-lists-terms-limits.py)), and this specification sets out no step for it.
- [An approval stays in force for the term.](../code/calc/security/attacks-lists-terms-limits.py) A change with T approvals can be recorded at any later point in the term, and only a turn, or a recorded change with the same or a higher number, voids it. In a run with ideal signatures and four members, [a break-in at one newcomer after the approvals had left forked two clients in the next term](../code/calc/variants/lists_forms_inputs.py); the same break-in before they left did not.
- [One newcomer can hold a change back](../commonware/epochs/tests/approve.rs) by withholding its ready mark, until the members approve another ([play](../code/calc/security/attacks-lists-terms-limits.py)).
- [A change that is not ripe is lost at a forced turn,](../code/calc/security/attacks-lists-terms-limits.py) so R epochs must outlast a newcomer's walk. In the last epoch of a term there must be room for N posts.
- [A copy of a key store counts as a leak,](../code/calc/security/attacks-lists-terms-limits.py) and if an older copy is started again it [can vote twice in its term](../commonware/attacks/tests/epochs/restores.rs). [A copy of the chain store](../commonware/attacks/tests/epochs/restores.rs) can do the same until the raise after the one whose value it holds has ended, a window of one interval and the time of one raise. A copy of a key store can further [vote twice in a later term](../commonware/attacks/tests/epochs/restores.rs) that lists a key which it holds, such as its next key. Before the next step, the crate [writes the state and the counter to both of their files](../commonware/epochs/src/store.rs). The chain store is [kept or lost as a unit](../commonware/epochs/tests/turns.rs): a partial loss of an epoch's record of votes goes undetected, even if only its empty first file is left. If the record is lost in full, the loss is detected, and the node erases a running key that may have voted (section 4).
- A secret that another service holds for a term (for example the decryption key of a Varve seed) should be drawn, posted and erased together with the vote key. The node takes it from the second half of the output of Draw, which is independent of the vote key's seed as far as cSHAKE256 is a PRF. Its public half is placed in the extra bytes, which follow the key or digest in the signed body of a post or mark, and the committee in a block and its body digest. By default no rule rejects a copy of another party's extra bytes, for the reason for which keys may repeat (section 3), so the service names the place in each hash and signature. A service that cannot tolerate copies takes the option for distinct extra bytes. ApplyItem then also [refuses a post or a mark](../commonware/epochs/tests/rules.rs) whose extra bytes another name holds in the running term, has marked or, for a post, has posted, and a mark removes each post with its bytes. The chain does not test who holds the secret behind such bytes. So a copy in a post that lands first, or in a mark at any time, makes a member carry its key or keeps a newcomer out, and a carried key counts toward the cap of f.
