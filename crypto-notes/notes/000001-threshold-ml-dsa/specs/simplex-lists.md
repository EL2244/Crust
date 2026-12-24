# Lists of ML-DSA-65 votes for Simplex

This specification lays down the encodings and checks of the list scheme for those who implement a validator, an adapter to Commonware or a light client. It defines what a vote key signs, when a list is accepted, what counts as evidence, what goes into a header and which checks a light client performs. The design is explained in [the page](../ideas/chain/vote-lists.md). [The proof](../proofs/simplex-lists.md) has the theorem. The posting of keys, changes of committee and the erasure of keys are governed by [the rules of terms](simplex-terms.md). The code is split between [chain-core](../commonware/core/README.md) and [chain-scheme](../commonware/scheme/README.md).

## 1. Parameters

| Name | Value |
|-|-|
| $`N`$ | members of a committee, 1 to 1,024 |
| $`f`$, $`T`$ | $`\lfloor (N-1)/3 \rfloor`$, and the quorum $`N - f`$ |
| $`L`$ | heights in an epoch, at least 2 |
| `Sign`, `Verify` | ML-DSA-65 of FIPS 204 (Algorithms 2 and 3) with the empty context string; `Sign` is the deterministic variant, and `Verify` is false under a blank key (section 2). Public keys have 1,952 bytes and signatures 3,309 |
| `H(label, x)` | cSHAKE256 of SP 800-185 on `x`, with the empty function name and the customization string `label`, cut at 48 bytes |
| `u16`, `u32`, `u64` | a number in 2, 4 or 8 bytes, the most significant first |
| `none` | 48 zero bytes |

The empty context string lets any implementation of FIPS 204 check a vote. Each label is `simplex-lists/` followed by `committee`, `identity`, `header` or `data`.

## 2. Committees, terms and domains

A *committee* `K` is a list of $`N`$ members. Member `i`, counted from 0, has an identity `id[i] = H("simplex-lists/identity", name)` and a vote key `pk[i]`. The name is the value by which Commonware knows the participant: its public key, or the 48-byte name of [post-quantum links](pq-links.md). Members stand in Commonware's order of names, so `i` is also the index that Commonware gives a participant.

    encode(K) = u16(N) || id[0] || pk[0] || ... || id[N-1] || pk[N-1]
    D(K)      = H("simplex-lists/committee", encode(K))

A reader rejects an encoding unless $`1 \le N \le 1024`$, the length is $`2 + 2000N`$ and the identities are distinct. Vote keys are not checked for repeats, since otherwise a corrupt member could exclude an honest key by listing it first. Nor is a committee refused for a [blank](definitions.md#blank-keys) vote key, since a corrupt member could then stop a turn. `Verify` is false under such a key, at nodes and clients alike, so its place never votes ([test](../commonware/scheme/tests/blank.rs)). A member that lists another member's key is corrupt, and [the index in each message](../commonware/attacks/variants/votes-no-index.out) prevents it from using that member's signatures. This specification does not bind a vote key to its identity. The rule by which the chain admits members must do so, or [evidence may name a party that never chose the key](../commonware/attacks/tests/votes_clients.rs).

A *term* is a run of epochs under one committee. (Commonware also says term for a run of views under one leader, which this text does not use.) A term starts at a *turn*, a header that names its committee: genesis, or the last header of an epoch. The *domain* `dom` of a term is the digest of this header.

## 3. Signed messages

Member `i` of the term with domain `dom` signs

    message(dom, i, body) = "simplex-lists" || dom || u32(i) || body

A body consists of a kind byte followed by fixed-width fields, of which only the last may vary in length, so no two statements share a message.

| Kind | Statement | Fields after the kind byte |
|-|-|-|
| 0 | notarize | `u64(epoch)`, `u64(view)`, `u64(parent view)`, payload |
| 1 | nullify | `u64(epoch)`, `u64(view)` |
| 2 | finalize | as for notarize |
| 3 | attest: this header is final | `u64(height)`, digest of the header |
| 4 | an item of the application | `u64(height)`, digest |
| 5 | post: my key for the next term | public key, then any bytes that the chain binds to the key |
| 6 | approval of a change of members | digest of the change |
| 7 | ready: a new member holds its key | digest of the change, then any bytes that the chain binds to the key |
| 8 to 10 | reserved for a signer beside consensus | a digest |
| 11 | finalize with a seed | `u64(epoch)`, `u64(view)`, `u64(parent view)`, seed (32 bytes), payload |
| 12 to 15 | reserved for [Freshet](freshet-bytes.md#2-what-identity-keys-sign) | given there |

Kinds 0 to 2 are the votes of Simplex, and the payload is the digest of the block's header. A chain that uses [Varve seeds](varve.md), a shared seed for any view that has a row in a public table, may substitute kind 11 for kind 2. Kind 11 then counts as a finalize vote in all rules below, the test of conflict ignores the seed, and no vote key signs or accepts kind 2. A validator signs nothing but the seed it has opened for the view, or 32 zero bytes when the chain has no row for that view, and the votes of a finalization agree on both seed and payload, so the light client's check `Finalized` ([section 7](#7-the-light-client)) then takes the seed as an extra input. Finalize votes that sign a seed are an option of this specification with no code. [Table A of the proof](../proofs/simplex-lists.md#8-inputs-of-the-parts-with-no-code) gives the inputs of its steps. [Table B](../proofs/simplex-lists.md#8-inputs-of-the-parts-with-no-code) gives the inputs of the duties below that the crates leave to hosts and applications. Both tables bind, also where this file says less.

    SignBody(sk, dom, i, body):
    1. if sk is erased or this process has stopped signing, return none
    2. m = message(dom, i, body)
    3. if a signature on m under this key is remembered, return it
    4. s = Sign(sk, m); s' = Sign(sk, m)
    5. if s != s' or not Verify(pk, m, s) for the public key pk of sk, stop signing under all vote keys of this process and return none
    6. remember (pk, m, s); return s

A validator keeps these duties.
1. A vote key signs votes and attestations (kinds 0 to 3) only under the domain of a term that the validator has entered and whose committee lists this key at this index. Under the empty context string it signs only the messages of this section. A ready mark comes before the key's term, with the key's position in the change as its index, and a key's signature on its own post, where a chain asks for one, comes before its term too, on the message of the post with the member's index. Other protocols of the chain may use the key under context strings that are not empty, also before its term, and the theorem allows this. Such a protocol keeps the guard of duty 3 and the erasure of duty 5 for its own copies of the key, and must bear a key that stands at two places, which [the option on addresses](simplex-terms.md#1-parameters) keeps out of committees and not out of a recorded change that is not ripe. Its readers accept these signatures for no height after the term. [Keys that leak later can still sign for heights up to its end](../code/calc/variants/lists_forms_inputs.py "row 'T against leaks'"), so a reader that must bear such leaks asks for $`T`$ signers with the erasure of duty 5, or for a record in a block no higher than this end, whose header it has taken on $`T`$ attestations or by parent digests from such a header (section 7). The key must not serve an interface that takes $`\mu`$ or a formatted message from outside: a user of such a service at a quorum [forges a finalization with nobody corrupt](../commonware/attacks/tests/votes_clients.rs). Kind 4 names no purpose, so a chain with two streams of items must hash the purpose into the digest, or [each accepts the other's certificates](../commonware/attacks/tests/votes_clients.rs).
2. In one view it casts no two notarize votes and no two finalize votes on different proposals, and not both a nullify vote and a finalize vote. The journal of Simplex keeps this across restarts. On a chain with [Freshet](freshet-bytes.md#7-on-a-chain-of-terms), a signature of kind 12 counts as a notarize vote and a share as a finalize vote, here and in duty 1.
3. It signs by `SignBody`. A vote may be sent many times and must keep its bytes, so signing is deterministic. Two signatures on one message, of which a fault has spoiled one, [can give the key away even when both verify](../commonware/attacks/tests/votes_faults.rs). Steps 3 to 5 keep such a pair from leaving, and a machine that faults must not go on signing. In the code the identity keys of [chain-links](../commonware/links/README.md) stop too. Other identity keys, such as Ed25519 keys, neither read nor set the mark, so the host must stop them, and must stop the vote keys after a fault that such a key reports. Steps 3 to 5 do not catch a fault, lasting or injected twice, that [spoils both runs alike and leaves the signature valid](../commonware/attacks/tests/votes_faults.rs), on a message that is no longer remembered, as after a restart (measured for a lasting fault in the nonce: the key was recovered from the seventh such signature). A lasting fault in $`\mu`$ spoils the signature and is caught by the check of step 5.
4. It attests a header only after it has accepted this header as final, and under the domain that the header names.
5. It erases a key when [the rules of terms](simplex-terms.md) say so, in memory and in each stored copy of the seed.

## 4. Lists

A *list* of `count` signatures on one body, over $`N`$ members, is

    u16(N) || bitmap || sig[1] || ... || sig[count]

The bitmap has $`\lceil N/8 \rceil`$ bytes. Member `i` is bit `i mod 8` of byte `floor(i / 8)`, the least significant bit first. The signatures follow in the order of the members.

    Check(K, dom, body, count, list):
    1. refuse unless count <= N, the length is 2 + ceil(N/8) + 3309 count, and list starts with u16(N)
    2. refuse unless exactly count bits are set, all below N; let i[1] < ... < i[count] be their places
    3. for j = 1 to count: refuse unless Verify(pk[i[j]], message(dom, i[j], body), sig[j])
    4. accept

    Assemble(K, count, votes):
    1. refuse an index of N or more, an index that repeats, or fewer than count votes
    2. return the list of the count votes of lowest index

A *certificate* is a list with `count` $`= T`$. Any $`T`$ valid votes on one body can therefore be assembled into a certificate, and its size depends only on $`N`$.

| $`T`$ of $`N`$ | 3 of 4 | 7 of 10 | 17 of 25 | 25 of 37 | 43 of 64 | 67 of 100 |
|-|-|-|-|-|-|-|
| bytes | 9,930 | 23,167 | 56,259 | 82,732 | 142,297 | 221,718 |

An *attestation list* is a list on an attest body, with `count` from $`f + 1`$ to $`T`$. A server cuts a longer list by keeping its first signers.

## 5. Evidence

Two votes *conflict* if they have the same epoch and view and are two notarize votes or two finalize votes that differ in parent view or payload, or a nullify vote and a finalize vote.

    Evidence(K, dom, i, body1, sig1, body2, sig2):
    1. refuse unless i < N and the two votes conflict
    2. accept if Verify(pk[i], message(dom, i, body1), sig1) and Verify(pk[i], message(dom, i, body2), sig2)

Anyone who holds the turn of the term can run this check, with `dom` its digest and `K` the committee it names. Evidence shows that the key signed twice, but not when. A key that leaks after its term [can frame its former holder](../commonware/attacks/tests/votes_clients.rs), so a chain acts on evidence only within a bound of its choice. In [a model](../code/calc/variants/lists_forms_inputs.py) with ideal signatures, four members and a bound of two heights, a late key names an honest member within the bound under every rule, and never past it. Simplex may report a pair before it has verified the votes ([simplex/types.rs:1649-1653](https://docs.rs/crate/commonware-consensus/2026.10.0/source/src/simplex/types.rs#1649-1653)), so an application runs this check before acting on a report; otherwise [a thief of a member's link key can have that member named](../commonware/attacks/tests/votes_blame.rs). Attestations are outside this check, so [a fork through a false turn leaves no such pair](../commonware/attacks/tests/votes_clients.rs). Freshet's votes of kind 12 and its shares also have no form of evidence here.

A chain on [the rules of terms](simplex-terms.md) may add a second form of evidence, with headers as witnesses: two attestations under `dom` on different headers that both name `dom`, where either the two headers have the same height, or one is a turn and the other is higher or also a turn. [Proposition 8 of the proof on terms](../proofs/simplex-terms.md#5-attestations) covers this form, which has no code. The proposition relies on one block for each height and on the rule on restarts, both duties under the rules of terms; under duty 4 of this file alone, a misled member may attest two competing headers.

## 6. Headers

    header    = u64(height) || parent || dom || next || body          (200 bytes)
    digest(h) = H("simplex-lists/header", h)

`parent` is the digest of the parent's header, `dom` the domain under which the block is voted, `next` is `D(K')` on a turn and `none` otherwise, and `body` is the digest of all else in the block. The digest of the header is the digest of the block. Genesis has height 0, `parent = dom = none` and `next = D(K_0)`, and its body holds a fresh random value, so that no two chains share a domain. Height `h` lies in epoch `floor(h / L)`.

    Follows(p, c):
    1. c.height = p.height + 1 and c.parent = digest(p)
    2. c.dom = digest(p) if p is a turn, else c.dom = p.dom
    3. c.next = none, or c.height mod L = L - 1

A validator notarizes a new block only if its header follows that of its parent. Which committee a turn may name is a rule of the application.

## 7. The light client

A client holds `(height, K, dom)`. It starts from a turn `z` that it trusts (genesis or a checkpoint) and an encoding of `K` with `D(K) = z.next`, at `height = z.height` and `dom = digest(z)`.

    Finalized(h, view, parent view, list):
    1. body = finalize(floor(h.height / L), view, parent view, digest(h))
    2. accept if h.dom = dom and Check(K, dom, body, T, list)

    Attested(h, a, list):
    1. body = attest(h.height, digest(h))
    2. accept if f < a <= T, h.dom = dom and Check(K, dom, body, a, list)

    Step(h, proof):
    1. refuse unless Finalized or Attested accepts h, h.height > height and h.next = none
    2. height = h.height

    Turn(h, list, encoding of K'):
    1. refuse unless Attested(h, T, list), h.next != none and D(K') = h.next
    2. (height, K, dom) = (h.height, K', digest(h))

The client reads nothing of the epochs between two turns. Honest members sign under `dom` only as members of this term, and the test `h.dom = dom` binds the header to the term, whatever its epoch. An older header is reached by parent digests starting at a turn the client has entered, or at a header it accepted on a list in the current term, down to the client's first turn and no lower ([the proof on terms](../proofs/simplex-terms.md#4-from-one-term-to-the-next)). `Finalized`, and `Attested` with $`a \lt T`$, are sound as long as at most $`f`$ members of the term are corrupt or list a key that has leaked, at any time up to the check. The bound counts members, not keys, since corrupt members may list copies of one key: [<i>f</i> copies and one leak give <i>f</i> + 1 attestations from one key](../commonware/attacks/tests/votes_clients.rs). `Attested` with $`a = T`$ remains sound whatever leaks after $`f + 1`$ members have erased keys that had not leaked, provided the bound of $`f`$ held until then. A turn therefore requires $`T`$ attestations and nothing else, and its height is not compared with earlier steps, which [late leaks may have falsified](../commonware/attacks/variants/votes-turn-height.out). A turn costs the client one header, one list and $`2 + 2000N'`$ bytes of keys.

## 8. The adapter to Commonware

One scheme object serves a whole term, for Simplex or for the aggregation engine. The message of section 3 replaces Commonware's namespace and encoding of the subject. The payload must be the 48-byte digest of the header, since clients form finalize bodies from it; the code accepts digests of any length so that Commonware's own tests run on it.

| Call of the trait | What the adapter does |
|-|-|
| `sign` | `SignBody` on the body of the subject; the aggregation engine signs attest or item bodies, as set when the object is made |
| `verify_attestation`, `verify_attestations` | `Verify` under the member's expanded key, spread over the caller's threads; each bad vote names its signer |
| `assemble`, `optimistic_assemble` | `Assemble` with `count` $`= T`$; `optimistic_assemble` first verifies the votes that are not yet verified; `assemble` gets no subject and verifies nothing, so its caller hands in votes that are verified on one body or runs `verify_certificate` on the result; else [one false vote has the honest sender of the list blocked](../commonware/attacks/tests/votes_blame.rs) |
| `verify_certificate` | `Check` with `count` $`= T`$ |
| decoding of a certificate | refuses $`N = 0`$, $`N`$ above the committee's size, a bit at $`N`$ or above, and a count other than the quorum of $`N`$ |
| `is_batchable`, `is_attributable` | false, so that votes are checked as they arrive; true |

`Verify` depends only on the key, the message and the signature, so a node may remember triples that passed and skip checking them again inside a certificate. The adapter remembers 16 such triples per member, in a separate queue for each member, and the last 16 signatures that it made. Older valid lists can push entries out, which [costs repeated checks and nothing else](../commonware/scheme/tests/scheme.rs "work_is_not_repeated"). The adapter copies a signature when it decodes one, so that the decoded value holds no network buffer.

Items of the aggregation engine bind no epoch. Here they bind the term through `dom`, and a certificate on an item is checked under the committee that made it. The engine panics if the number of members changes from one epoch to the next ([aggregation/safe_tip.rs:71-81](https://docs.rs/crate/commonware-consensus/2026.10.0/source/src/aggregation/safe_tip.rs#71-81)), so an engine on items must not run across a turn that changes $`N`$.

The engine signs under the scheme of its current epoch and keeps one certificate per height, so an engine that attests headers serves only one term. It runs until it holds the list on the turn, since that list counts only under the old domain. With an empty journal the engine starts at height 0. Genesis and the headers of earlier terms name other domains, so under duty 4 such an engine stops after its first window of heights unless its journal starts with a tip. Each node sets the tip one above the turn that starts the term.

The engine neither fills gaps nor sends certificates. Its tip can move past heights with no list ([aggregation/mod.rs:45-64](https://docs.rs/crate/commonware-consensus/2026.10.0/source/src/aggregation/mod.rs#45-64)), which is not Pass of [the rules of terms](simplex-terms.md). A node must therefore be able to fetch the list on the turn from a peer, whatever its tip. No theorem covers the progress of the engine, so a chain must not rest on it alone for this list. A dropped request can count as final ([lib.rs:171-173](https://docs.rs/crate/commonware-consensus/2026.10.0/source/src/lib.rs#171-173)), so the application keeps a request pending until the header is final. [Tests](../commonware/seeded/tests/all/attest.rs) run the engine on attestations from such tips and from others, and with requests held or dropped. The crate chain-epochs gathers attestations with messages of its own.

## 9. Test vectors

[core/vectors/lists.txt](../commonware/core/vectors/lists.txt) fixes committees, headers, one message of each kind from 0 to 7 with its signature, and lists, for committees of four with keys from fixed seeds. [The test that generates them](../commonware/core/tests/vectors.rs) checks each single signature with [three public implementations of ML-DSA](../code/common/harness/src/stock.rs), the crates ml-dsa, fips204 and aws-lc-rs.
