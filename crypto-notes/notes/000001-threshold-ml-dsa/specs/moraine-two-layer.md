# Two-layer Moraine: specification

The sections below give a precise specification of [two-layer Moraine](../ideas/aggregate/moraine-two-layer.md), which places a short outer proof over several inner ones. They cover the interface, key registration, the two relations ([inner](#6-the-inner-relation) and [outer](#8-the-outer-relation)), the encoding of an aggregate and the verification procedure. Signers run ML-DSA-65 unmodified, and the specification is written for registrars, provers, aggregators and verifiers of aggregates only. Three companion files go with it: [the extractable digest](extractable-digest.md), [the inner proof](aggregate-inner-proof.md), and [the outer proof with the shared tools](aggregate-proof-system.md). Verifying an aggregate calls for this file and the last of the three.

Some names here do not match [the page](../ideas/aggregate/moraine-two-layer.md) and [the proof](../proofs/aggregate.md). Their block of the list is called a *shard* in this file, to keep it apart from the blocks that occur in hashes and tables. The proof's string $`\mathsf{cm}`$ is renamed the *header*, its commitment $`\mathsf{com}`$ is renamed `top`, and its $`\mathsf{mh}_i`$ is renamed `md`. The name `com` is used for the commitment of an individual shard.

Conventions. *Words* are unsigned 64-bit integers. Both words and integers use little-endian byte order. In a bitmap, bit $`o`$ means bit $`o \bmod 8`$ of byte $`\lfloor o/8 \rfloor`$. Ranges written `a..b` are half-open, but a list written like `W_0..W_26` includes both ends. "Refuse" means that the call stops there.

## 1. Interface

| Call | Run by | Output |
|-|-|-|
| `Register(list, salt kind)` | anyone who holds the keys | a *header*, its identifier $`\mathsf{id}`$, and the key tables for provers |
| `Rebuild(list, header)` | anyone who holds the keys | the key tables again, or a refusal |
| `Open(header bytes, id)` | verifier | the checked header, which keeps $`\mathsf{id}`$ |
| `ProveInner(tables, messages, signatures)` | prover of one shard | an inner proof |
| `CheckInner(header, messages, inner proof)` | aggregator | the set of indices |
| `Aggregate(header, checked inner proofs with the numbers of their pair lists, parameter set)` | aggregator, with no keys or signatures | an aggregate |
| `VerifyEach(header, pair lists, aggregate)` | verifier | the accepted pairs, or a refusal |
| `Verify(header, message, aggregate, need)` | verifier | the signers' indices, or a refusal |

A *list* holds $`N \le 16{,}128`$ public keys, each with a weight. A *pair list* is a non-empty list of pairs (index, message) with strictly rising indices. An implementation may refuse an index past its largest list at once. Messages (section 4) and pair lists are checked when they are made, and no call takes a malformed one: an index listed twice would count as signed on two messages <sup>[measured](../code/experiments/attacks-moraine/variants/outer-pairs-rise.toml)</sup>. A key is any string of exactly 1,952 bytes, read by pkDecode. A *need* is "weight at least $`a`$" with $`a \ge 1`$, or "weight above the fraction $`a/b`$ of the total" with $`a \lt b`$, tested in 128-bit integers ($`a`$ has 64 bits in the first form, and $`a`$, $`b`$ have 32 in the second). Any other need is malformed.

In [the code](../code/aggregate) the calls have the same names in lower case. `verify` contains registration, Open, Verify and VerifyEach, `prove` contains the provers and CheckInner, and `reference` is a plain verifier written from these files alone.

Acceptance means the following: for each accepted pair, the key at that index signed that message, or the key is corrupt. The verifier trusts $`\mathsf{id}`$ and holds no key.

## 2. Size classes

A list is cut into *shards*. An inner proof serves one shard and has $`2^\nu`$ *slots*, of which the first 64 are *spare* and hold the digest. An aggregate covers one or four inner proofs. Each choice has two parameter sets, *small* and *fast*, and each of the twelve *systems* has a byte of its own.

| $`N`$ | $`\nu`$ | shards | keys a shard, `H` | signers an inner proof, `Hmax` | system bytes, one proof | four proofs |
|-|-|-|-|-|-|-|
| 1 to 256 | 8 | 1 | 256 | 192 | 16, 18 | 20, 22 |
| 257 to 1,024 | 10 | 1 | 1,024 | 960 | 24, 26 | 28, 30 |
| 1,025 to 16,128 | 12 | 4 | 4,032 | 4,032 | 48, 50 | 52, 54 |

Index $`i`$ lies in shard `i div H` at *offset* `i mod H`. Shard `sh` has `n_sh = min(H, N - H sh)` keys if that is positive. Put `ht` $`= 0, 0, 2`$ (the height of the tree of shards) and `bw = ceil(min(N, H) / 8)`.

## 3. Hash functions

$`H`$ is SHAKE256, as in FIPS 204. Three functions are SHA-512 in one framing. Each call hashes `B0 || head || body`, where `B0` is a label filled with zero bytes to 64 bytes and then a 64-byte key (zeros if none is named). The 8-byte head fixes the length of the body, so no padded input begins another.

| Function | Label | Head | Body | Output read |
|-|-|-|-|-|
| $`H_{\mathrm{out}}`$, trees, rounds and their key | `aggregate/outer-tree`, `-round`, `-key` | [outer proof, section 3](aggregate-proof-system.md#3-the-outer-hash) | | |
| $`H_{\mathrm{out}}`$, identifier | `aggregate/id` | u64 count of words | the header | 64 bytes |
| $`H_{\mathrm{mat}}`$, block `j` | `aggregate/matrix` | u32 `j`, u32 1 | a key's address, 8 bytes | 64 bytes; blocks 0, 1, ... give a stream of 57,936 bytes |
| $`H_{\mathrm{salt}}`$ | `aggregate/salt` | u32 count of words, u16 0, u8 version byte (`0x7d`), u8 0 | $`tr_0 \Vert \dots \Vert tr_{N-1}`$ | 56 bytes |

$`H_{\mathrm{in}}`$ is a sponge on Keccak-<i>p</i>&#91;1600, 12&#93; with 448-bit digests, written `Hash(words, dom, tag)` ([section 2 there](aggregate-proof-system.md#2-the-inner-hash)). It takes 443 bits of the list's salt in its initial state. The proof of security treats $`H_{\mathrm{out}}`$, $`H_{\mathrm{mat}}`$ and $`H_{\mathrm{salt}}`$ as random oracles, which no circuit calls. SHA-512 may also pre-hash a message's body (section 4). The theorems speak of the string $`M'`$, so that use is a caller's own call of the oracle. Circuits evaluate $`H`$ and $`H_{\mathrm{in}}`$.

| `dom` | `tag` | Use |
|-|-|-|
| 1, 2 | 1 | rows and nodes of an inner proof's trees |
| `0xd800a + 2^8 nu`; `0xd800b + 2^8 nu` | 1 | rows; nodes of a key table's tree |
| `0x1d`, `0x1e` | 0 | a shard's descriptor; a node of the tree of shards |
| `0x29` | 1 | the message digest |
| `0x20`; `0x2d` | 0 | a system's key; an inner verifier's key (no salt) |
| `0x2c` | 1; 65534 | the transcript of an inner proof; of the fold of claims |

## 4. Messages and the verification predicate

A *message* is the string $`M'`$ that FIPS 204 hashes after $`tr`$, of at most 207 bytes. It has the pure form `0 || len(ctx) || ctx || msg`, or the pre-hashed form `1 || len(ctx) || ctx || OID || digest` with a 64-byte digest under SHA-512, SHA3-512 or SHAKE256. A longer string, or one in neither form, is malformed and each call refuses it. Longer bodies are signed as digests, and then rest on that hash's collision resistance.

`words(M')` is 27 words `W_0..W_26`. Write $`M'`$ at the start of 208 zero bytes and XOR `0x1F` into byte $`\lvert M' \rvert`$. If $`\lvert M' \rvert \le 71`$, XOR `0x80` into byte 71 and set `W_26 = 0`. Otherwise XOR `0x80` into byte 207 and set `W_26 = 2^64 - 1`. `W_0..W_25` are the 208 bytes.

$`\mathsf{Vf}^-(pk, M', sig)`$ holds if ML-DSA.Verify_internal (FIPS 204, Algorithm 8) accepts and SampleInBall reads at most 264 bytes of its stream, or 136 if $`\lvert M' \rvert \ge 72`$. $`\mathsf{Vf}^-`$ sets no other limit on its loops, so Algorithm 8 ($`\mathsf{Vf}`$) accepts whatever it accepts. An implementation with the least limits of FIPS 204's Appendix C refuses a little more, and unforgeability is read for the verifier with no limit. The cut at 136 bytes lies below the least of these limits (221 bytes). An honest signature misses the cut with chance $`2^{-444}`$ or $`2^{-140.25}`$ <sup>[computed](../code/calc/aggregate/spec-numbers.py)</sup>, and a prover leaves it out.

## 5. Registration

```text
Register(list of (pk_i, weight_i), i < N; salt kind):
 1. Empty: no key.  TooMany: N > 16,128
 2. tr_i = H(pk_i, 64).  Duplicate(i, j): two equal tr
 3. Weights: a zero weight, or a total of 2^64 or more
 4. address_i = the first 8 bytes of tr_i.  SameAddress(i, j): two equal addresses
 5. read key i's 18 x 2 matrix from H_mat(address_i).  Short(i): it is short     # below
 6. salt = 56 fresh random bytes (kind "drawn"), or H_salt(tr_0 || ... || tr_(N-1)) (kind "hashed");
    sg_0..sg_6 = its words, with the low five bits of word 5 cleared; they salt every call of H_in below
 7. for each shard sh with keys: com_sh = the commitment to its key table        # inner proof, section 3
       d_sh = Hash((nu, 3, par) || com_sh, 0x1d, 0)                              # par: 7 words (inner proof, section 1), so 9 before com
    a shard with no key has d_sh = 0 (seven zero words)
 8. top = d_0 if ht = 0, else the root of the binary tree over d_0..d_3 with nodes Hash(left || right, 0x1e, 0)
 9. header = (0x7d + 2^8 u + 2^32 N) || top || salt || weights,
    where salt stands as drawn, with no bit cleared; u = 1 and the weights are left out exactly if every weight is 1
10. id = H_out("aggregate/id", header)
```

Step 7 hashes `2^22` rows for each shard that has keys, regardless of how many it has. A refusal names the least index `j` that repeats an earlier one together with the least such `i`, or the least short `i`. It does not identify a culprit. An implementation whose ExpandA bounds its draws, as FIPS 204 allows, may also refuse as Short a key whose ExpandA exceeds that bound.

*The matrix.* Cut the 57,936 bytes into 9,656 integers of 6 bytes, take each modulo $`2^{46}`$, and keep those below $`P = qq'`$, $`q' = 8{,}257{,}537`$. Coefficient `x` of entry (row `t` < 18, column `cl` < 2) is kept draw `256 (2 t + cl) + x`. Rows 0 to 15 are $`\mathbf{G}_j`$ and rows 16, 17 are $`\mathbf{G}'_j`$. The matrix is *short* if fewer than 9,216 draws are kept, which has chance under $`2^{-250}`$ <sup>[computed](../code/calc/aggregate/spec-numbers.py)</sup>.

`Open(bytes, id)` refuses in this order.
1. Malformed: a length that is 0, no multiple of 8, or above `8 (15 + 2^16)`.
2. UnknownVersion: a first byte other than `0x7d`.
3. WrongId: the bytes do not hash to `id`.
4. Malformed: a set bit among bits 9 to 31 of word 0, $`N`$ outside 1 to 16,128, a wrong length, a zero weight, `u = 0` with all weights 1, or a total of $`2^{64}`$ or more.

`Rebuild` runs the steps of Register with the header's salt in step 6, and refuses (OtherHeader) unless the result is the same header. It thus restores a prover's tables and audits `top`, for either kind of salt. It takes no identifier: an auditor of $`\mathsf{id}`$ first runs Open on the header under this $`\mathsf{id}`$, and obtains the intended list from a source of its own. Without that list, or without Open under the identifier, a false identifier passes the audit <sup>[measured](../code/experiments/attacks-moraine/tests/callers.rs)</sup>. The header does not record the kind of salt. A holder of the list recognises a hashed salt by recomputing it, as an auditor must where the application fixes this kind. A drawn salt cannot be tested: a constant salt passes Rebuild, and Register with a hashed salt detects it <sup>[measured](../code/experiments/attacks-moraine/tests/callers_lists.rs)</sup>.

## 6. The inner relation

*Statement:* a shard's commitment `com`, a bitmap of $`2^\nu`$ bits with weight `cnt`, $`1 \le`$ `cnt` $`\le`$ `Hmax`, the messages `M'_1, ..., M'_cnt` of the set offsets in rising order, and the 10,272 *digest words*.

*Witness:* for each set offset, a tuple $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$ with its digits $`\mathbf{X}_j`$, and a remainder for each coefficient of the digest.

*It holds* if each tuple encodes a signature that $`\mathsf{Vf}^-`$ accepts under the key at that offset and its message, and if, over $`R_P = \mathbb{Z}_P[X]/(X^{256}+1)`$,

```math
\mathsf{D} + \mathbf{F} = \sum_j \mathbf{G}_j \mathbf{X}_j , \qquad \mathsf{D}' + \mathbf{F}' = \sum_j \mathbf{G}'_j \mathbf{X}_j
```

on the 107 entries in use. Here $`(\mathsf{D}, \mathsf{D}')`$ is the value that the digest words show, and the remainders $`(\mathbf{F}, \mathbf{F}')`$ have coefficients in $`[0, 4{,}195{,}894]`$. The [digest's specification](extractable-digest.md) defines digits and entries, and [the inner proof, section 2](aggregate-inner-proof.md#2-slots) places them in bits.

*Bytes of an inner proof:* the shard's number (1 byte), the bitmap ($`2^\nu/8`$ bytes), `com` (113, 225 or 225 words), the `ht` siblings of its path to `top` (7 words each, lowest first), the digest words and the proof's words. The lengths are 696,473, 819,905 and 1,001,377 bytes <sup>[computed](../code/calc/aggregate/spec-numbers.py)</sup>.

## 7. How messages are named

For one inner proof:
- The *message table* has $`2^\nu`$ rows of 27 words. Rows 0 to 63 hold `words(M'_1)`, row `63 + a` holds `words(M'_a)` for $`1 \le a \le`$ `cnt`, and later rows are zero.
- The *code* cuts `M'_1, M'_2, ...` into longest runs of equal messages. A run of `rl` messages of `L` bytes gives the word `rl + 2^16 L`, then the message in `ceil(L/8)` words, filled with zero bytes.
- The *message digest* is `md = HashCounted(code, 0x29, 1)`, seven words. No circuit computes it.

The code determines the messages and their table uniquely, so it is treated as part of the statement, and `md` represents it. The inner transcript and the fold absorb `md` before their first challenge. The message table is read once, at a point drawn by the inner proof, and that evaluation is a deferred claim.

## 8. The outer relation

An inner verifier ends with six *claims*, each an evaluation of the multilinear extension of a table: five on fixed tables and one on the message table. The outer circuit for `k` inner proofs (1 or 4) has this statement.

| Words | Content |
|-|-|
| 0; 1 | 1; 65535 |
| 2..9; 9..16 | the system's key; `top` |
| 16..23; 23..32 | `sg_0..sg_6`; zeros |
| 32..(36 + 4 NV) | the accumulator: coordinates `NV - 1` down to 0 of a point, then a value, four words each |
| then, for each `c < k` | the `ht` binary digits of shard `sh_c` (one word each, lowest first), the bitmap ($`2^\nu/64`$ words), `md_c` (7 words) |

The witness holds, for each `c`, `com_c`, its path, the bits of the count `s` of used slots, the digest words, the inner proof and the value of the claim on the message table, and it holds the words of the fold. The circuit states:
1. Word 1 is 65535.
2. For each `c`, the descriptor of `com_c` climbs to `top` along the digits of `sh_c`, under the statement's salt.
3. For each `c`, the inner verifier accepts on `com_c`, the statement's bitmap and `md_c`, and the digest words.
4. The accumulator is the fold of the `6 k` claims ([outer proof, section 8](aggregate-proof-system.md#8-the-fold-of-claims)).

The digest words stay in the witness. The reduction reads them by extraction.

## 9. An aggregate and its verification

An aggregate is the system byte, `k` *entries*, the accumulator's free words and the outer proof. An entry is the byte `sh + 16 pl` and a bitmap of `bw` bytes. It names pair list `pl` and the indices `H sh + o` for its set bits `o`. The accumulator takes 172 words, or 180 at $`\nu = 12`$. The longest aggregate of a class has `80,261`, `82,597` or `84,165` plus `4 bw` bytes: 5 bytes for the system and the heads of four entries, and 8 for each of [10,032, 10,324 or 10,520 words](../code/calc/aggregate/spec-numbers.py).

```text
VerifyEach(header, pair lists, bytes)  and  Verify(header, M', bytes, need):
 1. Unsupported: a header of another version; a malformed message, pair list or need (sections 1, 4); no pair list or more than four; a listed index >= N
 2. Length: no byte, or more than the longest length.
    Proof: the first byte is no system byte of the header's version and class. It fixes k.
 3. Length: the rest does not hold k entries and whole words
 4. Bitmap, for any entry: shard sh has no key, a bit from n_sh on is set, no bit is set,
    or more than Hmax bits are set
 5. Verify: Cover if some pl is not 0; BelowNeed if the weight of the union of the entries misses the need
    VerifyEach: Cover unless each pl names a pair list, and the indices of each pair list
    are the union of the indices of the entries that name it
 6. Proof: fewer words than the accumulator takes
 7. for each entry c: take its messages from the pair list that it names (Verify: M' for each index);
    compute md_c; fill its bitmap with zeros to 2^nu bits
 8. build the statement of section 8, with the accumulator's fixed coordinates (outer proof, section 8)
 9. Proof unless OuterVerify(system, id, statement, proof) accepts                    # outer proof, section 7
10. Proof unless Tab(point) + Msg(point) = value, for the accumulator (point, value)  # outer proof, sections 6, 8
11. return the pairs (VerifyEach), or the union of the indices (Verify)
```

A verdict depends only on the call's arguments and on the systems that the verifier holds. A verifier that does not hold the system named by the first byte refuses (Unsupported) after step 5 or 6. An implementation with fast evaluators for steps 7, 9 and 10 should test them once against the plain definitions, and hold no system whose test fails.

## 10. Proving

- `ProveInner` takes 1 to `Hmax` signatures of one shard that pass $`\mathsf{Vf}^-`$, with one message for each index.
- `CheckInner` takes one message, or a pair list of which it reads the pairs of set offsets alone. It serves no header of another version, which is refused first (`prove` returns a fault when it makes the aggregator). It refuses Unsupported for a malformed message or pair list, then Length, then Bitmap as in step 4, then Cover for a set offset with no message. It refuses Proof unless the path leads to `top`, the inner verifier accepts, and all six claims hold.
- `Aggregate` takes one to four checked inner proofs, which may overlap, each with the number of its pair list. It forms the pair lists from the messages on which the proofs were checked. It refuses a proof checked under another identifier, a number above 3, a number that is left out below a used one, and two proofs under one number that give an index two messages. It takes `k = 1` for one proof, and otherwise repeats the last proof up to four. It verifies its output.

An entry serves one shard and one pair list, so a set of pair lists fits in one aggregate exactly when the sum over pair lists and shards of `ceil(count / Hmax)` is at most 4. Aggregates do not merge again, and their bytes are not unique <sup>[measured](../code/experiments/attacks-aggregates/tests/two_layers.rs)</sup>.

No theorem covers the provers or `CheckInner` on the built inner hash, so only `Verify` and `VerifyEach` establish who signed. The spare slots also run SampleInBall on the first message, and miss the cut with the same probability. A prover can then set a hint bit in them, which changes their $`\tilde{c}`$ and nothing else.

## 11. What the caller must ensure

1. The verifier obtains $`\mathsf{id}`$ from a source that it trusts to have run Register on the intended list, and selects it by its own rule, which for quorums is that of item 13. The need, and the keys or names that it reads for returned indices, belong to the same list and are looked up together with $`\mathsf{id}`$. If $`\mathsf{id}`$ comes from the sender, an attacker's keys pass for two honest names. If the need or the names come from another record, one corrupt key meets the need or an honest name is credited. Each of these is refused when this duty is met <sup>[measured](../code/experiments/attacks-moraine/tests/callers.rs)</sup>. Only a party's own call of `Verify` or `VerifyEach` counts: a verdict taken from the sender credits honest names whose keys did not sign <sup>measured: [test](../code/experiments/attacks-moraine/tests/callers.rs), [output](../code/experiments/attacks-moraine/variants/callers-duties.out)</sup>.
2. The application fixes the kind of salt. A drawn salt is uniform, serves one list, and comes from randomness that no corruption reveals before the list is fixed. A second run of Register then yields another header and $`\mathsf{id}`$ for the same list, so the source issues one header for each list, version byte and kind of salt: it stores the header before answering, and returns it again on every repeat and after a restart. Otherwise honest aggregates are refused: a second draw, or a crash before the store, makes Open refuse an honest aggregate <sup>[measured](../code/experiments/attacks-moraine/tests/callers.rs)</sup>. The source stores the header under the version byte, the kind, the keys, their order and their weights, and registers a changed list anew. A store that omits weights, order or keys lets a corrupt member keep an earlier weight or sign for an honest name <sup>[measured](../code/experiments/attacks-moraine/tests/callers.rs)</sup>. The caller may hedge the draw against a bad source. It then passes as the drawn salt the first 56 bytes of SHA-512 in the framing of section 3, under the label `aggregate/salt-drawn` and with the head of $`H_{\mathrm{salt}}`$, which counts the words of the hashes alone. The body is $`tr_0 \Vert \dots \Vert tr_{N-1}`$, zero bytes to the end of a block of SHA-512, and 104 fresh bytes, which fill the last block with the padding. The caller forms each $`tr`$ from the keys that it passes to Register, in their order, and erases the fresh bytes. If these are uniform and never seen, the claims for drawn salts stand, and for all other bytes the classical bounds for hashed salts remain <sup>[proof](../proofs/aggregate-stores.md#5-a-hedged-salt)</sup>. No call forms or tests this hash.
3. The intake of keys holds one record of a name and a key for each name, stores the record before answering (items 11 and 12), and answers a repeat of a stored record as before, following [Table 4 of the proofs](../proofs/aggregate.md#11-inputs-around-the-built-calls), which also gives the links and the owner's steps. In any other message it refuses a key whose address is already taken, an exact copy among them, and keeps the earlier one. Otherwise a copy, or two keys of an attacker found in about $`2^{32}`$ tries, makes Register refuse the whole list. Two such keys at full size, under both of which their maker signs for stock verifiers, took $`2^{33.2}`$ calls (mean $`2^{32.3}`$), and Register refuses them, and a copy, in all four registered forms <sup>measured: [search](../code/experiments/attacks-moraine/examples/callers_address.rs), [test](../code/experiments/attacks-moraine/tests/callers_lists.rs), [output](../code/experiments/attacks-moraine/data/callers-address.txt)</sup>. Hitting the address of one of $`U`$ given keys costs $`2^{64}/U`$ tries, or about $`2^{43}`$ each after a single precomputation of $`2^{64}`$, so a key that leaves should keep its address. On addresses of 16 to 28 bits, $`2^b/U`$ held to within a fifth at six sizes, and after a precomputation of $`2^b`$ calls about 57% of later keys were hit at 1.4 times $`2^{2b/3}`$ calls, which gives $`2^{43.2}`$ at 64 bits with $`2^{42.7}`$ stored ends <sup>measured, scaled: [program](../code/calc/security/attacks-moraine-addresses.py), [test](../code/experiments/attacks-moraine/tests/callers_lists.rs)</sup>. A copy listed first takes the address at no cost and keeps the owner out, unless intake requires each key to sign the names of its owner and of this intake, in a single one-to-one encoding, identical at every intake that the key enters, and under a context used for nothing else from the key's generation on. The owner is kept out when intake requires no signature, and when the signed string omits the sender or the intake, or its context is also used elsewhere, later, or before the key knows an intake <sup>measured: [test](../code/experiments/attacks-moraine/tests/callers_lists.rs), [program](../code/calc/variants/moraine_callers_inputs.py)</sup>. An owner keeps [a current key for each intake](../proofs/aggregate-callers.md#3-intake), and a refusal replaces it for that intake only. Taken addresses affect only liveness if every member has a key on the list. Without a member the total falls, and a need that is a fraction of the total falls with it ([Table 5 of the proofs](../proofs/aggregate.md#11-inputs-around-the-built-calls)): at weights 3, 1, 1, 3, a corrupt key of weight 3 meets the need above one half once a copy keeps a member of weight 3 out, whereas a need of weight 5 refuses it <sup>measured: [test](../code/experiments/attacks-moraine/tests/callers.rs), [output](../code/experiments/attacks-moraine/variants/callers-duties.out)</sup>.
4. Messages carry their context (chain, epoch, round), since an identifier can be reused. Where an aggregate stands for a quorum of one list and a key may serve several lists or thresholds (different weights make a different list), messages also contain 64 bytes of SHAKE256 over a label, the group and term of item 13, the threshold, and the list's keys with their weights in list order, in a one-to-one encoding. These bytes come first in the message, immediately after the fixed context string of FIPS 204 and before chain, epoch and round (in the pre-hashed form, first in the body that is hashed), and the keys sign nothing else under that string, in either form, in any application, from their generation on ([Table B of the flat forms](../proofs/aggregate-flat-forms.md#5-inputs)). With or without these bytes, a signature on the message counts as a vote wherever and whenever it was given. Each signer forms them from the list and threshold for which it approves. The caller of a check writes them in itself, forming them from its own list and threshold or taking them, with the threshold, from the source of $`\mathsf{id}`$. In the pre-hashed form each signer and the caller of a check hash the body themselves. The threshold is the least weight that meets the need of the check. For progress, signers, aggregator and verifier use one form of the message and one pre-hash. One encoding serves the context string, and no two applications share it. Identifier, hash and threshold belong to one list and are looked up together, in a record that names the application where a source serves several. Under two encodings for one context string a vote for 2 of 3 certifies for 1 of 3, and a record of another application lets one corrupt key sign alone <sup>measured: [test](../code/experiments/attacks-moraine/tests/records.rs), [output](../code/experiments/attacks-moraine/variants/callers-records.out)</sup>. Without the other rules a vote given for one list counts in each: fourteen scenarios, each dropping one rule (hash, keys, weights, threshold, who forms and writes it, reserved context, epoch), produce a certificate of two with one corrupt key and no approval, and each is refused when the rule is applied <sup>[measured](../code/experiments/attacks-moraine/tests/callers.rs)</sup>. A truncated hash lets an attacker with a key in both lists find two lists with the same text in about 1.8 times $`2^{4n}`$ hashes at $`n`$ bytes; at 5 bytes this took $`2^{20.9}`$ hashes <sup>[measured](../code/experiments/attacks-moraine/tests/callers.rs)</sup>.

5. A need met on a pair list shows a quorum for one message only if that list has one message. Weights of two pair lists do not add: otherwise votes on two messages meet the need of one pair list, and one key in two pair lists counts twice <sup>measured: [test](../code/experiments/attacks-moraine/tests/callers.rs), [output](../code/experiments/attacks-moraine/variants/callers-duties.out)</sup>.

6. Each system byte has one set of parameters and tables in every build. The aggregator chooses this byte, so callers whose verdicts must agree perform no check under a header until they hold every system of its class. On one published aggregate, a caller holding every system accepts and one holding three of the four refuses <sup>measured: [test](../code/experiments/attacks-moraine/tests/callers_lists.rs), [output](../code/experiments/attacks-moraine/variants/callers-lists.out)</sup>. A verifier that loads tables reads them under the loader's tests in section 6 of the proof system. It computes the system's key from them and compares it with the key in section 10 there, or tests each term list against a digest that its build ties to the key. A single evaluation at a known point is not such a test: a term list without the circuit and with two altered coefficients keeps its values at the known points, and under it an aggregate on a message that nobody signed passes for 192 of 256 keys (reference verifier, one inner proof) and for 1,024 of 1,024 (verifier, four) <sup>measured: [reference verifier](../code/experiments/attacks-moraine/variants/term-list-reference.out), [verifier](../code/experiments/attacks-moraine/variants/term-list-verifier.out)</sup>. The verifier also tests the inner verifier's files against their digests.

7. Indices are tied to keys, and not to parties. No proof of possession is needed for unforgeability, but without one a party can list another's key under its own index and weight, and a signature of the owner then counts for that party, at its weight <sup>measured: [test](../code/experiments/attacks-moraine/tests/callers.rs), [output](../code/experiments/attacks-moraine/variants/callers-duties.out)</sup>.
8. An honest key does nothing but sign, and any other use of its secret counts as corruption. For one such use, a key that signs a given $`\mu`$ gives a certificate with no approval <sup>measured: [test](../code/experiments/attacks-moraine/tests/callers.rs), [output](../code/experiments/attacks-moraine/variants/callers-duties.out)</sup>. The bound grows with $`U`$, the count of keys that were ever honest and that an attacker could have listed.
9. An aggregate's bytes are not unique: its nonces can be found again by anyone, and its proofs made again. For each of five stored aggregates, a new last nonce found in 8,735 to 72,810 trials gave a second aggregate that both verifiers accept <sup>[measured](../code/experiments/attacks-aggregates/tests/two_layers.rs)</sup>. The caller names a certificate by the identifier, the returned indices and their messages, and never by its bytes.
10. Register and Rebuild take any 1,952 bytes as a key. Anyone signs under a [blank key](definitions.md#blank-keys), such as one whose $`\mathbf{t}_1`$ is filled with bytes 0 or 255. The caller refuses such a key at intake and before it calls either, and a list has no placeholder. A holder of the header alone relies for this on whoever registered the list. An index whose key needs no secret counts as corrupt, also where the key passes this test.
11. Intake, owners, the source and verifiers keep their records (each with its kept signature as one object), headers, descriptions, floors (item 13) and current keys under the duty on [stores](definitions.md#stores), in the following form. All objects of a store stand under one *head* of 64 bytes, the end of a chain of SHAKE256 calls on one-to-one encodings under labels of their own. The chain starts from the name of the store and takes in an entry for each object: its kind, the name under which it is looked up and its digest, formed in memory on the bytes that passed the tests of the step. A record of intake is looked up by name and by address, and a header by what item 2 stores it under. Object and entry are written first, beside the older ones. The head then becomes current in one act, before any answer leaves, in a place that holds heads alone. Steps that write run one at a time, from their first read to this act. A load recomputes the chain up to the head, drops any entries after it and keeps it in memory, where each write extends it; a step loads again if the current head is not its end. Of two entries under one kind and name the later one counts. Each read tests its object against its entry there, and an object counts as absent only on a chain that passed. A failed test or a missing head stops the step, and no older head takes the place of one that fails. A copy that passes may mend an object or an entry. The digests and the head of a store that holds secret keys never leave it. Where intake asks for a signature, the record keeps it, and the caller tests it again on the bytes that it passes to Register. Where bytes that others chose, such as those of a key, can reach the place of the head by a fault, these hashes also take a secret key of the store, its digests and head never leave it, and where such bytes can reach a part of the head the first refused load stops the store for good. Under these rules damage to a store, other than a restore, ends in a stop or changes nothing that is read <sup>[proof](../proofs/aggregate-stores.md#2-stores)</sup>. With no test, a record whose $`\mathbf{t}_1`$ reads as bytes 0 or 255 holds under an honest name a key for which anyone signs, and two layers and three flat forms accept a vote under it <sup>measured: [test](../code/experiments/attacks-moraine/tests/filled_line.rs), [output](../code/experiments/attacks-moraine/variants/callers-stores.out)</sup>. A digest beside each object stops this, but not a lost record or header, which reads as absent, or a whole object under another name.
12. The head of intake is never set back, and one process alone holds it and the identity key behind the intake's name. No step tests this, since an older whole store passes the tests of item 11. A store that is lost, or that may be old or copied, counts as lost before it answers again: the name is retired and its identity key erased. The intake takes a new name, a new key and an empty store, asks for signatures from the first record on, and owners enter again on the word of their operators. The members of a list are given together with the name of the intake whose records hold their keys, an intake registers no other list, and the lists of the new intake start a term above each term that the group has opened, with the number from the operator <sup>[proof](../proofs/aggregate-stores.md#4-a-lost-or-copied-intake)</sup>. All addresses are free at the new intake, so an owner should enter a fresh key.
13. An identifier does not expire, and keys of a past list that are corrupted later can sign under it. So where an aggregate stands for a quorum, a list has the name of its *group* (a chain or deployment) and a *term*, which is a number and a range of epochs. Both enter the hash of item 4 and the record, from the first use of the context string, and another group or term counts there as another list. The source keeps one record for each context string, hash, form and kind of salt. A name serves one group, and signer and verifier take it from their operators. The epoch has one place and one encoding in the message, and a signer approves a message only if its epoch lies in the term. A number has one range in a group. Two terms on one list with the same weights, at one intake, have two records and one header. For each context string and group a verifier keeps a *floor*, the least term that it serves. Only its clock, its chain or the source raises the floor, never the message or the sender, no restore sets it back, and a verifier with no floor stops until a trusted start. Among the lists or records of its own application and group at or above the floor it takes the highest term whose range holds the epoch of the message, picks within this term by its own rule, and refuses if there is none. To withdraw a list, the source opens a higher term and verifiers raise the floor. The corrupt weight on a list must stay under its threshold until the last verifier has raised its floor past it <sup>[proof](../proofs/aggregate-stores.md#3-groups-and-terms)</sup>. A restored store of identifiers brings back a withdrawn list <sup>[measured](../code/experiments/attacks-moraine/tests/callers.rs)</sup>.

## 12. Known answers

Strings are hexadecimal, byte 0 first, and the salt is the bytes 0 to 55.
- The key from 32 zero seed bytes has the address `119c7cbe3b3b489f`. Its stream begins `c9140367d3e2370a`, 9,480 draws are kept, the first is 38,291,361,699,017 and draw 9,215 is 28,141,307,598,136.
- The list of the three keys from seeds of 32 bytes equal to 0, 1 and 2, at weight 1: `top` begins `6a4160d19d490aff` and $`\mathsf{id}`$ begins `2cedd44a14d29754`.
- 683 times the message `0000`: `md` begins `c829fd6f617bd9ee`. With `A = 0002616278` and `B` the 71 bytes 00, 00, 01, 02, ...: the messages (A, A, B, A) have a code of 14 words, and `md` begins `fe025046e7f6f566`.
- Let `K(x)` be the 1,944 bytes `i mod 256`, then `x` as 8 bytes. The list `K(0), ..., K(4032)` at weight 1 with a hashed salt fills shards of 4,032 keys and one. Its salt begins `b56faef8768847b3`, the two descriptors `ce98a2adc34269d7` and `0eda8a82fee272e9`, `top` `eff4b575ffe2afb9` and $`\mathsf{id}`$ `4e7c0cd2355c3b41`.
- At $`N = 5{,}000`$ an entry has 505 bytes. With `sh = 1`, `pl = 2` and the indices 4,032 and 4,999, its bytes 0, 1 and 121 are `21`, `01` and `80`.
