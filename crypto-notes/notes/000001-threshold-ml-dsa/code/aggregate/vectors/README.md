# aggregate-vectors

This folder contains test vectors (headers, aggregates and cases) for the five forms of two-layer Moraine, plus readers for them. Cases of all five forms go through [the verifier](../verify). [The reference verifier](../reference) runs the cases of the main form, and it and [the provers](../api) both check the inner proof. [A further verifier](../variants-reference) runs the cases of the four variants. All of them give the same results. A refused proof first fails at the check that its case names. The construction is written up in [the page](../../../ideas/aggregate/moraine-two-layer.md).

## Running the tests

    cargo test -p aggregate-vectors

Nothing here is formally verified. Each file's digest is pinned by a test.

## File format

Every folder under `data` contains a `cases.json` and `KIND-NAME.dat` files. Byte order is little-endian.

| Kind | Bytes |
|-|-|
| header, id, aggregate, inner | as in the [specification](../../../specs/moraine-two-layer.md) of the form |
| list | pairs, each a u32 index, a form (0 pure, 1 SHA-512, 2 SHA3-512, 3 SHAKE256), the context as a u8 length and its bytes, and the body as a u8 length and its bytes |
| list, for unregistered keys | the list layout, with a u16 length of the stored body and then a u32 count of the zero bytes that end the body |
| kw0, kw1, clear-at | words from section 1 of the [inner proof](../../../specs/aggregate-inner-proof.md), for each size |

The next table gives the keys of `cases.json`.

| Key | Contents of an item |
|-|-|
| `cases` | inputs to Verify: a header, an id, a message, an aggregate, a `need` and, in the tree, `max_depth`; for unregistered keys, `entries` |
| `list_cases`, `inner_cases` | a call of VerifyEach on pair `lists`; a call of CheckInner |
| `registrations`, `index_lists` | lists of keys that Register refuses; indices that may or may not form a pair list, checked against one bound for every form, that of the ring form (16,320 keys) |
| `headers` | for each header but the four with `-as-` or `-at` in their names, the key count, the salt and the weights (repeated in their order) |
| `answers` | `md`, `Msg` and `MM` for runs of messages; for lists of entries, a record, salt, `md` or `id` |

Files may be edited before use with `xor` (offset, mask), `cut` or `pad` (length). The edits for a list are `drop`, `put`, `add`, `keep` (the first ones), `turn` (reverse) and `key` (a changed key).

The expected output of an accepted case is, for Verify on a header, the count, the weight, and the first, the last and the sum of its indices; for VerifyEach, the count and the weight of each list; and for CheckInner, the count, the first and the last. If an aggregate's proof is refused, `failure` is the first check to fail.

Key i has the seed u64(`key_seed`), u64(i), followed by zeros. For randomness, signatures use 32 zero bytes.

## Coverage

The files occupy 4.8 MB, the bulk of it proofs, which cannot be shortened. Of the 56 [systems](../../../specs/moraine-two-layer.md#2-size-classes), 19 have an accepted aggregate, listed here by system byte: 16, 18, 22, 24, 48, 50, 52, 54; 17, 21, 27; 157, 165, 173; 61; 31, 109, 111, 141. A long test of [the provers](../api) builds an aggregate under each of the 56 systems and pins only its digest.

## Regenerating the files

The command `cargo run --release -p aggregate --features cheat --example remake` regenerates the .dat files byte for byte. For the four cases that are fitted to a proof, it writes the message or key. Everything else in each `cases.json` is written by hand.

The plain calls make 14 of the [49 aggregates](../api/tests/common/objects.rs). The other 35 are:

- 20 named cheat, each made by a prover with one planted fault;
- 3 named short, each containing one nonce that fails its test by an eighth of a bit;
- 12 named only by a system byte (16, 24, 48, 52; 17, 21; 157, 165, 173; 61; 109, 141), whose nonces lie at the edge of their test.

The cheat feature of aggregate-prove (`src/api/forge.rs`) is needed for all 35. They are rebuilt by `cargo test -p aggregate --features cheat --test remade -- --include-ignored`; allow about an hour of one core with AVX-512 and 12 GB of memory.
