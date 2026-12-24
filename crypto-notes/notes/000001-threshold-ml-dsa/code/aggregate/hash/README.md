# aggregate-hash

This crate implements the hash calls of [the aggregates](../../../ideas/aggregate/moraine-two-layer.md) that are not evaluated inside a circuit. They are all SHA-512 calls with a common framing. A label and a key occupy the first block. Next comes an 8-byte head, which fixes the length of the body so that no padded input begins another, and then the body. The crate supplies the hashes used by the outer and flat proofs (trees, rounds and their key), along with identifiers, salts and the streams that keys are expanded into. The crate also includes Keccak-f[1600]. Each of the two functions is implemented generically over a word type, which lets a caller process several states in parallel. A plain form of the SHA-512 compression fixes the constant starts and acts as a reference for the tests.

## Users

This crate is used by the provers. The flat verifiers run its calls when their `vector` feature is enabled, and `aggregate-verify` runs them when that feature is enabled and the build targets x86-64. A default build of `aggregate-verify` imports only three constants and the tree numbering (`outer_tree`) from this crate. It reimplements the framing of its calls over whole inputs, in the form that its refinement proof to Lean reads, and [a test in that crate](../verify/src/oracle/tests.rs) checks that the two framings agree. In their default builds the flat verifiers import nothing but constants from this crate, and, like `aggregate-verify`, they reimplement the framing of their calls.

## Assumptions

In the security proofs these calls are modelled as random oracles. The crate processes public inputs and nothing else. Its code makes no attempt to run in constant time.

## Testing

```text
cargo test -p aggregate-hash
```

## Correspondence with the specifications

| Specification | Code |
|-|-|
| [Two-layer Moraine, section 3](../../../specs/moraine-two-layer.md#3-hash-functions) | `frame`, and `list_id`, `list_salt` and `stream_block` in `calls` |
| [outer proof, section 3](../../../specs/aggregate-proof-system.md#3-the-outer-hash) | `statement_key`, `tree_call_from` and `Chain` in `calls` |
| FIPS 180-4, section 6.4 | `sha512` |
| FIPS 202, section 3 | `keccak` |

## Verification

No proof covers this crate beyond `outer_tree`, inside the refinement proof of `aggregate-verify`, and the constants. The default verifiers reimplement the framing of their calls within the verifiers, and their refinement proofs cover that reimplementation. For each call the tests spell out its bytes and compare its digest with a public SHA-512 implementation. They also compare Keccak with a public SHA3-256 implementation, confirm that labels and tree numbers are distinct, and test the known-answer vectors in `vectors/calls.txt`. Every mutation listed in `tests/mutants.tsv` makes some test fail.

## Input bounds

Rows hold fewer than 2^16 words, messages fewer than 2^32, stream bodies at most 12, transcripts fewer than 2^16 rounds, openings at most 64 levels, digests 1 to 8 words and labels 1 to 64 bytes. A call panics if it exceeds these bounds or if its level word is out of range, since a system's parameters, and never a proof, determine all of these values.

The caller keeps the position of a row or node below 2^48, since `tree_call_from` does not test it. The types of `tree_tail` keep its result in this range.

`list_salt` and `any_salt` return a salt whole. The caller clears the five low bits of its word 5 before the inner hash takes it.
