# aggregate-flat-reference

## Scope

This crate is a simple verifier for flat Moraine, an aggregate of ML-DSA-65 signatures. It handles every form, namely the whole form with and without a digest, the half form, and the form on registered keys with Derive. It was implemented from [the specification](../../../specs/moraine-flat.md) and [its appendix](../../../specs/moraine-flat-registered.md), along with those parts of [the shared tools](../../../specs/aggregate-proof-system.md), [the inner proof](../../../specs/aggregate-inner-proof.md) and [the two-layer scheme](../../../specs/moraine-two-layer.md) to which they refer. It is a second implementation for the objects and test vectors of [flat-verify](../flat-verify).

## Assumptions

Because every input is public, none of the code runs in constant time. The caller must satisfy the conditions of [section 10](../../../specs/moraine-flat.md#10-what-the-caller-must-ensure).

## Independence from flat-verify

Apart from the SHA-512 implementation in the sha2 crate, the library has no source code in common with flat-verify, its provers or the crates they depend on. Field arithmetic, hash framing, ExpandA, the transform and SampleInBall are all implemented separately here. The leaf sums are computed from their definition in step 7, and T and Kc from the lists of their ones.

This independence has limits. Because both verifiers follow the same text, their agreement shows only that the text, the provers and the verifier describe one system, and says nothing about whether that system is sound. The binary fields, the round forms, the weights of the Boolean half and the outer opening are adapted from [reference](../reference), which means these two crates do not check each other. T and Kc are loaded from flat-verify's files, in the format that section 11 gives. `Tables::load` binds the lists in these files to the digest printed in section 11 but does not check what circuit these lists state. The other verifier's vector files supply the names of its checks and the order they come in.

## Building and testing

    cargo run --release -p aggregate-flat-reference --example demo   # checks an object of each form, with its time
    cargo test -p aggregate-flat-reference
    cargo test -p aggregate-flat-reference --test refusals -- --ignored   # a change in each word of eight objects
    RUSTFLAGS='-C target-cpu=native' cargo test --release -p aggregate-flat-reference --features provers --test provers
    FLAT_OBJECTS=/tmp cargo test --release -p aggregate-flat-reference --test classes -- --ignored
    python3 tools/test-mutants.py aggregate/flat-reference
    bash check.sh reference moraine-flat   # the vector files, each also with one digit changed

AVX-512 is needed for the fourth command. The fifth loads the objects that the ignored test `each_class_has_an_object` writes in the three builds of [flat-prove](../flat-prove).

## Correspondence with the specification

For each part of the specification, the table lists the functions that implement it.

| Step | Function |
|-|-|
| Forms, classes, parameter sets (1, 7, 9; appendix 1, 4) | `class` |
| Fields (2) | `binary`, `prime` |
| Hash calls, rounds, nonces, paths (2) | `hash`, `transcript::Transcript` |
| Hold, the matrix (2, 3) | `keys::hold`, `keys::matrix`, `mldsa`, `tables::Tables::load` |
| Verify and its refusals (3) | `flat::verify` |
| Ring parts, digest places (4) | `leaves::{whole_segments, half_segments, registered_segments, digits}` |
| The verifier (5); the whole forms at category 1 (7) | `flat::category3`; `flat::category1` |
| Steps 2 and 3 | `ring::ring_rounds`, `ring::digest_claim` |
| Steps 4 to 6 | `flat::rows`, on `ring::{om, key_sums, whole_pub, half_pub, om_prime, error_part, matrix_sum, row_sum}` |
| Steps 7 to 9 | `ring::root_claim` and `flat::link`, on `rounds::Run::{dense, bottom, table_claim, split_leaves}` and `leaves::{h1, h2}` |
| Step 10, the Boolean half | `flat::link1`, `boolean::boolean_half` |
| The opening (6); the outer opening (tools 7.3) | `opening::open`; `outer_opening::open` |
| Derive, Verify of the registered form (8) | `derive::derive`, `registered::verify` |
| Appendix, steps 1 to 13 in their order | `registered::steps` |
| Appendix, steps 4 to 9 and 11 | `registered::{step4, step5, step7, step8, step9_rows, be0, be1, step11}` |
| Appendix, steps 10 and 12 | `powers::{leaves, tree_of_powers}` |

`failed_checks` continues Verify beyond any check that fails and lists every failing check.

## Tests

No item of the crate is tied to a Lean theorem. The tests establish:

- All 14 published objects are accepted. The 708 single-bit changes and the 10 forged objects are each rejected at the check named in their row, under both of the other verifier's check orders, and a forged object fails at no other check. Names refer to the kind of a check rather than to its position. One name applies to five nonces, and other names apply across all layers or paths.
- Derive reproduces the three published headers and identifiers. The known-answer values given in section 11 hold.
- When the feature `provers` is enabled, both verifiers accept newly generated objects in six forms, for 9 signers among 12 keys. Messages range from 2 to 1,002 bytes when each index has its own message, or reach at most 207 bytes on registered keys, where a single message is common to all. For every cheat that the test stages, both verifiers name the same check.
- The `classes` test accepts one object from each of the 42 classes, with headers that this crate's Derive produced for up to 16,384 keys.
- Every single-line change in [tests/mutants.tsv](tests/mutants.tsv) causes some test to fail, which the sixth command above checks. Between them, the changes delete every check that at least one test reaches.

## Limitations

- The tests never reach the refusals on unlucky draws (a zero `dn_k`, `b_1` or `p_b`, equal points, a fold at 1), the limits on ExpandA and SampleInBall in Hold and Verify, a short matrix in Derive, or a refusal on the count of nonce bits.
- No object fails at the bits or at the leaves of the tree of powers without also failing at some other check. Both checks pass on every accepted object and fail when the transcript is changed.
- Derive runs on all of the machine's threads and keeps every column in memory, which comes to 2.3 GB with more than 4,096 keys ([280 columns](src/derive.rs) of $`2^{20}`$ words of 8 bytes). Everything else runs on one thread.
- A held key is 140 kB in size.
- `hold`, `derive`, `verify`, `failed_checks` and `Tables::load` may be called on any input. The functions called from them take only input that these have already checked, and other lengths may make them panic.
- There is no prover in the crate.

For a description of the scheme, see [the page](../../../ideas/aggregate/aggregate.md).
