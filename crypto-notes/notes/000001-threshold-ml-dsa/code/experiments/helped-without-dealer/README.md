# helped-without-dealer

This crate tests [glaze-helped](../../glaze/helped) ([page](../../../ideas/test-hidden/pingo-wider-check.md), [specification](../../../specs/glaze-helped.md)) in the configuration used for real keys. It builds glaze-helped without any features, mirroring a build for real keys. None of the tests within glaze-helped covers this configuration, since each of them enables the feature `dealer`.

## Building and running

Run the tests of this crate separately. Cargo unifies features across all the crates built in one invocation, and in a joint call `dealer` could be enabled again. Having `dealer` or `lab` enabled, in glaze-helped or in [pingo](../../glaze/shared), makes the tests fail.

In the `code` directory, run:

```
cargo test -p helped-without-dealer
```

Runs of 25 parties on dealt masks need about two minutes.

## Layout

In three settings (with helpers online, with helpers ahead of time, and on dealt masks), `tests/common` runs key generation, a pool on the preprocessing mechanisms and blocks up to a signature. Each party loads under the [kid](../../../specs/pingo.md#4-the-key), the key's identifier, that it filed with its stored key string. Its approvals are made under that kid and the did, the hash of the [description](../../../terms.md#description).

## Checks

The checks are all tests, and none of them is in Lean. The tests cover the points listed here.

- The kid, the names of the pool and the digests of all messages up to a signature match [the vectors](../../glaze/helped/vectors) with helpers online and with helpers ahead of time in both forms. With helpers online, the match extends to the proofs of a later block.
- On dealt masks, the small rows of the tests are absent from this build, and a key generated among 25 parties signs on both of the two rows, with the kid and the digests of [dealt-generated.txt](../../glaze/helped/vectors/dealt-generated.txt).
- One changed bit in a message to a party or in an approval gives the ends that [tests/refusals.rs](tests/refusals.rs) lists.
- The stock verifiers (unmodified FIPS 204) accept every signature.
- Each row of `tests/mutants.tsv` modifies glaze-helped, or in one row the wire format that it takes from pingo, only where `dealer` is off; the tests catch each one.

## Limitations

The runs with altered messages ([tests/hostile.rs](tests/hostile.rs), tests/refusals.rs) involve five parties and run on seeds. Unaltered runs with helpers ahead of time all sign in their first block. No run compares single steps or far blocks with the vector files.
