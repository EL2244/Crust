# quorum-lock-without-lab

This crate tests the build of [quorum-lock](../../quorum-lock) that has no features enabled. Inside the quorum-lock crate, the tests all enable the feature `lab`, which turns on `parts` too. This crate covers the build with both switched off. [The specification](../../../specs/quorum-lock.md) describes the protocol.

## Running the tests

Run from the `code` directory:

```
cargo test -p quorum-lock-without-lab
```

Test this crate with no other crate in the same cargo invocation, since cargo unifies features across all the crates that one invocation builds. The tests fail if `parts` or `lab` is enabled.

## Contents

`tests/vectors.rs` deals, loads, locks and opens one instance through the public calls, and one of the votes arrives late. A share and the votes agree with the corresponding values in [the test vectors](../../quorum-lock/vectors) at four parties. The tests catch the mutations that `tests/mutants.tsv` lists.

The examples in `src/lib.rs` set out which items this build exposes and which it does not. Each example that must not compile names exactly one item, since any compilation error at all makes such an example pass.

## Scope

Nothing here is proved in Lean. Coverage is limited to one honest run at one size.
