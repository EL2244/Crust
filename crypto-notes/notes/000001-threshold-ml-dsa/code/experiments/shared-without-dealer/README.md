# shared-without-dealer

This crate tests [pingo](../../glaze/shared), the implementation of [Pingo](../../../ideas/test-hidden/pingo.md) ([specification](../../../specs/pingo.md)), in the build used for real keys, with no features enabled. Because every test inside pingo enables the `dealer` feature, this crate is where the build without it gets exercised.

## Running the tests

In the `code` directory, run `cargo test -p shared-without-dealer`.

Test this crate separately. Because Cargo unifies features across all crates built by a single command, the tests fail whenever `parts`, `dealer` or `lab` is enabled.

## Layout

`tests/common` drives key generation, a pool on the engine and the blocks through to a signature, in the plain, bound and default forms. In the code, the default form is named `late`. Each party loads and approves under the [kid](../../../specs/pingo.md#4-the-key), the key's identifier, that it filed with its stored key string.

## Tests

- At 5 of 5, in each form, the key, the names of the pool, the digests of all messages up to a signature and the proofs of a later block are identical to those in [the test vectors](../../glaze/shared/vectors).
- Runs that call `Pool::ahead` reproduce the same vectors.
- At 5 of 7, a non-contiguous signer set produces signatures in each form.
- `tests/hostile.rs` tampers with messages during key generation, pools and blocks. No party panics, and no run produces a second key or a false signature.
- One changed bit in a message to a party or in an approval gives the ends that `tests/refusals.rs` lists.
- Every signature is accepted by unmodified FIPS 204 verifiers.
- Every mutant listed in `tests/mutants.tsv` is caught by the tests. Each mutant modifies pingo only where `dealer` is off.

No part of this crate is covered by Lean.

## Scope

The runs cover two of the ten parameter sets. None of them is checked against the lines of the vectors for dealt keys or for parts of the crate.
