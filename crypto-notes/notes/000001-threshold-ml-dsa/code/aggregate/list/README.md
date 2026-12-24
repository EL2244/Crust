# aggregate-list

This crate uses vector kernels to verify a plain list of ML-DSA-65 signatures. It is the baseline for measuring the verification of [aggregates](../../../ideas/aggregate/aggregate.md) built on the same kernels. It computes the hashes of eight signatures in parallel and does the ring arithmetic in 512-bit registers. The next expanded key is requested from memory while work on the current signature goes on. Expanded keys are 36,928 bytes each. A second call holds on to the public keys only as bytes and expands them in groups of eight. [Note 000003](../../../../000003-fast-mlkem-mldsa/README.md) has a verifier of single signatures with precomputed keys and proofs on its assembly.

## Requirements

A binary built with target features cannot run on a processor without them. The caller is responsible for:

- pairing each key with its message;
- making sure no key occurs twice, and none is [blank](../../../specs/definitions.md#reports-and-committees), wherever signers are counted;
- checking the threshold.

Lists of unequal length make the calls panic.

## Building and running

Using `RUSTFLAGS=-Ctarget-cpu=native`:

    cargo run --release -p aggregate-list --example demo
    cargo test -p aggregate-list
    cargo bench -p aggregate-list --bench rows

If AVX-512 is unavailable, the crate runs on the emulations in [simd](../simd), with results that do not differ. Another file in the format of [the mldsa test vectors](../../common/mldsa/vectors) can be named in the environment variable `MLDSA_CASES`.

## Correspondence with FIPS 204

| FIPS 204 | Function |
|-|-|
| ExpandA, pkDecode and tr | `expand` |
| Verify and Verify_internal, for each entry of a list | `check`, `check_from_bytes` |
| NTT, its inverse, UseHint and the packed forms | `src/ring.rs` |
| SHAKE128 and SHAKE256 on eight inputs | `src/sponge.rs` |

## Testing

There is no theorem behind any part of this crate. The tests compare these with [mldsa](../../common/mldsa):

- The transforms, the sponges, ExpandA and SampleInBall, on edge values and on sampled inputs.
- UseHint and the fields of a response, exhaustively over their values.
- Verification results for two signatures under each one-bit change, and with each byte of their hints set to each possible value.
- Verification results for signatures that violate one condition and satisfy the rest.

Beyond these, the tests run the five Verify cases for ML-DSA-65 in the mldsa vectors and verify 55 signatures that mldsa generated. The samplers are cut off at mldsa's bounds. No test gets as far as the sixth block of ExpandA or these bounds.

## Limitations

The code handles ML-DSA-65 only and is single-threaded. At the first group of eight with an invalid signature, a call stops and reports the first signature that is invalid.

The benchmark rows verify the same list over and over, so its keys stay cached where they fit (25 MB at 683 signers). The times do not include the bitmap or the pairing of keys; the bytes include the bitmap.

All inputs are public, which is why the calls are not constant-time. Unsafe code appears in `src/lanes.rs`, where it handles type conversions between arrays and registers.

## See also

- [Benchmark rows](../../../benchmarks/designs/list-certificate.md)
