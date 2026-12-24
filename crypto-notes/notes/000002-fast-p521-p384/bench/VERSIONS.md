# Libraries and versions

[This note](../README.md), on fast constant-time P-384 and P-521, uses two baselines, AWS-LC 5.12.0 and Verified Garbage (commit f1d1d33 and release 0.1.1). Each library timed by the note's [benchmark program](README.md) appears in the table below, with its version, its source and how it was built. The functions behind each operation are named in [the next section](#functions-timed). What a call includes varies between libraries, for example hashing, parsing and nonce generation.

| name | version | source | build |
|---|---|---|---|
| aws-lc | 5.12.0 (commit cd481c20) | crate aws-lc-sys 0.47.0 | cmake Release (`-O3`) with its assembly; for P-384 and P-521 this assembly comes from s2n-bignum |
| boringssl | API version 42 | the copy in the source archive of grpcio 1.85.1 | `-O3 -DNDEBUG -fvisibility=hidden` with assembly, by a script of ours (the archive has no build files for it); P-384 and P-521 go through its generic Montgomery code |
| openssl3 | 3.6.3 | crate openssl-src 300.6.1 | default configuration (`-O3`), in which P-384 and P-521 run the generic code |
| openssl3-nistp | 3.6.3 | crate openssl-src 300.6.1 | `enable-ec_nistp_64_gcc_128` switched on (it is off by default) |
| openssl4, openssl4-nistp | 4.0.3 | crate openssl-src 400.0.2 | configured like openssl3 and openssl3-nistp above |
| rustcrypto | p256, p384, p521 0.14.0 | crates (`baselines/rust/Cargo.lock`) | release with fat LTO and a single codegen unit; default features plus `ecdh` |
| rustcrypto-fiat | p384 0.14.0 | the same | built with `--cfg p384_backend="fiat"` |
| ring | 0.17.14 | crate | only P-256 and P-384 |
| graviola | 0.4.4 | crate | limited to P-256 and P-384 |
| verified-garbage | release 0.1.1 (commit 5e994175760f86828b6b6b503ad7bd97ba4969dc), and commit f1d1d3348cd1a944d8b8518226b1418981af9575 | [crate and repository](https://github.com/pyca/verified-garbage) | rustc 1.100.0, release build, default features; [adapter](baselines/verified-garbage); measured in [separate runs](results/verified-garbage-cores.csv) on twelve cores ([which version in which processes](results/SUMMARY.md#comparison-with-verified-garbage)) |
| fiat-crypto | 0.3.0 | crate | only field multiplication and squaring |
| go | 1.27.5 | the standard library, plus filippo.io/nistec 0.0.4 for the bare scalar multiplications | `-buildmode=c-shared`; calls pass through cgo |
| small, small-rust | our [C and Rust implementations](../code/small/README.md) (in small.csv, the Rust implementation appears as small with the compiler rustc); more [builds](#builds-of-the-c-implementation) are described below | `../code/small`, `make small small-clang small-rust` | gcc 13 or clang 18 (`-O2`), or rustc |
| small-go | our [Go implementation](../go/README.md) | `../go`, `make small-go` | Go 1.27.5; `-buildmode=c-shared`, as for the row go; on the Granite Rapids host that reports another model, with the model number [replaced through `MODEL`](results/SUMMARY.md#hosts-and-processes) |

The libraries were built by the Makefile in this directory on Ubuntu 24.04 (glibc 2.39) with gcc 13.3.0, rustc 1.99.0-nightly (toolchain nightly-2026-08-15) and Go 1.27.5, except in rows that name another compiler. The build passes no `-march` or `target-cpu` option: each library selects its code at run time. The builds for the Macs come from [mac/Makefile](mac/Makefile) with clang 22, and AWS-LC was built for the Macs with `-DDISABLE_CPU_JITTER_ENTROPY=ON`.

The Makefile builds with whichever Go is installed, and the go row times the standard library of that release. The version above is given in [REQUIREMENTS.md](../REQUIREMENTS.md).

## Builds of the C implementation

Each build but the portable ones by clang and in Rust links the same object code and passes another [CPU feature word](../code/small/C.md#choosing-the-backend), or another layout, to its initialization. The word selects the [backend](../code/small/MACHINE.md#backends), its [settings](../code/small/MACHINE.md#settings-by-core) and, through the bit `FASTP_TUNED`, the [routines](../code/small/MACHINE.md#routines) that replace bytecode programs on some cores. If that bit were set in a changed word, the word would select the routines of another core, so every build other than small, small-no-dit and small-mulx-routines runs only bytecode programs. A build does not load if the core lacks its feature. Except for small-avx2, a build that clears bits also does not load if its word would not differ from the detected word.

| name | word or layout |
|---|---|
| small | as detected |
| small-no-routines | without `FASTP_TUNED` |
| small-narrow | with `FASTP_NARROW`: the backend ifma128 |
| small-no-fences | without the bits that [pace](../code/small/MACHINE.md#settings-by-core) IFMA products by fences (`FASTP_PACED`, `FASTP_SPACED` and, on P-521, `FASTP_MIXED`), but with `FASTP_SHORT` and, on P-384, `FASTP_MIXED` still pacing per-key tables |
| small-no-wide | without the bits for 512-bit registers: `FASTP_WIDE`, `FASTP_SHORT` on P-521, `FASTP_MIXED` on P-384 |
| small-no-ifma | mulx on Intel's cores, avx2 on AMD's |
| small-no-avx2, small-avx2 | the backends mulx and avx2, in this order |
| small-mulx-routines | mulx with the routines of Cascade Lake |
| small-no-sve2, small-no-pairs | small-no-sve2 runs the backend words on P-384 and the backend neon on P-521, and small-no-pairs runs neon without `FASTP_PAIRS`, the bit that puts P-384, and more of P-521, in general registers |
| small-no-dit | as detected, without DIT and its barrier |
| small-portable | the portable backend: C compiled by gcc or clang, or Rust |
| comb-start, -eight, -top, -sums, -fours | [another layout](../code/small/C.md#other-methods-and-layouts) of the stored combs |

## Functions timed

The table below condenses the output of `bench -l`. Here mul_base denotes $[k]G$, mul $[k]P$, mul2 $[a]G+[b]P$ and mul2_vt the same computed in variable time. The timings of signing, key generation and ECDHE cover each library's source of randomness.

- ring and graviola take a message, not a digest: their signing and verification include one short hash (row `hash`).
- AWS-LC, BoringSSL and OpenSSL are called through `EC_KEY`, an interface OpenSSL deprecates. Applications go through the `EVP` interface, and the work it adds is not timed here.
- Go's standard library encodes and parses DER within the call. The Go implementation is called through its byte-level functions: as in rows small and verified-garbage, signatures are raw, and ecdh and verify decode the point in each call. Row `nothing` measures the cost of entering Go. The garbage collector runs on other cores.
- The C and Rust implementations (rows small) have no parsed key objects. Points are decoded and validated in every call, also in those where other libraries get them already parsed. The [per-key tables](../writeup/08-verification.md#per-key-tables) of a verification key and the [stored peer tables](../writeup/04-variable-base.md#stored-peer-tables) of an ECDH peer's point are computed outside the timed part in rows `verify_one` (a single key), `verify_table` (a key for each input) and `ecdh_one` (a single peer).

| library | operation | calls |
|---|---|---|
| aws-lc, boringssl, openssl | mul_base | EC_POINT_mul, EC_POINT_point2oct |
| aws-lc, boringssl, openssl | mul | EC_POINT_mul, EC_POINT_point2oct |
| aws-lc, boringssl, openssl | ecdh | EC_POINT_oct2point, ECDH_compute_key |
| aws-lc | mul2_vt | ec_point_mul_scalar_public (internal), EC_POINT_point2oct |
| aws-lc, boringssl | mul2 | EC_POINT_mul, EC_POINT_point2oct |
| aws-lc, boringssl, openssl | sign | ECDSA_SIG_free, ECDSA_do_sign; the EC_KEY stores the scalar, with nothing precomputed |
| aws-lc, boringssl, openssl | verify | ECDSA_do_verify; the EC_KEY stores the point and no table |
| aws-lc, boringssl, openssl | keygen | EC_KEY_free, _new, _set_group, _generate_key, EC_POINT_point2oct |
| aws-lc, boringssl, openssl | ecdhe | the keygen and ecdh calls above |
| aws-lc, boringssl, openssl | hash | SHA256/384/512 |
| aws-lc | fe_mul (P-384) | bignum_montmul_p384 |
| aws-lc | fe_sqr (P-384) | bignum_montsqr_p384 |
| aws-lc | fe_inv (P-384) | bignum_montinv_p384, bignum_add_p384 |
| aws-lc | fe_mul (P-521) | bignum_mul_p521 |
| aws-lc | fe_sqr (P-521) | bignum_sqr_p521 |
| aws-lc | fe_inv (P-521) | bignum_inv_p521, bignum_add_p521 |
| aws-lc | mul_base (25519) | X25519_public_from_private |
| aws-lc | ecdh (25519) | X25519 |
| aws-lc | hash (25519) | SHA256 |
| aws-lc | sign (25519) | ED25519_sign on a 32-byte message |
| aws-lc | verify (25519) | ED25519_verify; decodes the key |
| openssl | mul2_vt | EC_POINT_mul, called as in verification; EC_POINT_point2oct |
| rustcrypto | mul_base | ProjectivePoint::mul_by_generator, to_affine (with the precomputed-tables feature) |
| rustcrypto | mul | ProjectivePoint * Scalar, to_affine |
| rustcrypto | ecdh | PublicKey::from_sec1_bytes, ecdh::diffie_hellman |
| rustcrypto | mul2_vt | mul_by_generator_and_mul_add_vartime, to_affine |
| rustcrypto | sign | SigningKey::sign_prehash (nonce following RFC 6979) |
| rustcrypto | verify | VerifyingKey::verify_prehash; the key stores the point and no table |
| rustcrypto | keygen | SecretKey::generate (getrandom), public_key |
| rustcrypto | ecdhe | EphemeralSecret::generate, public_key, from_sec1_bytes, diffie_hellman |
| ring | sign | EcdsaKeyPair::sign; hashes the 32-byte message; nonce from getrandom and a hash |
| ring | verify | UnparsedPublicKey::verify; decodes the key and hashes the 32-byte message |
| ring | ecdhe | EphemeralPrivateKey::generate, compute_public_key, agree_ephemeral |
| graviola | mul_base | StaticPrivateKey::public_key_uncompressed |
| graviola | ecdh | PublicKey::from_x962_uncompressed, diffie_hellman |
| graviola | sign | SigningKey::sign; hashes the 32-byte message; nonce following RFC 6979 with randomness |
| graviola | verify | VerifyingKey::verify; hashes the 32-byte message |
| graviola | keygen | StaticPrivateKey::new_random (getrandom), public_key_uncompressed |
| graviola | ecdhe | PrivateKey::new_random, public_key_uncompressed, diffie_hellman |
| verified-garbage | mul_base | PrivateKey::public_key |
| verified-garbage | ecdh | PublicKey::from_bytes, PrivateKey::exchange; validates the point |
| verified-garbage | sign | PrivateKey::sign_prehashed (nonce following RFC 6979) |
| verified-garbage | verify | PublicKey::verify_prehashed; the key stores bytes, which are validated in every call |
| verified-garbage | keygen | getrandom, PrivateKey::from_bytes, public_key |
| fiat-crypto | fe_mul (P-384) | fiat_p384_mul, inlined into the loop |
| fiat-crypto | fe_sqr (P-384) | fiat_p384_square, inlined into the loop |
| fiat-crypto | fe_mul (P-521) | fiat_p521_carry_mul, inlined into the loop |
| fiat-crypto | fe_sqr (P-521) | fiat_p521_carry_square, inlined into the loop |
| go | mul_base | nistec ScalarBaseMult, Bytes |
| go | mul | nistec ScalarMult, Bytes |
| go | ecdh | crypto/ecdh NewPublicKey, ECDH |
| go | mul2 | nistec ScalarBaseMult, ScalarMult, Add, Bytes |
| go, small-go | nothing | the transition into Go and back out |
| go | sign | crypto/ecdsa SignASN1 (hedged nonce); the key is cached after parsing |
| go | verify | crypto/ecdsa VerifyASN1; decodes the key again |
| go | keygen | crypto/ecdh GenerateKey |
| go | ecdhe | crypto/ecdh GenerateKey, NewPublicKey, ECDH |
| small | mul_base | fastp_public_key |
| small | ecdh | getrandom for the seed (32 bytes for the [random scale](../writeup/04-variable-base.md#random-scale) of the peer's point), fastp_ecdh; decodes and validates the point |
| small | sign | RFC 6979 with AWS-LC's HMAC, fastp_sign; no caching |
| small | verify | fastp_verify; decodes and validates the key |
| small | keygen | getrandom, fastp_public_key |
| small | ecdhe | the keygen and ecdh calls above |
| small | verify_one | fastp_verify_prepared; one key |
| small | verify_table | fastp_verify_prepared; a key for each input, and 32 signatures under each key |
| small | ecdh_one | fastp_ecdh_prepared; one peer |
| small-go | ecdh | PrivateKey.ECDHBytes; decodes and validates the point |
| small-go | sign | PrivateKey.SignRaw (RFC 6979 with 32 random bytes); the key is cached after parsing |
| small-go | verify | VerifyBytes; decodes and validates the key |
| small-go | keygen | GenerateKey, PublicKeyBytes |
| small-go | verify_one | PublicKey.VerifyRaw; one key from NewPublicKey |
| small-go | verify_table | PublicKey.VerifyRaw; a key for each input |
| small-go | ecdh_one | PrivateKey.ECDHWith; one peer from NewPeer |
| small-go | prepare_key, prepare_peer | NewPublicKey, NewPeer; on keys that the standard library has parsed |
