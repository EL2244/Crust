# Benchmarks

The timings cover the four suites (parameter sets) of the OPRF, namely P192T (not verifiable, with tags), V192 (verifiable), V192T (verifiable, with tags) and B192 (a verifiable batch). [USE.md](USE.md#1-suites-and-build) describes the suites and the calls.

The tables give running times of the public API as medians in milliseconds on one thread, measured on Zen 4 (AMD EPYC 9R14; x86-64, AVX2, and wasm in Chrome) and Neoverse V2 (aarch64). Both are server cores; phones, Apple cores and Safari are not measured. The sizes of keys and messages are in [SPEC.md](SPEC.md) 2.2. The length of a proof depends on the positions that it opens, so these sizes are means over the coins, computed by params/check.py; the single keys and requests recorded in bench/results.json lie within about a kilobyte of them.

Most of the computation is on the client's side. A V192 request takes 30.1 ms to produce on the AVX2 target and 4.01 ms to answer, compared with 0.036 and 0.13 ms for RFC 9497 over ristretto255. Validating a key takes 18.0 ms. These three V192 calls take around twice as long on Arm and in Chrome.

## The OPRF

|  | keygen | validate | blind | blind_evaluate | finalize | evaluate |
|---|---|---|---|---|---|---|
| P192T, x86-64 | 1298 | 8.74 | 48.1 | 2.88 | 0.22 | 0.20 |
| P192T, AVX2 | 571 | 5.77 | 20.6 | 1.99 | 0.14 | 0.14 |
| P192T, aarch64 | 1347 | 9.90 | 47.0 | 3.15 | 0.17 | 0.18 |
| P192T, Chrome | 1094 | 11.2 | 47.0 | 3.85 | 0.52 | 0.44 |
| V192, x86-64 | 2219 | 28.7 | 69.6 | 5.99 | 0.56 | 0.16 |
| V192, AVX2 | 847 | 18.0 | 30.1 | 4.01 | 0.39 | 0.12 |
| V192, aarch64 | 2250 | 32.3 | 69.3 | 7.14 | 0.44 | 0.16 |
| V192, Chrome | 1864 | 40.2 | 68.8 | 8.66 | 1.20 | 0.32 |
| V192T, x86-64 | 2017 | 53.1 | 83.2 | 8.78 | 0.56 | 0.20 |
| V192T, AVX2 | 760 | 33.2 | 37.1 | 5.74 | 0.39 | 0.15 |
| V192T, aarch64 | 1968 | 61.2 | 84.4 | 10.7 | 0.45 | 0.20 |
| V192T, Chrome | 1831 | 75.0 | 85.0 | 12.1 | 1.19 | 0.39 |
| B192, x86-64 | 1865 | 50.4 | 189 | 93.3 | 31.1 | 0.18 |
| B192, AVX2 | 757 | 32.0 | 91.2 | 48.0 | 13.5 | 0.14 |
| B192, aarch64 | 1903 | 58.5 | 200 | 99.6 | 29.6 | 0.20 |
| B192, Chrome | 1709 | 71.2 | 216 | 168 | 68.7 | 0.35 |
| P-384 VOPRF, x86-64 | 0.75 | – | 0.88 | 4.56 | 5.38 | 0.88 |
| P-384 VOPRF, AVX2 | 0.74 | – | 0.88 | 4.54 | 5.36 | 0.88 |
| P-384 VOPRF, aarch64 | 0.80 | – | 0.95 | 4.91 | 5.80 | 0.95 |
| P-384 VOPRF, Chrome | 2.38 | – | 2.90 | 14.5 | 17.2 | 2.90 |
| ristretto255 VOPRF, x86-64 | 0.016 | – | 0.036 | 0.13 | 0.17 | 0.036 |
| ristretto255 VOPRF, AVX2 | 0.016 | – | 0.036 | 0.13 | 0.17 | 0.036 |
| ristretto255 VOPRF, aarch64 | 0.016 | – | 0.058 | 0.21 | 0.27 | 0.058 |
| ristretto255 VOPRF, Chrome | 0.033 | – | 0.11 | 0.42 | 0.52 | 0.11 |

The column keygen times `generate`, which samples a fresh key; `from_seed`, which derives one from a seed, computes the key twice. Grinding in the proof that the public key is well formed needs a variable number of hashes and the column is measured over 9 keys, which makes it useful for comparing targets but not suites. The times include the measures against faults: every server call computes a checksum over the loaded key, and blind_evaluate decrypts each request twice. For B192, blind, blind_evaluate and finalize cover all 31 outputs of a batch.

The last rows time RFC 9497 on a single element, proof included, with RustCrypto for P-384 and, for ristretto255, a timing-only implementation on curve25519-dalek. The P-384 rows are not a tuned baseline. Their keygen, one scalar multiplication by the general method, is around 5 times as slow as an ECDH in AWS-LC and 23 times as slow as one in the C implementation of [note 000002](../../000002-fast-p521-p384/README.md) (146 and 33 µs, [measured there](../../000002-fast-p521-p384/bench/results/verified-garbage-cores.csv) on Zen 4).

## Spread and memory

The times of blind and keygen vary with grinding and with restarts of the provers. The first row gives the medians of keygen over 150 keys, for comparing suites.

|  | P192T | V192 | V192T | B192 |
|---|---|---|---|---|
| keygen on 150 keys, AVX2: median; mean (ms) | 501; 654 | 640; 813 | 884; 1010 | 824; 980 |
| blind, AVX2: p10; p90 (ms) | 17.3; 26.1 | 26.5; 38.6 | 32.4; 51.7 | 82.4; 111 |
| peak heap of validate (MB) | 5.9 | 16 | 30 | 29 |
| peak heap of blind (MB) | 3.8 | 5.1 | 7.0 | 22 |
| peak heap of blind_evaluate (MB) | 1.3 | 2.4 | 3.7 | 16 |
| wasm memory (MB) | 6.8 | 17 | 32 | 31 |

Peak heap is the heap memory that a single call adds. Wasm memory is read in the timing program after one validate and one request. The client's wasm file has 356 kB, or 108 kB after Brotli compression, as recorded by `run.sh build`.

## Tokens and passwords

|  | x86-64 | AVX2 | aarch64 | Chrome |
|---|---|---|---|---|
| Argon2id | 152 | 152 | 138 | 162 |
| tokens V192 check key | 30.0 | 19.8 | 33.7 | 42.3 |
| tokens V192 request | 71.4 | 30.6 | 71.1 | 70.4 |
| tokens V192 issue | 5.98 | 4.04 | 7.10 | 8.68 |
| tokens V192 finalize | 0.66 | 0.45 | 0.53 | 1.28 |
| tokens V192 redeem | 0.13 | 0.088 | 0.10 | 0.28 |
| tokens V192 refuse, Merkle path changed | 0.62 | 0.53 | 0.76 | 0.81 |
| tokens B192 check key | 53.2 | 35.2 | 58.8 | 73.6 |
| tokens B192 request | 191 | 91.2 | 198 | 218 |
| tokens B192 issue | 93.1 | 47.7 | 97.2 | 168 |
| tokens B192 finalize | 31.7 | 14.0 | 29.7 | 68.9 |
| tokens B192 redeem | 0.13 | 0.089 | 0.10 | 0.28 |
| tokens B192 refuse, Merkle path changed | 1.69 | 1.37 | 2.31 | 2.40 |
| passwords P192T harden, request | 53.2 | 22.7 | 52.0 | 51.7 |
| passwords P192T harden, answer | 3.03 | 2.12 | 3.29 | 4.00 |
| passwords P192T harden, finish | 149 | 153 | 134 | 166 |
| passwords P192T refuse, Merkle path changed | 0.62 | 0.53 | 0.61 | 0.79 |

These calls are timed without network or file access. In the token rows (Privacy Pass; USE.md, section 5), *check key* is the client's validation of the issuer's key; *request*, *issue* and *finalize* are the client's request, the issuer's answer and the client's step that derives tokens from it, each for 31 tokens in B192; and *redeem* is the origin's check of a single token. In the password rows (hardening; USE.md, section 6), *request* and *finish* are the web server's steps before and after the service's *answer* within one login. Argon2id runs with 64 MiB, 3 passes and 4 lanes. The rows *refuse* give the time to refuse a request that differs in one bit of the named part, for instance a Merkle path of the proof.

## Method

Calls run with fixed coins and under the allocator that wipes freed memory; sample k receives the same coins on every target and, on the native targets, also the same position within the stack's page. Each sample is the fastest of several passes (two for the keygen of the suites). Cells for the four suites in the first table are medians of 9 (keygen), 5 (validate), 41 (blind), 7 (blind_evaluate), 5 (finalize), 7 (evaluate) samples, while the other rows, keygen on 150 keys aside, use 5 to 15 samples. The slowest pass takes at most 4% longer than the fastest in the median row of each target, and 35% longer in the worst row. Page faults slow a first call down.

For the targets x86-64 and AVX2 the library caps its run-time choice of vector code at the target's level, while argon2, sha2 and curve25519-dalek select their own vector code. The aarch64 target uses the default build, and Chrome runs wasm on x86-64. The tool versions are rustc 1.99.0-nightly (d453bdd8f 2026-08-14); node on x86 v22.23.3; node on a64 v22.23.3; Google Chrome for Testing 153.0.8010.12; Mozilla Firefox 155.0.

The file bench/results.json has more than the tables: p10, p90 and means; results for AVX-512, Node and Firefox and for V192T in the applications; and the hash (d7db9b7dc4a73ef3) of the library's Rust sources that were timed. That hash leaves out test modules, the compiler, the profile and the build scripts.

The measurements can be repeated by running `tools/bench/final/run.sh build OUT`, followed by `run.sh time OUT` on an x86-64 machine and on an arm64 machine, and lastly `tools/bench/final/report.py OUT` and `writeup/gen.py docs`. `run.sh ssbd OUT LABEL` prints the lines of results/ct/ssbd.csv for the processor at hand.
