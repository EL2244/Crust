# An example Schnorr scheme

When a signature includes its point R, a verifier can use [half-size scalars](../../writeup/08-verification.md#half-size-scalars) and can check many signatures [in a batch](../../writeup/08-verification.md#batch-verification). This directory holds such a scheme on P-521, specified in [SPEC.md](SPEC.md), as a full workload for those methods of [this note](../../README.md), one that includes hashes and compressed points. It is written in C and uses the public calls of the [C implementation](../../code/small/C.md). The scheme is not a standard.

On six server cores, a batch of three or more signatures is quicker than single verifications, and a batch of 64 is 2.9 to 4.2 times as quick. A single verification, which takes two square roots to decompress the key A and R, is 0.71 to 0.82 times as fast as ECDSA verification, which takes none and on some cores runs [routines](../../code/small/MACHINE.md#routines), whole scalar multiplications in assembly. If the ECDSA key is also compressed, the ratio is 0.88 to 1.07, which means that half-size scalars gain at most a few per cent. Signing takes 1.08 to 1.14 times as long as [k]G. The [layout of one Keccak state in 256-bit registers](#hashing) and the [arithmetic modulo the group order](#arithmetic-modulo-n) also have uses outside the scheme.

    make check     # against spec.py, and the tests on secrets; minutes
    make faults    # planted faults, each of which a test has to catch
    make taint     # under the patched Valgrind
    sh ../../bench/ablations/verification/run.sh my-machine schnorr   # timings
    python3 ranges.py                                                 # the figures below, from the stored timings

## Functions

The functions are in [schnorr.h](schnorr.h).

| function | calls |
|---|---|
| `schnorr_init` | `fastp_init`, and `fastp_extend` for the programs of the [further calls](../../code/small/C.md#further-calls) |
| `schnorr_keygen`, `schnorr_sign` | `fastp_public_key`, for A = [a]G and R = [r]G |
| `schnorr_verify` | `fastp_decompress` on A and R, then `fastp_check_claim` on the *claim* [s]G = R + [c]A |
| `schnorr_verify_batch` | `fastp_decompress` on 16 points at a time, then `fastp_check_claims`; for fewer than three signatures, each is verified separately |

## Notes for callers

- Signing reads the key, the context and the message twice. They must not change before it returns, because one nonce used with two challenges reveals the key. Verification reads keys, signatures and messages once, but in a batch the context and the lengths of the messages must not change during the call.
- The 32 random bytes of a batch are fresh and unknown to the signers. The batch in C uses [other weights](SPEC.md#the-batch-verifier-in-c) than the definition does; that the same bounds hold is argued.
- A batch needs 282 KiB plus 412 bytes per signature.
- A sender can slow verification down with valid signatures. If R = A, a single verification takes 1.7 to 1.9 times as long. If one signature is sent twice, a batch of 64 can fall back to single checks, which take 3.4 to 4.2 times as long as an ordinary batch (6.0 to 7.5 times as long if each signature also has R = A). [Slower inputs](../../writeup/08-verification.md#worst-case-inputs) are in chapter 8.
- The hash and the arithmetic modulo n operate on secrets, and they are compiled C, with no form in assembly. They share [the limits of the portable code](../../code/small/C.md#secrets). They also run without DIT, Arm's mode for data-independent timing, and without the [64 stores of zero](../../code/small/C.md#constant-time) at the start of the calls on keys.
- Clearing is a best effort for optimized builds. The caller clears the key.

## Cost of verification

| | ECDSA verification over a verification | the same, with a compressed ECDSA key | share of the two roots |
|---|---|---|---|
| Cascade Lake | 0.79 | 0.88 | 0.18 |
| Ice Lake | 0.81 | 1.05 | 0.22 |
| Granite Rapids | 0.77 | 1.00 | 0.22 |
| Zen 3 | 0.71 | 0.89 | 0.18 |
| Zen 4 | 0.82 | 1.07 | 0.22 |
| Neoverse V2 | 0.75 | 0.90 | 0.32 |

*Back-to-back calls on messages of 32 bytes, under the detected [CPU feature word](../../code/small/MACHINE.md#backends), as are all figures on this page unless backends are named ([rows](../../bench/ablations/results/ice-lake/schnorr.csv), [method](../../bench/ablations/verification/README.md)). Quotients are ratios of times on Intel's cores and ratios of cycles on the other cores, since the cores of one host can run at different clocks, as they do on Zen 3. ECDSA verification is given the digest.*

The column with a compressed key is the closer comparison. ECDSA with a compressed key does about as much work as the usual check of a Schnorr signature, which decodes A, computes [s]G − [c]A and compares the encoding of the result with the bytes of R. Compared with it, half-size scalars save a fifth of the doublings for the teeth of [the comb](../../writeup/04-variable-base.md#one-sign-per-base) but need a second root. The challenge takes at most 0.8% of a verification.

Without routines, the values in the column are between 0.90 and 1.08 across all [backends](../../code/small/MACHINE.md#backends). They are highest in ifma and avx2, where the second root runs in parallel with the first. They are between 0.97 and 1.03 in ifma128, mulx and portable, and between 0.90 and 0.99 in the assembly for AArch64, where the two roots run one after the other. ECDSA gains where its verification runs routines, which the [further calls](../../code/small/C.md#further-calls) do not. This happens on Cascade Lake, Granite Rapids and Zen 3.

## Batches

<img src="../../figures/08-batch.png" width="540" alt="Time per signature relative to a single verification in the same backend, against batch size from 2 to 128, both axes logarithmic, P-521 on Ice Lake. A grey band gives the range over five backends. It falls from between 1.10 and 1.28 at 2 signatures to between 0.80 and 0.90 at 3 and between 0.46 and 0.51 at 6, rises slightly at 8, and levels off between 0.27 and 0.34 for 64 signatures and more. The backend mulx ends at 0.34, and ifma ends at 0.30.">

*Time per signature in a batch over the time of a single verification, for valid signatures under different keys, with the batch used at every size.*

| | a verification over one signature of 64 | ECDSA verification over one signature of 64 |
|---|---|---|
| Cascade Lake | 2.91 | 2.31 |
| Ice Lake | 3.32 | 2.68 |
| Granite Rapids | 4.19 | 3.22 |
| Zen 3 | 3.83 | 2.71 |
| Zen 4 | 3.50 | 2.88 |
| Neoverse V2 | 3.60 | 2.69 |

In every backend, a batch of three signatures takes 0.75 to 0.92 of the time of single verifications, and a batch of two takes 0.95 to 1.31 of that time. [Tables](../../writeup/08-verification.md#batch-verification) of signed sums cover seven points each, and the keys of six signatures fill a table together with G. Six signatures therefore cost less per signature than eight, except on Granite Rapids, where the sixteen roots of eight signatures run in 512 bits. A long batch is checked in groups of at most 83 signatures, and 128 signatures cost as much per signature as 64.

In a batch of 64, the claims take 59 to 68% of the time, the roots take 27 to 38% and the challenges take at most 1.6%. When the signatures share one key, a batch takes 0.63 to 0.67 of the time, and the key is still decoded for each signature.

## Hashing

Fast curve arithmetic makes the hashing show in the total cost. Besides $[k]G$, signing a message of 32 bytes with an empty context, starting from the seed of the key, takes six sequential Keccak permutations. Storing the secret scalar $a$, the nonce prefix and, for a fixed context, the sponge state after a constant first block in an expanded key removes three of them. The example stores the scalar and the prefix, and so signs with four permutations.

Compiled with -DSHAKE256_TARGET='"avx2"' or '"avx512vl"', [shake256.h](shake256.h) lets the scalar code use BMI2 and hashes four messages in parallel (eight with -DSHAKE256_LANES=8), and the challenges of a batch are hashed this way. Under AVX-512VL, -DSHAKE256_WIDTH=128 represents one state as *pairs* of rows in 128-bit registers, and -DSHAKE256_WIDTH=256 represents it as six *lines* (described below) in 256-bit registers. For the timings above, the backend ifma uses the lines, ifma128 uses the pairs, mulx and avx2 use the target avx2, and the other backends use plain C.

| | cycles a block: plain C | with BMI2 | pairs | lines | signing over [k]G |
|---|--:|--:|--:|--:|---|
| Cascade Lake | 1,672 | 1,248 | 780 | 646 | 1.08 |
| Ice Lake | 1,349 | 1,059 | 731 | 662 | 1.13 |
| Granite Rapids | 1,123 | 832 | 711 | 632 | 1.13 |
| Zen 3 | 1,158 | 979 | | | 1.11 |
| Zen 4 | 1,136 | 948 | 694 | 686 | 1.14 |
| Neoverse V2 | 781 | | | | 1.10 |

With the lines, signing takes 4 to 7% less time than with plain C.

The 256-bit layout depends on the step $\pi:(x,y)\mapsto(y,2x+3y)$ being linear on $𝔽_5^2$. The 24 non-zero positions lie on six lines through the origin, with four points on each line. $\pi$ permutes these six lines in a single cycle. With one register per line and a seventh for the origin, applying $\pi$ amounts to moving entire registers and multiplying the lane index by a unit modulo 5.

If rows 2 and 3, together with two words of row 0, are stored in complemented form, the four lanes of each line other than row 0 all compute one and the same three-input function. When the inputs have been gathered by blends and by two permutations for row 0 and the origin, $\chi$ is computed with one ternary instruction on each of these five lines, with two on row 0 and one on the origin. The same six lines appear in Polyakov's [AVX2 code in OpenSSL](https://github.com/openssl/openssl/blob/master/crypto/sha/asm/keccak1600-avx2.pl), which follows Van Assche.

A state can also be held in five 512-bit registers, each register holding one of five parallel lines whose slope changes from round to round. Note 000003 [implements and proves](../../../000003-fast-mlkem-mldsa/writeup/keccak.md#one-state-with-avx-512) such a layout, at 565 cycles per block on Granite Rapids. The example keeps to 256 bits. A round in five registers averages 31 operations, fewer than the 53 of a round of the six lines, but twelve of the 31 are permutations, all of which contend for a single port. [Scheduled](../../writeup/arguments/keccak-layouts/layouts.py) on a model of the Ice Lake ports, such a round lasts 23 to 24 cycles and a round of the six lines lasts 20 to 23. As gcc 13 orders the instructions, a round of the six lines takes 28 cycles on Ice Lake.

## Arithmetic modulo n

The group order is a power of two minus a number δ of half the length. [order.h](order.h) reduces by [folds](../../writeup/09-field-scalar.md#reduction-for-p-384), which replace the high part of a number by its product with δ. Two folds and one masked correction reduce a hash value, and also $r+ca$, which needs a single reduction ([Lean](../../proofs/NistP/Field/ReduceN.lean) for the bounds). With gcc 13, computing $r+ca$ takes 400 to 660 cycles, which is at most 1.5% of the time of [k]G, and reducing a hash value takes 160 to 280 cycles. A key that stores $a2^{52i}\bmod n$ for each $i$ would turn $s$ into a sum of products with the 52-bit digits of the unreduced hash, reduced by one quotient word ([sizes](../../writeup/arguments/alternatives-points/out/weights.txt)).

## Proofs and tests

The security bounds are in [SPEC.md](SPEC.md#security). They concern the scheme as defined. The files schnorr.h and order.h are tested, not proved. The text of shake256.h is proved to compute SHAKE256 in this note's model of C, both for one string and for four or eight strings in parallel, under [named switches and lengths](../../proofs/NistP/Edge/README.md#shake256) ([Lean](../../proofs/NistP/Edge/Sponge/Cert.lean)); the forms under SHAKE256_WIDTH are tested.

- `make check` runs on every backend of the host and with each form of the hash. It tests the vectors of spec.py, signatures and keys with a wrong bit, reductions at the edges, claims between related points, the bytes t for the weights and the verdicts of the [definition's batch verifier](SPEC.md#definition), and lists of 0 to 86 signatures with and without a false one. It also shows that key generation and signing with different seeds run the same instructions under single-stepping on the detected backend and leave the same bytes on their stack, both on the detected backend and on the portable backend.
- `make faults` shows that each change that [faults.sh](faults.sh) lists fails the test named next to it. Those that need Valgrind or AVX2 are reported as skipped when these are not available.
- `make taint` uses [the patched Valgrind](../../code/small/CHECKS.md#valgrind-for-check-taint) to show that no branch or address in key generation and signing depends on the seed (for the plain hash and the backends portable, mulx, avx2, neon and words).

`taint` and the comparison of stacks pass with gcc 13 and clang 18 at -O1, -O2, -O3 and -Os on x86-64 and AArch64. Registers are not examined, and no timing test by class of key has been run on these functions.

| file | content |
|---|---|
| SPEC.md, spec.py, vectors.txt | the scheme, its model on Python integers, and vectors from the model |
| schnorr.h, order.h, shake256.h | the scheme in C |
| test.c, cases.py, secrets.c, faults.sh | tests |
| time.c, ranges.py | timings |
