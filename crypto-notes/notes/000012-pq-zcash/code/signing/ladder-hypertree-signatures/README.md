# Code for ladder hypertrees

This folder has the reference signer for [ladder hypertrees](../../../notes/signing/ladder-hypertree-signatures.md), and the scripts behind that page's counts and bounds. Stored outputs end in `.out`.

## The reference signer

`reference/` is the Rust crate `ladder`.

| Module | What it is |
| --- | --- |
| `signer` | The verifier, and a signer with two passes and a gate, for coded, uncoded and skip ladders in the format of Section B. It has none of the other defenses of Section H |
| `guarded` | The signer with all the defenses of Section H: approval, the recorded request, the fingerprint, whole items, the gate's own key and padding. It also has shared roots, with their verifier |
| `builds` | Tests of firmware builds that deviate when there is no fingerprint, and of signing under a public filler key |
| `checks` | Tests of `guarded`: signatures that break one check of its verifier, and passes that differ only in the gate's context |
| `profile` | A one-pass signer for coded and uncoded ladders of any shape, used for counts and toy forgeries. It has its own address format, with a 64-bit identifier, and computes no tags |
| `forge` | Forgers against `profile`, which show what each check prevents and what a reused ladder gives away |

The circuits take their signatures from `signer`. The code is not constant time, and its tests and programs use fixed seeds.

In `reference/`, two programs print figures.

- `cargo run --release --bin counts` gives the calls and bytes of each parameter set, the price of shared roots, and the length of a padded pass. Besides the sets on the page, it has one of 729 calls, which shows how more and shorter trees trade a longer verifier for cheaper signing.
- `cargo run --release --bin profiles` compares uncoded and coded sets, and compares rates measured at toy sizes with the formulas. For reused ladders it counts the tries whose pattern lies in opened nodes, and verifies a complete forgery only in a separate short run. For walks it verifies every forgery that it counts.

## Bounds and baselines

The scripts in `counts/` need numpy.

| Script | What it computes |
| --- | --- |
| `cover.py` | The cover bounds, ladder counts, constants of the security bounds for every set on the page, lower bounds and padding. It checks its second moments against `moments.cpp`, which must be built first with the command in its first line |
| `reuse.py` | Sampled moments of the covered fraction, and the bits left in a ladder that has opened several patterns |
| `baseline.py` | Hypertrees of WOTS+C and FORS+C, counted in our unit, and ladder sets for fewer messages. In its output, `tsl` is the top-layer encoding of [Khovratovich, Kudinov and Wagner](https://eprint.iacr.org/2025/889) |

## Cycles on a signing device

[`device/`](device) is the signer of `guarded` as firmware, for the main set with and without shared roots. The program `vectors` in `reference/` gives it the replies to compare.

For the other sets, `python3 cycles.py` in `cortex-m/` emulates the ladder and walk kernels of `kernels.c`, applies a Cortex-M4 timing model with no wait states, and sums the cycles for each set. The kernels use the format of `profile`. The script checks the ladder kernel against `labels.txt`, which is the output of `--bin profiles dump`, and the others against its own formulas. It needs gcc, clang, the LLVM tools, rust-lld and blake3, and its counts depend on the compiler.

## Circuits

The circuits are modules of [the crate `auth`](../../shared/blake3-proof/auth/src) in [the shared prover](../../shared/blake3-proof).

| Module | What it verifies |
| --- | --- |
| `quorum` | Signatures in the format of Section B, with the rule for two signature checks |
| `coded` | Coded ladders with shared roots. Its options choose among three address layouts, and whether the heights are fixed or read from the key |
| `skip` | Skip ladders, in two layouts. The second leaves out the bound on the sum of the steps, so the page's proofs do not cover it |
| `hypertree` | Uncoded ladders |

The last three serve to compare costs, and have their own bit layouts and test signers.

`payment_counts.sh` prints the counts and proof sizes of a payment with two inputs and two outputs, under `quorum`, `coded` and `hypertree`, and under two [walk signatures](../../../notes/signing/walk-signatures.md). `payment_times.sh` times the same payments on one core, with their peak memory, and times merging 128 of them. Its saved output is from an Intel Xeon Platinum 8375C (Ice Lake, 2.9 GHz). Run `RUSTFLAGS="-C target-cpu=native" cargo build --release` in the shared prover first.

`tests.sh` runs the tests of the reference crate and of these four modules, and writes `reference/tests.out` and `circuit_tests.out`. The four tests reported there as filtered out belong to the module `one_call`, which verifies [the preimage-proof signature](../../../notes/signing/one-call-device-signatures.md).
