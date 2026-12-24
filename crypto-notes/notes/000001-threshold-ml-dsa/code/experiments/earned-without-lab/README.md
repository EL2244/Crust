# earned-without-lab

The crate exercises [rime-earned](../../rime-earned), the implementation of [Rime with earned responses](../../../ideas/test-split/rime-earned.md) (specification: [specs/rime-earned.md](../../../specs/rime-earned.md)). Its tests target the build that leaves the test feature `trial-rows` disabled. Builds for real keys are configured this way.

## Isolation

This crate must not be run together with other crates. [code/README.md](../../README.md) explains why. The tests fail whenever `trial-rows` is enabled while `trial`, the feature of this crate that turns it on, is disabled.

## Running the tests

In the `code` directory:

- `cargo test -p earned-without-lab` runs the quick tests, which finish in three minutes.
- Appending `-- --ignored` runs the tests that generate files and signatures, and one key check (35 minutes on 12 cores).
- Passing `--features trial` runs the same tests on the build with `trial-rows` enabled.
- `WRITE_VECTORS=1` together with `-- --include-ignored` regenerates the files in `vectors`.

## Coverage

Test files import the rime-earned drivers by path and never reach past their public interface.

1. Parameter sets. The tests require the parameter sets present to be precisely the listed ones, describe and parse each of them, and expect rejection of a description under the number of a test parameter set.
2. Keys. For parameter set 13 the tests generate and load keys in two ways, from a dealer and from the five-round key generation.
3. Signatures (ignored by default). On parameter sets 12, 13 and 17 the tests generate a file and sign through hosts, and each signature must pass stock verifiers.

Both builds must arrive at identical digests of descriptions, keys, files and signatures.

## Verification

These tests have no Lean formalization. The changes listed in `tests/mutants.tsv` are each confined to one of the two builds, and under each of them a test fails.

## Limitations

- The digests come from the crate under test, so they attest that the two builds agree; no independent program computes them.
- Rejection is tested only for the two rounds of a [fixed set](../../../specs/rime-earned.md#5-keys-of-a-fixed-set) before its check, runs on pieces and groups, Commit, Open and Refine.
- One ignored test, `one_party_runs_its_whole_check`, runs the complete key check of one party on parameter set 5, in about an hour and a half of core time on the test build. No other check runs, which is why no key is created for a fixed set or on parameter set 5. No key is created on parameter set 14 either.
- `check.sh earned-without-lab` skips the ignored tests and with them the generation of any signature and of any key on replicated pieces. `check.sh long earned-without-lab` runs them.
- A change of the drivers that calls into the test feature shows only in a build of this crate alone.
- [Glaze's floating-point maker](../../glaze/centred) makes the files. On machines where it emits different bytes, the checks that need the files are skipped with a note (`SAME_FILES=1` upgrades this to an error), and the stock verifiers are then the sole test of the signature.
