#!/bin/sh
# Runs the tests without the fault sweeps, as mutants.toml in the note's folder needs them.
#
#   scripts/targeted.sh [avx2] [--no-run] CRATE...
set -eu
cd "$(dirname "$0")/.."
export CARGO_PROFILE_RELEASE_DEBUG=0 CARGO_PROFILE_RELEASE_INCREMENTAL=true CARGO_BUILD_JOBS=3 RUST_TEST_THREADS=3
if [ "$1" = avx2 ]; then
    export RUSTFLAGS="-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+aes,+pclmulqdq" CARGO_TARGET_DIR=target/avx2
    shift
fi
sweeps='wire_faults insider_faults selective_failure rep3_keys shamir_keys rep3_presigning shamir_presigning
    signing rep3_signing_under_v3'
exec cargo test --locked --release --tests $(echo "$@" | sed -E 's/(^| )([a-z])/ -p \2/g') -- --exact $(printf -- '--skip %s ' $sweeps)
