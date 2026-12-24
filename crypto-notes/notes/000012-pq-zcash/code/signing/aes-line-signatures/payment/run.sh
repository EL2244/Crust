#!/bin/sh
# Sizes of the payment circuit and its proof for each verifier. With an argument, also the median times of that many runs on one core.
# "sh run.sh forge" tries payments that lack a signature. The first row has no signature check. The preimage-proof signature and the hypertree are timed in their own folders.
# The last two stand in for Rijndael-256: 300 hash calls, and twice the field work of the folded verifier.
set -e
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1
cargo build -q --release --locked
B=${CARGO_TARGET_DIR:-target}/release/wallet_proof
[ "$1" != forge ] || exec "$B" forge
[ -z "$1" ] || grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //'
"$B" pad=0,0,0,0 1 $1
for s in four-fold four three-fold
do "$B" $s 1 $1; "$B" $s 2 $1; done
for s in preimage hypertree
do "$B" $s 1; "$B" $s 2; done
"$B" pad=300,1100,730,4500 1; "$B" pad=300,1100,730,4500 2
