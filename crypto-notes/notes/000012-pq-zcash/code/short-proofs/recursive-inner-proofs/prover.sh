#!/bin/bash
# prover.sh [lean]: runs the prover and verifier of H and Sv. Writes faults.out and times.out, and with lean also lean_agreement.out.
cd "$(dirname "$0")"; W=../../shared/recursive-proof; X=$W/target/release
(cd "$W" && RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}" cargo build --release -p inner) || exit 1
$X/inner_faults > faults.out
$X/inner_times > times.out
[ "$1" = lean ] || exit 0
exe="python3 ../../../lean/build.py --exe"; A="$exe systems/recursive-machine-checks/tools/InnerColumns.lean"
B="$exe short-proofs/self-verifying-proof-coding/cube-root/run/InnerColumns.lean"
agree() { # format, strings, Lean program, its argument
  T=$(mktemp -d) || exit; $X/inner_columns $1 $2 $T > $T/ours; $3 $4 $2 $T > $T/lean
  echo "$1: $2 strings, $(grep -c true $T/ours) accepted; start string, record and verdicts equal Lean's: $(cmp -s $T/ours $T/lean && echo yes || echo NO)"
  rm -r "$T"
}
{ agree h 300 "$A" h; agree s 300 "$A" s; agree hc 150 "$B" h; agree sc 150 "$B" s; } > lean_agreement.out
