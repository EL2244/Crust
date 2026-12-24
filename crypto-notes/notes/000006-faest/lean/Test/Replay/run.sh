#!/bin/bash
# usage: Test/Replay/run.sh [rep3] [shamir] [signing]      (default: all; see TESTS.md)
# Rust writes transcripts, and the parties of the Lean definitions must send the same bytes.
# OUT is the build folder, and JOBS the number of parallel jobs.
set -eo pipefail; ulimit -s unlimited; export LEAN_ABORT_ON_PANIC=1 PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")/../.."; OUT=${OUT:-$PWD/.lake/test}; RUST=../potluck/rust; mkdir -p "$OUT"
Q=\"$OUT\" # for xargs

part_rep3() {
  python3 Test/Potluck/build.py "$OUT" replay-rep3
  mkdir -p "$OUT/rep3"
  # The program, and the number of attacks by each party.
  for job in "folds 0" "wide 0" "tiles 0" "small 8" "early 6" "nogates 12" "tiny 30"; do
    set -- $job
    (cd "$RUST"; cargo run -q --release -p tf-rep3 --example replay_rep3 crates/tf-rep3/examples/calls/$1.txt $2) > "$OUT/rep3/$1.txt"
  done
  (cd "$RUST"; cargo run -q --release -p tf-rep3 --example replay_rep3 crates/tf-rep3/examples/calls/small.txt 0) > "$OUT/rep3/whole.txt"
  {
    echo "WHOLE=1 $Q/replay-rep3 $Q/rep3/whole.txt"
    for name in folds wide tiles small early nogates tiny; do echo "$Q/replay-rep3 $Q/rep3/$name.txt"; done
  } | xargs -L 1 -P "${JOBS:-4}" env | sort
  python3 Test/Replay/planted.py "$OUT" rep3 tf-rep3
}

part_shamir() {
  python3 Test/Potluck/build.py "$OUT" replay-shamir
  mkdir -p "$OUT/shamir"
  # The program, the number of attacks by each of three coalitions, and how many honest members are replayed in each run.
  jobs=("folds 0 3" "wide 0 3" "kings 0 4" "nine-seeded 0 9" "seven-dealt 1 7" "five-dealt 2 5" "five-seeded 2 5" "three-dealt 3 3" "three-seeded 3 3"
    "tiny-seven 8 7" "tiny-five 12 5" "tiny-three 20 3" "early 4 4" "nogates 12 7" "not-bits 0 1" "other-bits 0 1" "whole 0 3")
  for job in "${jobs[@]}"; do
    set -- $job
    (cd "$RUST"; cargo run -q --release -p tf-shamir --example replay_shamir crates/tf-shamir/examples/calls/$1.txt $2) > "$OUT/shamir/$1.txt"
    echo "$([ $1 = whole ] && echo WHOLE=1) MEMBERS=$3 $Q/replay-shamir $Q/shamir/$1.txt"
  done | xargs -L 1 -P "${JOBS:-4}" env | sort
  MEMBERS=3 python3 Test/Replay/planted.py "$OUT" shamir tf-shamir
}

part_signing() {
  python3 Test/Potluck/build.py "$OUT" replay-signing
  transcript() { (cd "$RUST"; cargo run -q --release -p tf-cli --example replay_signing "$@"); }
  mkdir -p "$OUT/signing"; names=$(transcript); [ -n "$names" ]
  for name in $names; do transcript $name > "$OUT/signing/$name.txt"; done
  echo "$names" | xargs -P "${JOBS:-4}" -I{} "$OUT/replay-signing" "$OUT/signing/{}.txt" | sort
  python3 Test/Replay/planted.py "$OUT" signing tf-cli
}

[ $# = 0 ] && set -- rep3 shamir signing
for part in "$@"; do "part_$part"; echo "passed: $part"; done
