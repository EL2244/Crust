#!/usr/bin/env bash
# Tests and times both builds, and prints the report of runs.txt. Use, from code/ on x86-64 Linux: bash experiments/nibble-sums/run.sh > experiments/nibble-sums/runs.txt
set -euo pipefail
[ "$(uname -m)" = x86_64 ] || { echo "not run: this script needs x86-64" >&2; exit 3; }
core=$(taskset -pc $$ | sed 's/.*: //; s/[-,].*//')
echo "# bash experiments/nibble-sums/run.sh"
echo "# $(sed -n 's/^model name.*: //p' /proc/cpuinfo | head -1), one core; $(rustc -V | cut -d' ' -f1,2)"
echo "# name, then the median, the least and the largest of five runs, and the unit"
for flags in "256 -Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx" "512 -Ctarget-cpu=x86-64-v4 -Ctarget-feature=+adx,-prefer-256-bit"; do
  read -r bits cpu features <<<"$flags"
  export RUSTFLAGS="$cpu $features -Cllvm-args=-x86-cmov-converter=false"
  echo "# products on $bits bits: $RUSTFLAGS"
  cargo test --locked --quiet --release -p nibble-sums >/dev/null 2>&1
  cargo build --locked --quiet --release -p nibble-sums --example times 2>/dev/null
  taskset -c "$core" cargo run --locked --quiet --release -p nibble-sums --example times 2>/dev/null | sed "s/^/$bits-/"
done
