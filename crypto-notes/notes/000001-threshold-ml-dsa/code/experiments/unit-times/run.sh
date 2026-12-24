#!/usr/bin/env bash
# Prints the report of runs.txt. Use, from code/ on x86-64 Linux: bash experiments/unit-times/run.sh > experiments/unit-times/runs.txt
set -euo pipefail
[ "$(uname -m)" = x86_64 ] || { echo "not run: this script needs x86-64" >&2; exit 3; }
export RUSTFLAGS="-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false"
core=$(taskset -pc $$ | sed 's/.*: //; s/[-,].*//')
cargo build --locked --quiet --release -p unit-times --example times
echo "# bash experiments/unit-times/run.sh"
echo "# $(sed -n 's/^model name.*: //p' /proc/cpuinfo | head -1), one core; $(rustc -V | cut -d' ' -f1,2); $RUSTFLAGS; $(openssl version | cut -d' ' -f1,2)"
echo "# unit, then the median, the least and the largest of nine runs in ns, and what one unit is"

# speed NAME ALGORITHM BYTES TEXT: nine runs of one second on messages of 16 KiB.
speed() {
  for _ in 1 2 3 4 5 6 7 8 9; do
    taskset -c "$core" openssl speed -mr -seconds 1 -bytes 16384 -evp "$2" 2>/dev/null | awk -F: -v b="$3" '/^\+F:/ { print b * 1e9 / $4 }'
  done | sort -g | awk -v n="$1" -v t="$4" '{ x[NR] = $1 } END { printf "%-28s %9.4f %9.4f %9.4f  %s\n", n, x[5], x[1], x[9], t }'
}
speed openssl-aes-ctr aes-256-ctr 1 "a byte of AES-256 in counter mode, on 16 KiB under one key"
speed openssl-shake256 shake256 136 "a block of 136 bytes hashed, in 16 KiB"
taskset -c "$core" cargo run --locked --quiet --release -p unit-times --example times
echo "# mean load of the machine over the last five minutes: $(cut -d' ' -f2 /proc/loadavg), on $(grep -c '^processor' /proc/cpuinfo) processors"
