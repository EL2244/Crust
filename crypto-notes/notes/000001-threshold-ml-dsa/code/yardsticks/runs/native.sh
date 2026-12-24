#!/usr/bin/env bash
# Runs the benchmark at 17 of 25 under its usual flags and for the processor's own instruction set, and prints the
# times side by side. Use, from code/ on x86-64 Linux: bash yardsticks/runs/native.sh > yardsticks/runs/native.txt
set -euo pipefail
[ "$(uname -m)" = x86_64 ] || { echo "not run: this script needs x86-64" >&2; exit 3; }
rows=$(mktemp -d)
trap 'rm -rf "$rows"' EXIT
rest="-Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false"
for cpu in x86-64-v3 native; do
  BENCH_FLAGS="-Ctarget-cpu=$cpu $rest" ROWS=$rows/$cpu.jsonl bash bench.sh yardsticks 17-of-25 >&2
done
echo "# bash yardsticks/runs/native.sh"
echo "# $(sed -n 's/^model name.*: //p' /proc/cpuinfo | head -1), $(nproc) cores; $(rustc -V | cut -d' ' -f1,2); $rest"
echo "# row | median in ms for x86-64-v3, for native, and their ratio | samples"
python3 - "$rows" <<'END'
import json, sys
usual, own = ({r["id"]: r for r in map(json.loads, open(f"{sys.argv[1]}/{cpu}.jsonl"))} for cpu in ("x86-64-v3", "native"))
for name, r in usual.items():
    if r["setting"].get("n") == 25 and r["what"] in ("cpu-party", "cpu-party-mean-online", "cpu-coordinator", "verify-time"):
        print(f"{name} | {r['value']:.4g}, {own[name]['value']:.4g}, {own[name]['value'] / r['value']:.2f} | {r['runs']}, {own[name]['runs']}")
END
