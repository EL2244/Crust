#!/usr/bin/env bash
# Runs the measurements of the t0 lemma on stock signatures, and prints them condensed, one line for each run.
# Use, from code/:
#   cargo build --release -p t0-recovery --example measure
#   bash experiments/t0-recovery/runs/run.sh target/release/examples/measure FOLDER > calc/security/_ladder-t0-runs.jsonl
# FOLDER takes the logs and rows (about 450 MB). cube.py needs numpy and highspy 1.16.0. The whole takes about ten hours of
# processor time. Keys follow from their numbers. Messages are fresh in each run, and so are the signing coins, except
# for the deterministic signer.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
measure=$1 out=$2 python=${PYTHON:-python3}
mkdir -p "$out"
one() { "$measure" "$1" "$2" 655360 "$3" "$out/$1-$2.bin" >"$out/$1-$2.txt"; }
lane() {
  for key in $1; do one aws "$key" 2621440; done
  one fips204 "$2" 1310720
  one fips204-deterministic "$3" 1310720
  one aws "$4" 8388608
}
# Waits for the jobs that were started, and stops if one failed.
started=()
finish() {
  local job failed=0
  for job in "${started[@]}"; do wait "$job" || failed=1; done
  started=()
  if [ $failed = 1 ]; then echo "a run failed" >&2; exit 1; fi
}
lane "1 3 5 7 9 11" 15 17 13 & started+=($!)
lane "2 4 6 8 10 12" 16 18 14 & started+=($!)
finish
for key in 1 2; do
  for polynomial in 0 1 2 3 4 5; do
    "$python" "$here/cube.py" "$out/aws-$key.bin" "$polynomial" 294912 4096 12 >"$out/cube-$key-$polynomial.log" &
    started+=($!)
  done
  finish
done
"$python" "$here/condense.py" "$out"
