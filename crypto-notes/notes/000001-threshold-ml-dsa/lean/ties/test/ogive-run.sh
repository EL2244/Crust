#!/bin/bash
# ogive-run.sh: plays the 12 whole runs of code/ogive/vectors/runs.txt through the translation of the crate ogive
# (OgiveRun.lean, built by fast/run.py), side by side, and both lines of each run must agree. Then it flips one bit of one
# message, and each such run must fail as named. There are two stand-ins: ML-KEM is the test's own, and the Keccak permutation is
# computed in C (fast/keccak.txt). CODE names the folder code if it lies elsewhere. It needs what fast/run.py needs. Exit 0 is a pass.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
runs=$(cd "${CODE:-$here/../../../code}" && pwd)/ogive/vectors/runs.txt
export FAST_EDITS=$here/fast/keccak.txt
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
play() { # play EXIT TEXT CASE [NAME]: the run must end so, and its output must hold the text
  local s=0 out
  out=$(CASE=$3 python3 "$here/fast/run.py" OgiveRun "$runs" "${@:4}" 2>&1) || s=$?
  echo "case ${*:3}: exit $s: $out"
  [ $s = "$1" ] && grep -qF -- "$2" <<< "$out" && echo >> "$work/passed" || touch "$work/failed"
}
play 1 "row gave none" "Pairs 17"
while read -r _ form row _; do
  play 0 "agree 2 differ 0 " "$form $row" &
done < <(grep '^transcript ' "$runs")
# A changed coin misses its signature, a changed gate its MAC, and a changed half the test of the coin.
play 1 "round: Nobody" "Pairs 13" 0 1 from 1 wire 1570 &
play 1 "step: Nobody" "Three 1" 1 3 to 0 wire 0 &
play 1 "test: Nobody" "Pairs 13" 2 0 from 0 wire 0 &
play 1 "test: Nobody" "Three 1" 2 0 from 0 wire 0 &
wait
[ "$(grep -vc '^#' "$runs")" = 24 ] && [ ! -e "$work/failed" ] && [ "$(grep -c '' "$work/passed")" = 17 ] && echo pass || { echo fail; exit 1; }
