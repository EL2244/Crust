#!/bin/bash
# pingo-helped-run.sh: plays whole runs of code/glaze/helped/vectors/runs.txt through the translation of the crate glaze-helped
# (PingoHelpedRun.lean, built by fast/run.py), side by side, and all 13 lines of each run must agree. Then it flips one bit of the seeds of one
# purpose and party, and each such run must differ as named. The stand-ins are named in the Lean file, and the Keccak permutation of mldsa is computed
# in C (fast/keccak.txt), and one constant of glaze-proof that the run does not read is given by value. CODE names the folder code if it lies elsewhere. It needs what fast/run.py needs. Exit 0 is a pass.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
runs=$(cd "${CODE:-$here/../../../code}" && pwd)/glaze/helped/vectors/runs.txt
export FAST_EDITS=$here/fast/keccak.txt:$here/glaze-proof-edits.txt
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
play() { # play EXIT TEXT CASE [PURPOSE PARTY]: the run must end so, and its output must match the text
  local s=0 out
  out=$(CASE=$3 python3 "$here/fast/run.py" PingoHelpedRun "$runs" "${@:4}" 2> /dev/null | tr '\n' ' ') || s=$?
  echo "case ${*:3}: exit $s: $out"
  [ $s = "$1" ] && grep -qE -- "$2" <<< "$out" && echo >> "$work/passed" || touch "$work/failed"
}
play 1 "case gave none" "none"
for key in "ramp 5 3" "ramp 9 5" "stock 5 3" "triangle 7 4" "teams 25 6"; do
  play 0 "^Verify accepts agree 13 differ 0 " "$key" &
done
play 1 "differ [1-9].*transcript of key generation" "ramp 5 3" run 2 &
play 1 "agree 2 differ .*pid" "stock 5 3" name 0 &
play 1 "agree ([6-9]|1[0-2]) differ [1-9].*transcript with the signature" "ramp 5 3" score 1 &
play 1 "agree (9|1[0-2]) differ [1-9].*its" "stock 5 3" last commit 2 &
wait
[ ! -e "$work/failed" ] && [ "$(grep -c '' "$work/passed")" = 10 ] && echo pass || { echo fail; exit 1; }
