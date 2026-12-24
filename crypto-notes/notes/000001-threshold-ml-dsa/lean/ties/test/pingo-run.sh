#!/bin/bash
# pingo-run.sh: plays the first run of runs.txt, bound.txt and late.txt in code/glaze/shared/vectors through the translated signers of the crate pingo
# (PingoRun.lean, built by fast/run.py), on the requests that code/glaze/shared/reference/runs.py forms, and the three digests of all messages must agree.
# Then it flips one bit of a seed, or of did or kid in an approval, and each such run must end as named. The stand-ins are named in the Lean file, and the
# Keccak permutation of mldsa is computed in C (fast/keccak.txt). CODE names the folder code if it lies elsewhere. It needs what fast/run.py and runs.py need.
# Exit 0 is a pass.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
crate=$(cd "${CODE:-$here/../../../code}" && pwd)/glaze/shared
export FAST_EDITS=$here/fast/keccak.txt:$here/glaze-proof-edits.txt
work=${REQUESTS:-$(mktemp -d)}
trap '[ -n "${REQUESTS:-}" ] || rm -rf "$work"' EXIT
for f in runs bound late; do [ -e "$work/req-$f.txt" ] || python3 "$crate/reference/runs.py" "$crate/vectors/$f.txt" requests > "$work/req-$f.txt"; done
passed=0
play() { # play EXIT TEXT FORM FILE [PURPOSE PARTY]: the run must end so, and its output must match the text
  local s=0 out
  out=$(FORM=$3 python3 "$here/fast/run.py" PingoRun "$work/req-$4.txt" "${@:5}" 2> /dev/null | tr '\n' ' ') || s=$?
  echo "form ${*:3}: exit $s: $out"
  if [ $s = "$1" ] && grep -qE -- "$2" <<< "$out"; then passed=$((passed + 1)); fi
}
play 0 "^agree 3 differ 0 " 1 runs
play 0 "^agree 3 differ 0 " 2 bound
play 0 "^agree 3 differ 0 " 3 late
play 1 "reply refused" 3 late run 2
play 1 "start refused" 3 late name 0
play 1 "reveal refused" 3 late commit 1
play 1 "reveal refused" 1 runs did 4
play 1 "reveal refused" 2 bound kid 0
play 1 "reveal refused" 3 late did 2
play 1 "^agree 2 differ 1 " 1 runs score 1
[ $passed = 10 ] && echo pass || { echo fail; exit 1; }
