#!/bin/bash
# vectors.sh: plays the runs in runs.txt of moulin-majority and moulin-helped on the translated parties and
# coordinators, from the seeds alone (Majority.lean, Helped.lean). Each value must equal its line, and the
# translated verifier of the crate mldsa must accept the first signature of each phase.
# As a control, other seeds for key generation must differ.
# Trusted, and outside each theorem: the fast copy of the library (../fast), ../Replay.lean, Native.lean, the stand-ins (Rust/)
# and these programs. CODE names the folder code if it lies elsewhere. ../fast/run.py says what else it needs. Exit 0 is a pass.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
ties=$(cd "$here/../.." && pwd)
code=$(cd "${CODE:-$ties/../../code}" && pwd)/moulin
verdict=pass
fast() { FAST_FIRST=$here python3 -B "$ties/test/fast/run.py" "$@" 2>&1 | grep -v ' phase '; }
play() { # play MODULE FILE SIGNATURES
  local out; out=$(fast "$1" "$2")
  echo "$1: $(grep -c ': agrees$' <<< "$out") of $(grep -c ' = ' "$2") values agree, $(grep -c 'verifier accepts' <<< "$out") signatures"
  [ "$(grep -c ': agrees$' <<< "$out")" = "$(grep -c ' = ' "$2")" ] && [ "$(grep -c 'verifier accepts' <<< "$out")" = "$3" ] || verdict=fail
  out=$(fast "$1" "$2" keygen)
  grep -q 'differs$' <<< "$out" || { echo "$1: the control does not differ"; verdict=fail; }
}
play Majority "$code/majority/vectors/runs.txt" 2
play Helped "$code/helped/vectors/runs.txt" 4
echo "$verdict"
[ "$verdict" = pass ]
