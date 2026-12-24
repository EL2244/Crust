#!/bin/sh
# Runs every line of runs.txt, JOBS at a time on two threads each, and writes out/answers.txt: the command, the solver's answer, seconds.
# A line that out/answers.txt already holds is skipped.
cd "$(dirname "$0")"; mkdir -p out; touch out/answers.txt
one() {
  grep -q "^$* | " out/answers.txt && return
  s=$(date +%s)
  a=$(python3 "$@" | grep -o -m1 -w 'INFEASIBLE\|FEASIBLE\|OPTIMAL\|UNKNOWN' | head -1 | sed 's/^FEASIBLE$\|^OPTIMAL$/SCHEDULE/')
  [ -n "$a" ] || { echo "no answer: $*" >&2; exit 1; }
  echo "$* | $a | $(($(date +%s) - s))" >> out/answers.txt
}
if [ $# -gt 0 ]; then one "$@"; exit; fi
xargs -P "${JOBS:-1}" -L 1 sh ./run.sh < runs.txt || exit 1
while read -r l; do grep "^$l | " out/answers.txt; done < runs.txt > out/sorted; mv out/sorted out/answers.txt
