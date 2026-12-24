#!/bin/bash
# run.sh quick        compares lean/Challenge with lean/Sylvanite/Solution on the compiled files (Match.lean)
# run.sh strict       the same, and refuses a module of this project under Challenge that imports.allow does not list (ANY_IMPORT=1 lets it pass)
# run.sh full [X...]  strict, then lake comparator of Lean 4.35.0 (statements, axioms, replay in its kernel, on one thread) on all claims
#                     at once, or on each file X of lean/Challenge, JOBS at a time. The default.
# run.sh judge X...   lake comparator alone, on the names of the last run (for selftest.sh)
# The tree is built under tools/confined and exported under tools/jail; lake comparator reads the two exports only.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd); cd "$root"; C=$root/tools/comparator; X=$root/tools/kernels/.lake/build/bin; mode=${1:-full}; shift || true
refuse() { echo "comparator: refused: $*" >&2; exit 1; }
all=$(cd lean/Challenge; ls *.lean | sed 's/\.lean$//' | sort); [ $# != 0 ] || set -- all
[ "$(grep -v '^--' lean/Challenge.lean | sort)" = "$(printf 'import Challenge.%s\n' $all)" ] &&
  [ "$(grep -v '^--' lean/Solution.lean | sort)" = "$(printf 'import Sylvanite.Solution.%s\n' $all)" ] || refuse "Challenge.lean and Solution.lean import the files of their folders and nothing else"
tools/kernels.sh build match leanexport > /dev/null
W=$root/target/comparator; mkdir -p $W; ulimit -s unlimited
tools/lk build Challenge Solution > $W/build.log 2>&1 || refuse "lake build, see $W/build.log"
[ $mode = judge ] || tools/lk plain $X/match $C/imports.allow Challenge Solution > $W/names || refuse "statements or axioms"
n=$(grep -c '^import' $W/names || true)
[ $n = 0 ] || { [ ${mode} = quick -o -n "${ANY_IMPORT:-}" ] || refuse "Challenge imports $n modules outside imports.allow, see $W/names"; echo "comparator: Challenge imports $n modules outside imports.allow"; }
if [[ $mode = full || $mode = judge ]]; then
  # The constants that lake comparator exports beside the theorems.
  export BASE="propext Classical.choice $(sed -n '/^def primitiveTargets/,/^def verifyMatch/{/-- /!p}' $(tools/kernels.sh release)/src/lean/lake/Lake/CLI/Check.lean | grep -o '``[A-Za-z.]*' | tr -d '`')"
  one() { jq -Rn --arg x $1 '(if $x == "all" then ["Challenge", "Solution"] else ["Challenge.\($x)", "Sylvanite.Solution.\($x)"] end) as [$c, $s] | {challenge_module: $c,
      solution_module: $s, theorem_names: [inputs | split(" ") | select(.[0] == "claim" and ($x == "all" or .[1] == $c)) | .[2]],
      permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]}' < $W/names > $W/$1.json
    SECONDS=0; for s in challenge solution; do LK_GUARD= tools/lk env ../tools/jail -- $X/leanexport \
      $(jq -r .${s}_module $W/$1.json) -- $BASE $(jq -r '.theorem_names[]' $W/$1.json) > $W/$1.$s 2> $W/$1.log || { echo "$1: refused: export of the $s"; return 1; }; done
    m=${PASSED:-/nonexistent}/comparator-$(cat $W/$1.{json,challenge,solution} $(tools/kernels.sh release)/../built/checkers tools/{kernels,comparator/run}.sh | sha256sum | cut -c1-32)
    [ ! -e $m ] || { echo "comparator: $1 passed in an earlier run"; return; }
    /usr/bin/env time -f "peak %M kB" tools/kernels.sh lake comparator --config $W/$1.json --challenge-from-export $W/$1.challenge --solution-from-export $W/$1.solution > $W/$1.log 2>&1 &&
      grep -qx 'Your solution is okay!' $W/$1.log && echo "$1: accepted, $SECONDS s, $(tail -1 $W/$1.log)" && { [ -z "${PASSED:-}" ] || { mkdir -p $PASSED; touch $m; }; } || { echo "$1: refused: $(tail -3 $W/$1.log | cut -c1-300)"; false; }; }
  export -f one; export W X; printf '%s\n' $* | xargs -n1 -P ${JOBS:-2} bash -c 'one $0' || refuse "see $W"
fi
echo "comparator: $mode: $(grep -c '^claim' $W/names) claims match"
