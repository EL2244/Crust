#!/bin/bash
# run.sh WORK [PART ..]: tests of calls on the processor model. WORK is a folder outside this tree. Each part puts its counts into results.txt.
#   calls         whole calls on this processor and on the model, and short programs that keep or break the rules of a call
#   plants        the same, and errors planted in the text of a call
#   shows         errors planted in what a step shows and may touch, against the theorems of Runs/Shows.lean
#   forms         the table forms.tsv, and counts of loads and products
#   pack          WORK/pack.tar.xz, in which calls runs on another machine of this architecture without Lean
#   merge FILE    takes over the counts of another results.txt
# CODE: the binaries (../../code). JOBS: processes. CPU: a name for this processor. RESULTS: another file for the counts. Needs lean, leanc, cc, python3 and llvm-mc.
set -eo pipefail; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; W=$(cd "$1" && pwd); shift
export CC=${CC:-cc} JOBS=${JOBS:-4} PYTHONDONTWRITEBYTECODE=1 RESULTS=${RESULTS:-$H/results.txt}
[ -e $W/packed ] || { export PATH=${LEANROOT:-$(cd "$H" && lean --print-prefix)}/bin:$PATH; CODE=$(cd "${CODE:-$H/../../code}" && pwd); }
put() { python3 $H/results.py put "$1"; }
calls() { python3 $H/calls.py $W "${CPU:-$(python3 $H/results.py name)}" $CODE | put calls || bad=1; }
plants() { PLANTS=1 calls; }
shows() {
  local i=0 plain='no difference'; DRY=1 python3 $H/native.py $W $W/shows Runs.Shows || { bad=1; plain=differences; }
  while IFS='|' read -r a f old new; do
    case $(DRY=1 python3 $H/native.py $W $W/shows$i Runs.Shows $f "$old" "$new" 2>&1) in *"'Runs/Shows.lean')"*) echo found;; *) echo "missed $old";; esac &
    i=$((i + 1)); [ $((i % JOBS)) != 0 ] || wait
  done < <(grep "^shows|" $H/plants.txt) > $W/tried; wait
  echo "shows, Shows.lean: $i planted errors, $(grep -c ^found $W/tried) found; without an error: $plain" | put plants
  [ $i != 0 ] && [ "$(grep -c ^found "$W/tried")" = $i ] || { echo "not all found"; grep ^missed "$W/tried" || true; bad=1; }
}
forms() { python3 $H/native.py $W $W/taint Taint; python3 $H/forms.py $W $CODE | put forms || bad=1; }
pack() { local d=$W/pack; rm -rf "$d"; mkdir -p $d/work; cp $H/{run.sh,calls.py,results.py} $d; touch $d/work/packed; cp -r $W/calls-?64 $d/work; tar -C $W -cJf $d.tar.xz pack; rm -r "$d"; }
merge() { python3 $H/results.py merge "$1"; }
[ $# != 0 ] || set -- plants shows forms
bad=0
while [ $# != 0 ]; do
  case $1 in merge) n=1;; calls|plants|shows|forms|pack) n=0;; *) echo "no part $1"; exit 2;; esac
  "${@:1:n+1}"; shift $((n + 1))
done; exit $bad
