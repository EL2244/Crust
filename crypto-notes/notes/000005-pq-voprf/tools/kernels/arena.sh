#!/bin/bash
# arena.sh [KERNEL...]   the small tests of the Lean Kernel Arena: each kernel, run as tools/kernels.sh runs it, must refuse every test
#                        marked reject and accept every test marked accept. tools/kernels/arena.allow lists the exceptions.
# arena.sh selftest      a kernel that accepts everything, or refuses everything, does not pass
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd); cd "$root"; K=$root/target/kernels; L=$(tools/kernels.sh release); A=$K/arena; T=$A/_tests
rev=b26c629ba938b3b664b6efdbd772785ed0fe93b6
refuse() { echo "arena: refused: $*" >&2; exit 1; }
export L4L=$(tools/kernels.sh lean4lean-command); ulimit -s unlimited; unset LEAN_PATH LEAN_SYSROOT LAKE_OVERRIDE_LEAN; export PATH=$L/bin:$PATH LEAN_ABORT_ON_PANIC=1 A T L
# The exports, as lka.py of the Arena makes them, in accept/ and reject/. Large corpora and timing tests marked accept are left out.
one_test() { local y=$1 n o d; get() { sed -n "s/^$1: *//p" $A/$y; }; n=$(sed 's|^tests/||; s|.yaml$||; s|/|-|' <<< $y); o=$T/$(get outcome)/$n.ndjson
  d=$({ get export-decls | tr -d '[],"'; sed -n '/^export-decls/,/^[a-z]/s/^ *- //p' $y; } | xargs -0 echo)
  if [ -n "$(get file)" ]; then cp $(get file) $o
  elif [ -n "$(get leanfile)" ]; then mkdir $T/$n; cp $(get leanfile) $T/$n/Test.lean; cd "$T/$n"
    lean Test.lean -o Test.olean > /dev/null && LEAN_PATH=. leanexport Test ${d:+-- $d} > $o
  else cd "$(get dir)" && lake build $(get module) > /dev/null && lake env leanexport $(get module) -- $d > $o; fi || { echo "arena: cannot make $n"; false; }; }
export -f one_test
if [ "$(cat $T/made 2> /dev/null)" != $rev ]; then
  rm -rf "$A"; git clone -q https://github.com/leanprover/lean-kernel-arena $A; git -C $A checkout -q --detach $rev; mkdir -p $T/{accept,reject}
  (cd "$A"; $root/tools/jail $A -- bash -ec '
    (cd tutorial; lake build Tutorial.Meta; OUT=$T lake env lean Tutorial.lean) > /dev/null
    for x in good:accept bad:reject; do for f in $T/${x%:*}/*.ndjson; do mv $f $T/${x#*:}/tutorial-${f##*/}; done; done
    for y in $(grep -l "^outcome: reject" tests/*/*.yaml; grep -l "^outcome: accept" tests/{bugs,other,corner-cases}/*.yaml tests/init-prelude.yaml); do (one_test $y); done') ||
    refuse "tests"
  echo $rev > $T/made
fi
run="tools/kernels.sh one"
case ${1:-} in
selftest) for x in true false; do ! $0 with $x con-ron > /dev/null 2>&1 || refuse "selftest: $x passes as a kernel"; echo "arena: $x" >> ${PLANTS:-/dev/null}; done
  echo "arena: selftest OK"; exit;;
with) run=$2; shift 2;;
esac
[ $# != 0 ] || set -- con-leche lean paranoid lean4lean nanoda
# One line per run: kernel, test, exit status.
for k; do (cd "$T"; ls {accept,reject}/*.ndjson) | sed "s/^/$k /; s/.ndjson$//"; done |
  xargs -L1 -P ${JOBS:-4} bash -c 'JOBS=1 timeout 600 '"$run"' $0 $T/$1.ndjson > /dev/null 2>&1; echo $0 $1 $?' 2> /dev/null | sort > $K/arena.log
# Wrong: accepted though marked reject, not accepted though marked accept, or out of time.
awk '($2 ~ /^reject/) == ($3 == 0) || $3 == 124 {print $1, $2}' $K/arena.log > $K/arena.wrong
grep -E "^($(tr ' ' '|' <<< "$*")) " tools/kernels/arena.allow | cut -d' ' -f1,2 | sort | diff - $K/arena.wrong || refuse "results differ from tools/kernels/arena.allow (<: listed, >: found)"
echo "arena: $(ls $T/reject | wc -l) tests to refuse, $(ls $T/accept | wc -l) to accept, $# kernels, $(wc -l < $K/arena.wrong) listed exceptions"
