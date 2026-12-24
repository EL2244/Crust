#!/bin/bash
# join.sh: the check in two builds.  LEAN_PATH names the build.
#   uses Arm|X86 OUT   with the models, far modules as drafts or cut by thin.py: the axioms of the theorems up to far modules, and in OUT the names that they use of these
#   check NAMES        without the models, far modules whole: the same hashes, and the standard axioms
#   controls           faults that the two steps have to notice
set -euo pipefail
here=$(dirname "$(realpath "$0")"); standard=' #\[((Classical\.choice|Quot\.sound|propext)(, (Classical\.choice|Quot\.sound|propext))*)?\]$'; t=$(mktemp -d)
[ -n "${JOIN:-}" ] || { lean -c $t/join.c $here/Join.lean; leanc -O2 -rdynamic -o $t/join $t/join.c; export JOIN=$t/join; }
ulimit -s unlimited; join() { $JOIN "$@"; }; export -f join
uses() {
  grep -h "^Transfer.$1\." ${LISTS:-$here/../theorems*.txt} > $t/list
  join axioms $t/list > $t/axioms
  join uses $(cut -d' ' -f1 $t/list | sort -u) > $2
  echo "$1: $(grep -cE "$standard" $t/axioms) of $(cut -d' ' -f3- $t/list | wc -w) theorems have the standard axioms and use $(wc -l < $2) names of far modules"
  test -s $2 && test $(grep -cE "$standard" $t/axioms) = $(cut -d' ' -f3- $t/list | wc -w); }
check() {
  awk -v t=$t '{print > t "/" $2 ".in"}' $1; ls $t/*.in | xargs -n 1 -P ${JOBS:-4} bash -c 'join check $0 > $0.out || true'
  cat $t/*.out | grep -E "$standard" | cut -d' ' -f1-4 | LC_ALL=C sort | LC_ALL=C comm -13 - <(LC_ALL=C sort $1) > $t/left
  echo "$(wc -l < $t/left) of $(wc -l < $1) names differ, are missing or have other axioms"; cat $t/left; test ! -s $t/left; }
controls() {      # a far definition, a far theorem and a near theorem; then each changed
  d=$t; echo 'Transfer.X86.B Near u' > $d/list; export LISTS=$d/list; near='(fun _ => rfl) NistP.t'
  make() { mkdir -p $d/$1/NistP $d/$1/Transfer/X86; cd $d/$1; printf "def NistP.n := $2\ntheorem NistP.t : NistP.n < $3 := $4\n" > NistP/A.lean; printf "import NistP.A\ntheorem Near.u : NistP.n = NistP.n := $5\n" > Transfer/X86/B.lean
    for m in NistP/A Transfer/X86/B; do LEAN_PATH=$PWD lean -o $m.olean $m.lean > /dev/null; done; }
  make cut 1 5 sorry "$near"; make whole 1 5 'by decide' "$near"; make value 2 5 'by decide' "$near"; make statement 1 6 'by decide' "$near"; make open 1 5 'by decide' sorry
  try() { (export LEAN_PATH=$d/$1; shift; bash $here/join.sh "$@" > /dev/null) && echo passed || echo refused; }
  echo "no fault: $(try cut uses X86 $d/names), $(try whole check $d/names)"
  echo "another far definition: $(try value check $d/names)"; echo "another far statement: $(try statement check $d/names)"
  echo "a far theorem without proof: $(try cut check $d/names)"; echo "a near theorem without proof: $(try open uses X86 $d/other)"; }
"$@"
