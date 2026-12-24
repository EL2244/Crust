#!/bin/bash
# check.sh [STAGE..]: the stages build, report, replay and mutants, by default all.  LEAN_NUM_THREADS and JOBS limit the processes.
set -euo pipefail
cd "$(dirname "$0")"; export LAKE_ARTIFACT_CACHE=false LEAN_STACK_SIZE_KB=8000000; ulimit -s unlimited
build() { (cd ..; bash tools-aeneas/library.sh; bash tools-machine/certificates.sh unpack; python3 tools-machine/modules.py unpack; python3 tools-machine/modules.py check); python3 images.py; python3 calls_x86.py; python3 ways.py
  lake build | tee .lake/build.log; sed -n 's/.*Built \(.*\) (\(.*\))/\1 \2/p' .lake/build.log > .lake/times.txt; }
counts() {      # sizes, the files with statements, and the axioms of each theorem in theorems*.txt
  python3 images.py; sha256sum $({ grep -l '## Statements' Transfer/*.lean Transfer/*/*.lean; ls Transfer/GoMet.lean Transfer/Arm/{Stock,TestGo}.lean Transfer/{Arm,X86}/{Calls,Cut,Entry,Extra,Higher,Image,Link{Small,Go,GoAvx,GoIfma}.,Met,Units}*lean; } 2> /dev/null | LC_ALL=C sort -u)
  while read module space names; do
    { echo "import $module"; for n in $names; do echo "#print axioms $space.$n"; done; } | lake env lean --stdin | sed -E 's/ (depends on axioms: \[(Classical\.choice|Quot\.sound|propext)(, (Classical\.choice|Quot\.sound|propext))*\]|does not depend on any axioms)$/ standard/'
  done < <(cat theorems*.txt); }
report() {
  counts | diff - results/report.txt
  if grep axioms results/report.txt; then exit 1; fi
  if grep -rnwE 'sorry|axiom|native_decide|bv_decide|implemented_by|extern|ofReduceBool|skipKernelTC' Transfer; then exit 1; fi; }
replay() { ls Transfer/*.lean Transfer/*/*.lean | sed 's/.lean$//; s|/|.|g' | xargs -n 1 -P ${JOBS:-4} lake env leanchecker; }
mutants() { python3 mutants.py | diff - <(cat results/mutants-{x86,arm}.txt); }
mkdir -p .lake
for stage in ${@:-build report replay mutants}; do $stage; echo "ok $stage" >&2; done
