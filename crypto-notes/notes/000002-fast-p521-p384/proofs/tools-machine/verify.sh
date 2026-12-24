#!/bin/bash
# verify.sh: builds everything from nothing, replays it in Lean's kernel (compiled evaluations are not repeated), audits it, and writes
# THEOREMS.md and theorems/.  Needs Mathlib (tools-aeneas/library.sh, then lake exe cache get).  The stages can be run one by one, and on several machines:
#   match        the texts, dumps and IR that NistP/Small and NistP/GoSmall read are those of ../code/small and ../go (needs AVX-512 IFMA, a cross
#                compiler for AArch64, qemu, clang 18, rustc 1.89.0 with llvm-tools and the AArch64 target, Go)
#   build [I N]  from nothing, the I-th of N parts of the modules (rebuild [I N | MODULE..]: keeps what is built)
#   replay [I N] leanchecker on what is built, or on a part of it
#   aeneas       Fastp is what Charon and Aeneas give for ../code/small (CHARON and AENEAS from tools-aeneas/tools.sh); leanchecker on it and on Aeneas's library
#   audit        on a complete build, with the reports of NistP/Small/check.sh and NistP/GoSmall/check.sh (needs Go); writes THEOREMS.md, theorems/, BASIS.txt and TRUSTED.txt
#                (--new: also if statements differ from statements.txt)
#   part I N     the share of a machine in the report of NistP/Small, where one disk does not hold the build; audit then needs .lake/{basis.I.json,again.I} and the records of all parts
#   vectors      runs the test vectors of ../code/small/testdata and ../vectors on the specification
#   verdict      compares the records of the stages (.lake/record, to be copied to one machine)
#   second [build|controls|run [I N]|link]  replays in two other kernels, lean4lean and nanoda (second.py; no argument: all four)
#   third [I/N]  con-leche on the theorems of NistP/Small and NistP/GoSmall with all under them, after audit (RELEASE as in REQUIREMENTS.md; I counts from 0)
#   again [controls|interpret [I N]|evaluate [I N]|verdict]  the compiled evaluations once more, in two ways (again.py; no argument: all four)
# --quick: rebuild and audit.
[ -n "$BASH_VERSION" ] || exec bash "$0" "$@"
set -e; [ $(ulimit -s) = unlimited ] || ulimit -S -s 65536      # the lists of modules are long
export PYTHONPYCACHEPREFIX=$(mktemp -d) LC_ALL=C.UTF-8
cd "$(dirname "$0")/.."
LAKE=${LAKE:-lake}; export LAKE LAKE_ARTIFACT_CACHE=false; unset AUDIT_OUTPUT BUILD ONLY TC MORE PORTABLE LINKED LEAVE DRAFT NISTP_DRAFT AS JOIN PART; mkdir -p .lake
LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-$(nproc)}; export LEAN_NUM_THREADS
stage="python3 tools-machine/stages.py"; python3 tools-machine/modules.py unpack

prepare() {
  [ ! -e lakefile.lean ] || exit 1
  bash tools-aeneas/library.sh; bash tools-machine/certificates.sh unpack; python3 tools-machine/modules.py check
  python3 tools/lakefile.py --release --serial . > .lake/lakefile.new
  cmp -s .lake/lakefile.new lakefile.toml || cp .lake/lakefile.new lakefile.toml
}
s=NistP/Small; g=NistP/GoSmall; c=../code/small
cuts() { for f in NistP/Routines/*/routines.txt; do while read label file _; do python3 NistP/Routines/cut.py $s/X86/machine.S $label ${f%/*}/$file || return 1; done < $f; done; }
match() {
  rm -f .lake/match; a=$($stage own)
  [ -z "$(ls -d ../code/.cargo ../code/rust-toolchain* ../.cargo ../go/{*.h,*.syso,go.work,vendor} 2> /dev/null)" ] || { echo "these files change the builds"; return 1; }
  bash $s/Dump/dump.sh > /dev/null && bash $s/Methods/dump.sh && bash $s/Layouts/dump.sh && python3 $s/X86/text.py $c/asm machine_x86_64.S $s/X86/machine.S && python3 $s/A64/text.py && cuts &&
    GO=true bash $s/Rust/rerun.sh && GO=true bash $s/Port/rerun.sh && python3 $s/Reading/gen.py && python3 $s/omit.py && python3 $s/audit.py && bash $g/check.sh go &&
    cc -O1 -DFASTP_NO_ASM -I$c/c -o .lake/image $s/Text/image.c $c/c/{machine,modulus,p384,p521,formulas,comb,layouts,windows,curve,cpu}.c &&
    .lake/image 384 > $s/Text/image384.txt && .lake/image 521 > $s/Text/image521.txt || return 1
  [ "$a" = "$($stage own)" ] || { echo "NOT the files of $c and ../go: run $s/check.sh read, or $g/check.sh go and lean"; return 1; }
  echo $a > .lake/match; echo "the files are those of $c and ../go"
}
rebuild() {
  prepare; python3 tools-machine/fresh.py; mkdir -p .lake/record; name=$(printf .%s "$@" | cut -c1-60)
  case ${1:-NistP} in NistP*|Fastp*|Isa*|Standards*|Forms*|Theorems*) part="$*";; *) part=$($stage part "$@");; esac
  for pass in 1 2 3; do      # a module that ran out of memory is built again, alone
    ok=0; LEAN_STACK_SIZE_KB=8000000 $stage run $LAKE build $part > .lake/build.log 2>&1 && ok=1
    grep ' Built ' .lake/build.log >> .lake/record/times$name || true
    [ $ok = 0 ] || break
    for m in $(sed -n '/^Some required targets logged failures/,$s/^- \(\(NistP\|Fastp\|Isa\|Standards\|Forms\|Theorems\)[A-Za-z0-9_.]*\)$/\1/p' .lake/build.log); do
      LEAN_STACK_SIZE_KB=8000000 LEAN_NUM_THREADS=2 $LAKE build $m > .lake/again.log 2>&1 || true; grep ' Built ' .lake/again.log >> .lake/record/times$name || true; done
  done
  $LAKE build --no-build $part > .lake/final.log 2>&1 && ! grep -E '^error|declaration uses .sorry' .lake/final.log ||
    { grep -E '^(error|- )' .lake/build.log; echo "NOT built"; return 1; }
  [ ! -e .lake/record/begun ] || $stage record build$name
}
build() { rm -rf .lake/build .lake/{basis.*.json,again.*} ../../{000015-processor-model/lean,000014-standards/{lean,theorems}}/.lake/build .lake/record $(find NistP -type d -name target -prune); mkdir .lake/record; : > .lake/record/begun; rebuild "$@"; }
replay() { $LAKE env $stage replay "$@"; }
translated() { cat $c/rust/src/*.rs $c/Cargo.toml tools-aeneas/[!R]* Fastp/*.lean .lake/build/lib/lean/Fastp/*.olean $(find .lake/packages/aeneas -name '*.olean' | LC_ALL=C sort) | sha256sum; }
aeneas() { rm -f .lake/aeneas; bash tools-aeneas/translate.sh $c --check && bash tools-aeneas/replay.sh outside && translated > .lake/aeneas; }
audit() {
  [ "$*" = "" ] || [ "$*" = --new ] || exit 2
  rm -f .lake/record/{audit,libs.audit,files}; prepare
  $LAKE build edgex > .lake/final.log 2>&1
  a=0; python3 tools-machine/audit.py --cross || a=1
  rm -f .lake/status.*.txt
  bash $g/check.sh report "$@" > .lake/record/go || a=1
  JOIN=$($stage joined) bash $s/check.sh report "$@" > .lake/record/small || a=1
  python3 scripts/theorems.py "$@" && python3 scripts/highlights.py && python3 scripts/trusted.py && $LAKE env lean --run scripts/Basis.lean > BASIS.txt || a=1
  grep -q '(0 not built).* 0 uses of .* 0 with .sorry., 0 not checked' THEOREMS.md || a=1
  [ $a = 0 ] || return 1
  rm -f .lake/record/new; [ -z "$*" ] || : > .lake/record/new; $stage record audit; $stage record files
}
part() { prepare; $LAKE build --no-build $(PART=$1/$2 python3 scripts/basis.py Small --cone) > .lake/final.log 2>&1 && PART=$1/$2 bash $s/check.sh part && $stage record audit.$1 && sha256sum .lake/{basis.$1.json,again.$1} $(ls .lake/read.$1 2> /dev/null) > .lake/record/said.$1; }
cases="$(echo $c/testdata/{nist,rfc,wycheproof_*,edge_*}.txt) ../vectors/further.txt"
vectors() {
  mkdir -p .lake/record; rm -f .lake/record/vectors
  $LAKE build vectors > .lake/vectors.log 2>&1 && .lake/build/bin/vectors $cases && tested > .lake/record/vectors
}
tested() { cat tools/Vectors.lean NistP/Spec/{Params,Exec}.lean NistP/Protocol/{Bytes,EncodingExec,EcdsaExec,ApiExec,Sha2}.lean $cases | sha256sum; }
again() {
  [ $# = 0 ] || { $LAKE env python3 tools-machine/again.py "$@"; return; }
  for s in controls interpret evaluate verdict; do again $s; done
}
verdict() { if $stage verdict && python3 tools-machine/modules.py check && [ "$(cat .lake/match)" = "$($stage own)" ] && [ "$(cat .lake/record/vectors)" = "$(tested)" ] && [ "$(cat .lake/aeneas)" = "$(translated)" ] &&
  python3 tools/lakefile.py --release --serial . | cmp -s - lakefile.toml && [ ! -e lakefile.lean ]; then echo verified$([ ! -e .lake/record/new ] || echo '; audited with --new')$(ls .lake/record/again.* > /dev/null 2>&1 || echo '; compiled evaluations not run again'); else echo "NOT verified"; return 1; fi; }
second() { python3 tools-machine/second.py "$@"; }
third() { [ -z "$1" ] || export PART=$1; ONLY=con-leche bash $g/check.sh replay && ONLY=con-leche bash $s/check.sh replay; }

case ${1:-} in
'') match; build; (replay) || true; (aeneas) || true; (audit) || true; (vectors) || true; verdict;;
--quick) rebuild; audit;;
match|build|rebuild|replay|aeneas|audit|part|vectors|verdict|second|third|again) "$@";;
*) sed -n 2,17p "$0"; exit 2;;
esac
