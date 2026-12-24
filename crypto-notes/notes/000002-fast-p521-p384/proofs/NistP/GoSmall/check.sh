#!/bin/bash
# check.sh [PACKAGE]: in a fresh copy of the proofs, reads the Go package (default ../../../go), builds all from nothing, says what the theorems rest on,
# replays them in four kernels and runs the programs that have to be refused.  WORK names the copy, LIBRARY=library replays Lean's and Mathlib's modules too.
# check.sh go|lean|report|replay|refused [--new]: one stage, here.  go writes the files that are taken from the package; --new writes the files that are compared.
# go needs Go, GNU binutils for amd64 and arm64, qemu-aarch64 and, like refused, a core with IFMA; replay needs tools-machine/second.py build and RELEASE (gate/replay.py).
set -eo pipefail; here=$(cd "$(dirname "$0")" && pwd); cd "$here/../.."; pkg=$(cd ../go && pwd); rel=../../../../go; export LC_ALL=C.UTF-8 LAKE_ARTIFACT_CACHE=false; unset PYTHONOPTIMIZE
modules() { find NistP/GoSmall -name '*.lean' | sort | sed 's/.lean$//; s#/#.#g'; }
inputs() { (cd $here; sha256sum $(ls ../../../go/{*.go,*.s,go.mod} | grep -v _test.go) Trace/{gen.py,*.go.txt,printer/*,consts/*} $(find Trace/{Ssa,Forms,Runs,Good,Files,Ends} -type f | sort) Asm/{*.S,dump.py,listed.py,regen.sh,pinned.txt} ../../../code/{tools/dit_a64.txt,small/tests/step_x86.h} Words/{*.go,*.units,*.calls,units/*,*Tree.lean,*.txt,*.jobs,*.json,A*64.lean,der.wanted,planes.{wanted,sizes},dump/*,dump.sh,driver.py}); }
tree() { (d=$(mktemp -d); export GIT_DIR=$d GIT_WORK_TREE=$1; cd $1; git init -q; git clean -fdXq; git add -A; git write-tree; rm -rf $d); }      # drops what git ignores, and names the directory as git does
same() { [ "$new" != --new ] || { awk -F '  # ' 'NR == FNR { why[$1] = $2; next } { print $0 (why[$0] ? "  # " why[$0] : "") }' $1 $2 > $2.new; mv $2.new $1; }
  diff <(sed 's/  # .*//' $1) $2; }

stage_go() {
  python3 $here/Trace/gen.py
  sh $here/Asm/regen.sh dump $pkg; python3 $here/Asm/listed.py
  for a in amd64:ifma:GOAMD64=v3 amd64:avx2:GOAMD64=v3 amd64:slow:GOAMD64=v3 arm64:neon:GOARM64=v8.2; do IFS=: read arch name level <<< $a      # other levels of the instruction sets
    env $level python3 $here/Asm/dump.py $pkg $arch .lake/other.S $name > /dev/null; cmp .lake/other.S $here/Asm/$name.S; done
  (cd $here/Words; rm -f calls_elements.go vectors_*.go; python3 driver.py $pkg; python3 bits.py; python3 elements.py $rel; python3 planes.py $rel; python3 vectors.py $rel; python3 parts.py $pkg; python3 driver.py $pkg check; bash dump.sh $pkg)
  inputs > $here/inputs.sha256
}
stage_lean() {
  inputs | cmp - $here/inputs.sha256      # what go wrote is of this package
  bash tools-machine/certificates.sh unpack; python3 tools/lakefile.py --release --serial . > lakefile.toml
  lake build wordx planesx pairsx lanex stagex svex triox triorx sixx; export PATH=$PWD/.lake/build/bin:$PATH
  python3 $here/Words/gen.py; bash $here/Words/certs.sh; sh $here/Asm/regen.sh certs
  rm -rf .lake/build/lib/lean/NistP/GoSmall .lake/build/ir/NistP/GoSmall      # Lake does not see the files that the modules read
  LEAN_STACK_SIZE_KB=8000000 lake build $(modules)
}
stage_report() {
  inputs | cmp - $here/inputs.sha256
  python3 $here/Asm/gate.py $(modules)
  python3 scripts/basis.py GoSmall $new > .lake/basis.txt; same $here/expected.txt .lake/basis.txt; cat .lake/basis.txt; [ ! -s .lake/writes.txt ]      # no statement names a written value
  for x in ifma avx2 slow neon; do cmp .lake/NistP.GoSmall.Asm.${x}_text.quoted $here/Asm/$x.S; done
  forms=$(ls $here/Trace/Ssa | sed 's/.lean$//')
  { printf 'import NistP.GoSmall.Trace.Ssa.%s\n' $forms; sed "s/FORMS/$(for f in $forms; do echo "($f.package, $f.forms)"; done | paste -sd,)/" $here/Report.lean.txt; } > .lake/report.lean
  lake lean .lake/report.lean > .lake/report.txt; sed -n 's/^\(traced\|words\) //p' .lake/report.txt > .lake/read.txt      # the functions that theorems read
  { go run $here/gate/lint.go $pkg .lake/read.txt; grep '^dead ' .lake/report.txt; } | LC_ALL=C sort > .lake/lint.txt; same $here/gate/lint.txt .lake/lint.txt
}
stage_replay() { lake env python3 $here/gate/replay.py $LIBRARY $(modules); }
stage_refused() { python3 scripts/basis_controls.py; for i in tzcnt pext shld vfmadd231pd; do if python3 $here/Asm/listed.py <(echo "  $i") > /dev/null; then return 1; fi; done; python3 $here/Trace/record.py; python3 $here/gate/refused.py $pkg
  export PATH=$PWD/.lake/build/bin:$PATH; python3 $here/Words/refused.py; python3 $here/Words/faults_der.py $pkg; for s in go lean; do python3 $here/Words/compare.py $pkg $s; done; rm $here/Words/calls.txt; python3 $here/Seam/faults.py; }

mkdir -p .lake; python3 tools-machine/modules.py unpack
case $1 in go|lean|report|replay|refused) new=$2; stage_$1; exit;; esac
unset ONLY PART JOIN APART TRY FORMS LINKED NISTP_DRAFT; work=${WORK:-$(mktemp -d)}/note; mkdir -p $work/proofs $work/go
tar c -C ../.. --exclude=.lake 000015-processor-model 000014-standards/{lean,theorems} | tar x -C $work/..; echo "model $(tree $work/../000015-processor-model)"; for d in lean theorems; do echo "standards/$d $(tree $work/../000014-standards/$d)"; done
echo "commit $(git describe --always --dirty --abbrev=40 2> /dev/null || echo unknown)"
tar c --exclude=./.lake . | tar x -C $work/proofs; tar c -C ${1:-$pkg} --exclude=./.git . | tar x -C $work/go
cp -r ../formulas $work/; mkdir -p $work/code/{tools,small/tests}; cp ../code/tools/dit_a64.txt $work/code/tools; cp ../code/small/tests/step_x86.h $work/code/small/tests; echo "proofs $(tree $work/proofs)"; echo "package $(tree $work/go)"; mkdir $work/proofs/.lake
ln -s "$(realpath .lake/packages)" $work/proofs/.lake/packages; [ ! -d .lake/second/bin ] || { mkdir $work/proofs/.lake/second; ln -s "$(realpath .lake/second/bin)" $work/proofs/.lake/second/bin; }
cd $work/proofs; go version; lake --version; python3 tools-machine/modules.py unpack
pinned=$(grep -A4 'mathlib4' lake-manifest.json | sed -n 's/.*"rev": "\(.*\)".*/\1/p'); found=$(git -C .lake/packages/mathlib describe --always --dirty --abbrev=40 --exclude='*')
echo "mathlib $found, pinned $pinned"; [ "$found" = "$pinned" ]
find . -type f ! -path './.lake/*' | grep -Ev 'GoSmall/(inputs.sha256|Trace/consts/|(Asm|Words)/([^/]*\.go|.*\.(S|fn|cert|jobs|stages|json|sizes|wanted))$)|lakefile.toml' |
  { xargs grep -LE '^(--|/-!) (Generated|Written) by' || true; } | xargs sha256sum > $work/sums      # all that is not written from the package
for s in go lean report replay refused; do
  echo "== $s $(date -u +%T)"; bash NistP/GoSmall/check.sh $s
  [ -n "$1" ] || python3 tools-machine/modules.py check; sha256sum -c --quiet $work/sums
done
echo passed
