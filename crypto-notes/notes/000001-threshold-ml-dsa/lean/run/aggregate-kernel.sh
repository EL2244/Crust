#!/bin/bash
# aggregate-kernel.sh [JOBS [ring|any|tree]]: has Lean's kernel check the three tests that Aggregate.Built.fidelity takes on the term lists
# (Passed), on six lists that the example dump-lists in ../code writes, which serve 12 systems, and their placements. With the
# argument ring it checks the tests of Aggregate.RingForm and Aggregate.High on their eight lists, which serve 16 systems, and
# kernel/ShowRing.lean takes the place of Show.lean. With the argument any it checks the tests of Aggregate.Unregistered on its five
# lists, which serve 10 systems, and kernel/ShowAny.lean takes that place. With the argument tree it
# checks the tests of Aggregate.Tree (Files.Tested) on its 12 lists and 15 placements, with kernel/ShowTree.lean.
# All modules go into a temporary folder. kernel/dump.sh writes the files as numerals, as od prints them. The other programs in kernel/ write packed
# data, the run of each circuit cut into pieces, and tests that the data equal these numerals, with planted faults among them. The script lints
# and builds the modules and replays each through the kernel. Then kernel/Show.lean states the theorem on the numerals and prints its axioms.
# Last, kernel/show.sh runs controls: a bit of a list and a bit of a placement are changed, and the tests on the new numerals must fail.
# So a reader reads Show.lean with the definitions in Aggregate/Kernel/Statement, and trusts this script, show.sh, dump.sh with od and sed, the lint
# and the Makefile of pieces.py, and the programs in kernel/ to write definitions and theorems alone, and only under the temporary folder.
# That the lists are those of the code, and that the keys are their digests, lies outside Lean.
# It prints pass and exits with 0 if all steps succeed. A job takes up to 12 GB with mapped files.
set -uo pipefail
case "${2:-}" in ''|ring|any|tree) ;; *) exit 2;; esac
jobs=${1:-${JOBS:-4}}; work=$(mktemp -d) || exit 2; trap 'rm -rf "$work"' EXIT
cd "$(dirname "$0")/.." || exit 2
top=$PWD; k=$top/run/kernel; systems="16 20 24 28 48 52" form= fast=Mod show=Show print=; export PYTHONDONTWRITEBYTECODE=1
[ "${2:-}" != ring ] || systems="17 21 113 117 25 121 61 93" form=ring fast=Ring show=ShowRing
[ "${2:-}" != any ] || systems="109 13 29 141 169" form=any fast=Any show=ShowAny print=PrintAny
# The numbers 300 + N and 400 + N name the join and the wrap of the size class N, which share one list.
[ "${2:-}" != tree ] || systems="308 310 314 408 410 414 157 161 165 173 177 181 205 209 213" form=tree fast=Tree show=ShowTree print=PrintTree
stacks=$systems lists=$systems; [ "$form" != tree ] || stacks="308 310 314" lists="308 310 314 ${systems#* 414 }"
fail() { tail -n 20 "$1"; echo fail; exit 1; }
mkdir "$work/gen" "$work/lists"; (cd ../code && cargo run -q --release -p aggregate --example dump-lists "$work/lists") || exit 2
(cd "$work/lists" && grep -v '^#' "$top/run/aggregate-lists.last" | sha256sum -c --quiet) || exit 2
lake build $(for m in Join Run Bytes Faults Pieces RingJoin AnyJoin AnyLiterals TreeJoin TreeLiterals Lists; do echo Aggregate.Kernel.Proof.$m; done) > "$work/log" 2>&1 || fail "$work/log"
# The generator runs the fast copy of the recorder, which imports no library, as native code.
declare -A seen; c=
imports() { [ -z "${seen[$1]:-}" ] || return 0; seen[$1]=1; c="$c .lake/build/ir/${1//.//}.c"
  local m; for m in $(sed -n 's/^import \(Aggregate[^ ]*\).*/\1/p' "${1//.//}.lean"); do imports $m; done; }
imports Aggregate.Kernel.Proof.Pieces; imports Aggregate.Kernel.Proof.Fast.${fast}Recorder
[ -z "$print" ] || imports Aggregate.Kernel.Proof.${fast}Literals
tree=$(lake env printenv LEAN_PATH) || exit 2
home=$(lean --print-prefix) || exit 2 # the release that this folder names, also for calls in other folders
export LEAN_PATH=$tree:$work PATH=$home/bin:$PATH
ulimit -S -s 1000000
for m in Print Cut $print; do (cd "$k" && lean -o "$work/$m.olean" -c "$work/$m.c" $m.lean) > "$work/log" 2>&1 || fail "$work/log"; done
leanc -O2 -DNDEBUG -DLEAN_EXPORTING -shared -fPIC -o "$work/fast.so" $c "$work"/*.c > "$work/log" 2>&1 || fail "$work/log"
for b in $systems; do python3 "$k/pieces.py" run "$work" $b; done
echo $systems | xargs -n 1 -P "$jobs" sh -c 'cd "$0" && lean --load-dynlib="$0/fast.so" -j1 "Run$1.lean" > "$1.log" 2>&1' "$work" || fail "$work/${systems%% *}.log"
files=(); dumps=(); for b in $systems; do l=$b p=$b
  case $b in 3??) l=middle$((b - 300)) p=join$((b - 300));; 4??) l=middle$((b - 400)) p=wrap$((b - 400));; esac
  files+=("$b:$work/lists/$l.trw:$work/lists/$p.place"); dumps+=("place:$b:$work/lists/$p.place")
  [[ $b == 4?? ]] || dumps+=("trw:$b:$work/lists/$l.trw"); done
{ lean --run "$k/Numbers.lean" $form > "$work/numbers" &&
  python3 "$k/data.py" "$work/gen" "${files[@]}" &&
  python3 "$k/tables.py" "$work/gen" "$work/lists" "$work/numbers" $stacks &&
  python3 "$k/bytes.py" "$work/gen" "$work/lists" "$work/gen" "$work/gen" $lists &&
  python3 "$k/same.py" "$work/gen" "${dumps[@]}" &&
  python3 "$k/pieces.py" lay "$work" $form; } > "$work/log" 2>&1 || fail "$work/log"
echo "written: $(ls "$work"/gen/*.lean | wc -l) modules, $(cat "$work"/gen/*.lean | wc -c) bytes"
find "$work/gen" -mindepth 1 ! -name '*.lean' -delete; export LEAN_PATH=$tree:$work/disk:$work/gen
python3 "$k/pieces.py" lint "$work" "$jobs" && python3 "$k/pieces.py" make "$work" || exit 1
(cd "$work/lists" && grep -v '^#' "$top/run/aggregate-lists.last" | sha256sum -c --quiet) || fail /dev/null
bash "$k/dump.sh" "$work/disk" "$jobs" "${dumps[@]}" || fail /dev/null; echo "dumped: ${#dumps[@]} files"
REPLAY=$top/../../../tools/lean/Replay.lean make -C "$work/gen" -j "$jobs" > "$work/log" 2>&1 || fail "$work/log"
n=$(cat "$work"/gen/*.replayed | grep -c '^replayed'); echo "replayed: $n"; [ "$n" = "$(ls "$work"/gen/*.lean | wc -l)" ] || fail /dev/null
bash "$k/show.sh" "$work" $show "${dumps[@]:0:2}" || fail /dev/null
echo pass
