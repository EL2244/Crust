#!/bin/bash
# aggregate-registered.sh [JOBS [ring|table]]: has Lean's kernel prove that the header of the sample on the module digest passes the test on
# registration (Aggregate.Honest.Registered.Module), a tree of 2^22 leaves. With an argument it proves the claim Ring or Table. The claims read no file.
# The programs kernel/registered.py and kernel/Digests.lean write modules into a temporary folder: rows in packed form, the digests of 16,384 nodes,
# a test for each node, and planted faults. The script lints and builds the modules and replays each through the kernel. Then a Show file states
# the theorem and prints its axioms, and a module that gives the claim's name another meaning must be refused. A reader reads the Show file with
# Aggregate/Honest/Statement/Registered.lean, and trusts what aggregate-kernel.sh names, but for od and sed.
# It prints pass and exits with 0 if all steps succeed.
set -uo pipefail
case "${2:-}" in '') form=module;; ring|table) form=$2;; *) echo 'usage: aggregate-registered.sh [JOBS [ring|table]]'; exit 2;; esac
jobs=${1:-${JOBS:-4}}; work=$(mktemp -d) || exit 2; trap 'rm -rf "$work"' EXIT
cd "$(dirname "$0")/.." || exit 2
top=$PWD; k=$top/run/kernel; show=ShowRegistered${form^}; export PYTHONDONTWRITEBYTECODE=1
fail() { tail -n 20 "$1"; echo fail; exit 1; }
lake build Aggregate.Honest.Proof.Packed.Join > "$work/log" 2>&1 || fail "$work/log"
tree=$(lake env printenv LEAN_PATH) || exit 2
home=$(lean --print-prefix) || exit 2 # the release that this folder names, also for calls in other folders
export LEAN_PATH=$tree:$work/gen PATH=$home/bin:$PATH
ulimit -S -s 1000000
mkdir "$work/gen" "$work/c" "$work/other"
{ lean -c "$work/c/Digests.c" "$k/Digests.lean" &&
  leanc -O3 -o "$work/c/digests" "$work/c/Digests.c" .lake/build/ir/Aggregate/Honest/Statement/{Registration,Pairs}Test.c && numbers=$(python3 "$k/registered.py" rows $form "$work") &&
  LEAN_NUM_THREADS=$jobs "$work/c/digests" "$work/rows" $numbers > "$work/digests" &&
  python3 "$k/registered.py" modules $form "$work"; } > "$work/log" 2>&1 || fail "$work/log"
echo "written: $(ls "$work"/gen/*.lean | wc -l) modules, $(cat "$work"/gen/*.lean | wc -c) bytes, $(cat "$work/log")"
grep -qx '[12][0-9] faults' "$work/log" || fail /dev/null
find "$work/gen" -mindepth 1 ! -name '*.lean' -delete
python3 "$k/pieces.py" lint "$work" "$jobs" && python3 "$k/pieces.py" make "$work" || exit 1
REPLAY=$top/../../../tools/lean/Replay.lean make -C "$work/gen" -j "$jobs" $(cd "$work/gen" && ls *.lean | sed 's/lean$/replayed/') > "$work/log" 2>&1 || fail "$work/log"
n=$(cat "$work"/gen/*.replayed | grep -c '^replayed'); echo "replayed: $n"; [ "$n" = "$(ls "$work"/gen/*.lean | wc -l)" ] || fail /dev/null
(cd "$k" && lean -o "$work/gen/$show.olean" $show.lean) | tee "$work/log" || fail /dev/null
[ "$(cat "$work/log")" = "'shown' depends on axioms: [propext, Classical.choice, Quot.sound]" ] || fail /dev/null
echo load $show | lean --run ../../../tools/lean/Replay.lean && echo "replayed $show" || fail /dev/null
printf 'def Aggregate.Honest.Registered.%s : Prop := True\ntheorem Aggregate.Honest.Kernel.G.passed : Aggregate.Honest.Registered.%s := trivial\n' \
  ${form^} ${form^} > "$work/other/GPassed.lean" && (cd "$work/other" && lean -o GPassed.olean GPassed.lean) || fail /dev/null
! LEAN_PATH=$work/other:$LEAN_PATH lean "$k/$show.lean" > "$work/log" 2>&1 && grep -q 'already contains' "$work/log" || fail "$work/log"
echo "another meaning of the claim: refused"
echo pass
