#!/bin/bash
# aggregate-sample.sh [JOBS [ring|high|any]]: has Lean's kernel check that the outer relation of system 18 has a witness on one aggregate of the
# prover's code (Aggregate.Honest.Kernel.Shown), at the list 16.trw that the example dump-lists in ../code writes. The table is aggregate-sample.table.
# With an argument it does the same for system 19 (Aggregate.RingForm.Sample.Shown, 17.trw), 63 (Aggregate.High.Sample.Shown, 61.trw) or 111
# (Aggregate.Unregistered.Sample.Shown, 109.trw). The prover then writes the table, as in aggregate-forms.sh, which needs patch.
# The programs in kernel/ write modules into a temporary folder, with planted faults among them. The script lints and builds the
# modules and replays each through the kernel. Then kernel/ShowSample.lean, or the Show file of the form, states the theorem on the file as od prints it, and prints its
# axioms. A reader trusts what aggregate-kernel.sh names.
# It prints pass and exits with 0 if all steps succeed.
set -uo pipefail
case "${2:-}" in
  '') b=16 form= stacks= show=ShowSample;;
  ring) b=17 form=ring stacks="17 21 113 117 25 121 61 93" show=ShowRingSample;;
  high) b=61 form=ring stacks="17 21 113 117 25 121 61 93" show=ShowHighSample;;
  any) b=109 form=any stacks="109 13 29 141 169" show=ShowAnySample;;
  *) echo 'usage: aggregate-sample.sh [JOBS [ring|high|any]]'; exit 2;;
esac
jobs=${1:-${JOBS:-4}}; work=$(mktemp -d) || exit 2; trap 'rm -rf "$work"' EXIT
cd "$(dirname "$0")/.." || exit 2
top=$PWD; k=$top/run/kernel; export PYTHONDONTWRITEBYTECODE=1
fail() { tail -n 20 "$1"; echo fail; exit 1; }
mkdir "$work/gen" "$work/lists"; (cd ../code && cargo run -q --release -p aggregate --example dump-lists "$work/lists") || exit 2
(cd "$work/lists" && grep -v '^#' "$top/run/aggregate-lists.last" | sha256sum -c --quiet) || exit 2
if [ $b = 16 ]; then cp run/aggregate-sample.table "$work/table"; else
  tar -c -C .. --exclude=target --exclude=code/calc code | tar -x -C "$work" && (cd "$work/code" && patch -s -p1 < prototypes/aggregate-tables/tables.patch &&
    TABLES=$work/tables cargo run -q --release --target-dir "$work/target" -p aggregate --example dump-tables) && mv "$work/tables/$((b + 2)).table" "$work/table"
fi || exit 2
lake build $(for m in Join Bytes RingJoin AnyTables Dump; do echo Aggregate.Kernel.Proof.$m; done) Aggregate.Honest.Proof.Kernel.Join \
  Aggregate.{RingForm.Proof.Sample,High.Proof.Shown,Unregistered.Proof.Shown,Kernel.Statement.Sample} > "$work/log" 2>&1 || fail "$work/log"
tree=$(lake env printenv LEAN_PATH) || exit 2
home=$(lean --print-prefix) || exit 2 # the release that this folder names, also for calls in other folders
export LEAN_PATH=$tree:$work/disk:$work/gen PATH=$home/bin:$PATH
ulimit -S -s 1000000
{ lean --run "$k/Numbers.lean" $form > "$work/numbers" &&
  python3 "$k/data.py" "$work/gen" "$b:$work/lists/$b.trw:$work/lists/$b.place" &&
  python3 "$k/tables.py" "$work/gen" "$work/lists" "$work/numbers" $stacks && rm "$work"/gen/KS[PAC]*.lean &&
  python3 "$k/bytes.py" "$work/gen" "$work/lists" "$work/gen" "$work/gen" $b &&
  python3 "$k/same.py" "$work/gen" "trw:$b:$work/lists/$b.trw" &&
  python3 "$k/sample.py" $b "$work/lists/$b.trw" "$work/table" "$work/gen" "$work/gen"
} > "$work/log" 2>&1 || fail "$work/log"
(cd "$work" && sha256sum lists/$b.trw table)
echo "written: $(ls "$work"/gen/*.lean | wc -l) modules, $(cat "$work"/gen/*.lean | wc -c) bytes"
find "$work/gen" -mindepth 1 ! -name '*.lean' -delete
python3 "$k/pieces.py" lint "$work" "$jobs" && python3 "$k/pieces.py" make "$work" || exit 1
(cd "$work/lists" && grep -v '^#' "$top/run/aggregate-lists.last" | sha256sum -c --quiet) || fail /dev/null
bash "$k/dump.sh" "$work/disk" 1 "trw:$b:$work/lists/$b.trw" || fail /dev/null
REPLAY=$top/../../../tools/lean/Replay.lean make -C "$work/gen" -j "$jobs" $(cd "$work/gen" && ls *.lean | sed 's/lean$/replayed/') > "$work/log" 2>&1 || fail "$work/log"
n=$(cat "$work"/gen/*.replayed | grep -c '^replayed'); echo "replayed: $n"; [ "$n" = "$(ls "$work"/gen/*.lean | wc -l)" ] || fail /dev/null
bash "$k/show.sh" "$work" $show "trw:$b:$work/lists/$b.trw" || fail /dev/null
echo pass
