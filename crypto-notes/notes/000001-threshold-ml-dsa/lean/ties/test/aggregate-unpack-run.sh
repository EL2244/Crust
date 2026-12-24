#!/bin/bash
# aggregate-unpack-run.sh [JOBS]: has Lean's kernel prove the premise Unpacks of Refine.Aggregate (Packed.Dumped) on the prefixes and packed lists of twelve pins, as the accessors of the
# crate aggregate-verify give them to the example dump-files, and on the six plain lists that the example dump-lists writes. It works as run/aggregate-kernel.sh does, with the programs in
# run/kernel: dump.sh prints the files as numerals, packed.py and same.py write modules that follow the decoder in pieces, with planted faults among them,
# and ShowPacked.lean states the theorem. A reader trusts what aggregate-kernel.sh names, the example dump-files, and the sums of
# run/aggregate-lists.last, which say that the two scripts read the same lists.
# It needs cargo and make. It prints pass and exits with 0 if all steps succeed, and aggregate-unpack-run.last holds the output of one run.
set -uo pipefail
jobs=${1:-${JOBS:-4}}; work=$(mktemp -d) || exit 2; trap 'rm -rf "$work"' EXIT
cd "$(dirname "$0")/.." || exit 2
top=$(dirname "$PWD"); k=$top/run/kernel; export PYTHONDONTWRITEBYTECODE=1
fail() { tail -n 20 "$1"; echo fail; exit 1; }
sums() { (cd "$work/lists" && grep -v '^#' "$top/run/aggregate-lists.last" | sha256sum -c --quiet); }
files() { (cd "$top/../code" && cargo run -q --release -p aggregate --example dump-files "$work/crate"); }
mkdir "$work/gen" "$work/lists"; (cd ../../code && cargo run -q --release -p aggregate --example dump-lists "$work/lists") && sums && files || exit 2
lake build Refine.Aggregate.Proof.Unpack.Files Aggregate.Kernel.Proof.Dump > "$work/log" 2>&1 || fail "$work/log"
tree=$(lake env printenv LEAN_PATH) || exit 2
home=$(lean --print-prefix) || exit 2 # the release that this folder names, also for calls in other folders
export LEAN_PATH=$tree:$work/disk:$work/gen PATH=$home/bin:$PATH
ulimit -S -s 1000000
i=0; plain=(); lists=(); rows=(); dumps=()
for b in 16 18 20 22 24 26 28 30 48 50 52 54; do # the pin of the system at place i names row i
  rows+=("$i:$b:$work/crate/$b.prefix"); dumps+=("trw:$((600 + i)):$work/crate/$b.packed" "trw:$((500 + i)):$work/crate/$b.prefix")
  [ $((b % 4)) != 0 ] || { plain+=("trw:$b:$work/lists/$b.trw"); lists+=("$b:$work/lists/$b.trw:$work/crate/$b.packed"); }
  i=$((i + 1))
done
{ python3 "$k/packed.py" "$work/gen" "${lists[@]}" -- "${rows[@]}" && python3 "$k/same.py" "$work/gen" "${plain[@]}"; } > "$work/log" 2>&1 || fail "$work/log"
echo "written: $(ls "$work"/gen/*.lean | wc -l) modules, $(cat "$work"/gen/*.lean | wc -c) bytes"
find "$work/gen" -mindepth 1 ! -name '*.lean' -delete
(cd "$top" && python3 "$k/pieces.py" lint "$work" "$jobs" ties) && python3 "$k/pieces.py" make "$work" || exit 1
sums && rm -r "$work/crate" && files || fail /dev/null
bash "$k/dump.sh" "$work/disk" "$jobs" "${dumps[@]}" "${plain[@]}" || fail /dev/null; echo "dumped: $((${#dumps[@]} + ${#plain[@]})) files"
REPLAY=$top/../../../tools/lean/Replay.lean make -C "$work/gen" -j "$jobs" > "$work/log" 2>&1 || fail "$work/log"
n=$(cat "$work"/gen/*.replayed | grep -c '^replayed'); echo "replayed: $n"; [ "$n" = "$(ls "$work"/gen/*.lean | wc -l)" ] || fail /dev/null
bash "$k/show.sh" "$work" ShowPacked "${dumps[0]}" "${plain[0]}" || fail /dev/null
echo pass
