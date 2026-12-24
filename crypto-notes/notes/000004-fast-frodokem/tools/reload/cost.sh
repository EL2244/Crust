#!/bin/bash
# cost.sh build        builds, in out/, bench/plug and the routines alone in four forms: as they are (rule), with
#                      the two variants of variant.py, and with the compiler's fences (lvi)
# cost.sh > raw/cost-CPU.txt   times them in turn, three times over, and prints the least time of plain
#                      in thousands of cycles and the others' difference from it
# cost.sh copies       times decapsulation of 976-AES once from each of 150 copies of the files of plain and rule,
#                      and counts the times: on Zen 5 they follow the pages that a file is given
set -uo pipefail
[ "$(uname -m)" = x86_64 ] || { echo "cost.sh runs on x86-64" >&2; exit 64; }
here=$(cd "$(dirname "$0")" && pwd); out=$here/out; bench=$here/../../bench
if [ "${1:-}" = build ]; then
  set -e; mkdir -p "$out"; cc -O2 "$bench/solo.c" -o "$out/solo" -ldl; cp "$bench/quiet.py" "$out"
  for form in plain rule fenced lvi; do
    rm -rf "$out/src"; mkdir -p "$out"/src/{bench,code}
    cp -r "$bench/plug" "$out/src/bench"; cp -r "$bench"/../code/{Cargo.toml,src} "$out/src/code"
    flags="-Ctarget-cpu=x86-64-v3 -Cforce-frame-pointers=yes"
    case $form in
      plain | fenced) python3 "$here/variant.py" $form "$out/src/code" ;;
      lvi) flags+=" -Ctarget-feature=+lvi-load-hardening,+lvi-cfi" ;;
    esac
    RUSTFLAGS=$flags CARGO_TARGET_DIR=$out/target-$form cargo build -q --locked --release --manifest-path "$out/src/bench/plug/Cargo.toml"
    cp "$out/target-$form/release/libplug.so" "$out/ours-$form.so"
    cc -O2 -fPIC -shared -Wa,--noexecstack "$bench/kernels/kernels.c" "$out"/src/code/src/*/asm/x86_64/*.s -o "$out/kernels-$form.so"
  done
  exit
fi
cd "$out" || exit; rm -f idle.best ./*.case
pin() { taskset -c "$(python3 quiet.py)" "$@"; }
# Exit status 3 says that the sibling thread was busy.
solo() { for _ in 1 2 3 4 5 6 7; do pin ./solo "$@"; [ $? = 3 ] || break; done; }
if [ "${1:-}" = copies ]; then
  mkdir -p copies
  for i in $(seq 150); do for form in plain rule; do
    cp ours-$form.so copies/$i-$form.so; head -c $((RANDOM % 50 * 4096)) /dev/zero > copies/$i-$form.pad
  done; done
  for f in copies/*.so; do solo "./$f" "FrodoKEM-976-AES decaps"; done |
    awk '{ sub(/.*-/, "", $2); print $2, int($(NF - 6) ~ /nan/ ? $(NF - 4) : $(NF - 6)) }' | sort | uniq -c
  rm -r copies; exit
fi
echo "# $(lscpu | sed -n 's/^Model name: *//p')"
if [ "$(cat /sys/devices/system/cpu/smt/active 2> /dev/null)" = 1 ]; then
  for _ in 1 2 3 4 5 6; do pin ./solo calibrate; done
  export GATE=1
fi
for _ in 1 2 3; do
  for set in {640,976,1344}-{AES,SHAKE}; do for op in keygen encaps decaps; do for form in plain rule fenced lvi; do
    solo ./ours-$form.so "FrodoKEM-$set $op"
  done; done; done
  ./solo ./kernels-rule.so | grep -E 'aes_.*/116|scalar' | while read -r op; do for form in plain rule fenced; do
    solo ./kernels-$form.so "$op"
  done; done
done | awk '{ form = $2; sub(/.*-/, "", form); op = $3 ($4 == "us" ? "" : " " $4)
    t = $(NF - 6) ~ /nan/ ? $(NF - 4) : $(NF - 6)
    if (!(op in seen)) { seen[op]; order[++n] = op }
    if (!((op, form) in best) || t < best[op, form]) best[op, form] = t }
  END { split("rule fenced lvi", forms)
    for (i = 1; i <= n; i++) { op = order[i]; printf "%-28s plain %8.2f", op, best[op, "plain"]
      for (f = 1; f <= 3; f++) if ((op, forms[f]) in best) printf "  %s %+.2f%%", forms[f], 100 * (best[op, forms[f]] / best[op, "plain"] - 1)
      print "" } }'
