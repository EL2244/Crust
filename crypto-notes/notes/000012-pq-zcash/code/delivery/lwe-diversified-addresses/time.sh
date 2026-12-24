#!/bin/sh
# time.sh build | run: times on one core. Each figure is the least, over five runs, of what the program prints: medians for the
# Rust crate (the byte-level L34 and L35), D87 and the check field, and least means for the C prototype, which has simpler hashes and covers L24.
cd "$(dirname "$0")"; D=../../shared/cell-prototype/delivery; B=$PWD/bin; mkdir -p $B
least() { for i in 1 2 3 4 5; do "$@"; done | python3 -c '
import re, sys
best = {}
for line in sys.stdin:
    parts = re.split(r"(\d+\.\d+|\d+(?= us))", line)
    old = best.setdefault(tuple(parts[::2]), parts)
    old[1::2] = [min(x, y, key=float) for x, y in zip(old[1::2], parts[1::2])]
print("".join("".join(p) for p in best.values()), end="")'; }
rust() { $B/$1/release/kem $2 | grep -E '^(dtk Dec|Enc|Addr)' | sed 's/ *p10.*//; s/^dtk Dec+label/Dec/; s/  */ /g' | tr '\n' ';'; echo; }
case $1 in
build)
  for t in sse2:x86-64 avx2:x86-64-v3 avx512:native; do
    (cd "$D" || exit 1; RUSTFLAGS="-C target-cpu=${t#*:}" cargo build -q --release --bin kem --target-dir $B/${t%:*} 2> /dev/null || exit 1) || exit 1; done
  cp -r $D/c $B/; for s in l24 l34 l35; do sh $B/c/build.sh $s avx2 > /dev/null || exit 1; [ -x $B/c/kem ] || exit 1; mv "$B/c/kem" "$B/c-$s"; done
  sh d87.sh build || exit 1; sh check_field.sh build || exit 1;;
run)
  for f in $B/avx2/release/kem $B/c-l24 $B/d87-avx2 $B/check_field-avx2; do [ -x $f ] || { echo "run time.sh build first" >&2; exit 1; }; done
  grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //'
  for t in avx2 sse2 avx512; do for s in l34 l35; do printf 'Rust, %s, %s: ' $s $t; least rust $t $s; done; done
  for s in l24 l34 l35; do printf 'C, %s, avx2: ' $s; least sh -c "$B/c-$s t | tail -1"; done
  for t in avx2 sse4 avx512; do printf 'D87, %s: ' $t; least $B/d87-$t time; done
  for t in avx512 avx2; do echo "L34t, $t:"; least $B/check_field-$t time; done;;
esac
