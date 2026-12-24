#!/bin/bash
# time.sh LINKS OUT GROUP [option of run.py].. : the timing test on the widest builds that this processor runs.
# GROUP: scanner, crafted (the scanner's keys under three crafted records), planted (the scanner with three of its planted leaks, so that FAIL is expected), parts (short calls), inverse, trials, diversified, rust, heap.  Writes OUT/GROUP/cells.csv.
[ $# -ge 3 ] && [ -n "$2" ] || { echo "usage: time.sh LINKS OUT GROUP [option of run.py].." >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd); l=$1/@; out=$2/$3; group=$3; shift 3
has() { grep -q -w -m1 $1 /proc/cpuinfo 2> /dev/null; }
if [ $(uname -m) = x86_64 ]; then
    v=avx2; w=avx2; has avx512vl && w=avx512; k=avx2; has avx512_vnni && k=avx512
    libs="$l/uniform-gcc-O2.so $l/d87-D87-$w.so $l/check-field-gcc-$w.so $l/many-key-clang-$k.so $l/light-clang-$w.so"
elif [ $(uname) = Darwin ]; then
    v=noasm; w=neon; libs="$l/uniform-clang-O2.so $l/light-clang-neon.so"
else
    v=neon; w=neon; libs="$l/uniform-gcc-O2.so $l/light-clang-neon.so"; has sha3 && more=$l/scanner-clang-sha3.so
fi
short="--seconds 8 --finer 4 --rounds 1"
case $group in
scanner) set -- $l/scanner-clang-$v.so $more --seconds 20 --finer 8 --rounds 2 "$@" ;;
crafted) set -- $l/scanner-clang-$v.so:2-8-1-1-0-{8,18,20} --seconds 20 --finer 8 --rounds 2 "$@" ;;
planted) set -- $l/scanner-leak1{0,1,2}-$v.so --seconds 20 --finer 0 --rounds 1 --no-controls "$@" ;;
parts) set -- $libs --only ' (decode|lift|equal|key|sample|load|fill|addr|enc)$' $short "$@" ;;
inverse) set -- $libs --only ' inverse$' $short "$@" ;;
trials) set -- $libs --only ' (star|dec-four|staged)$|(D87|many).* dec$' --seconds 15 --finer 5 --rounds 1 "$@" ;;
diversified) set -- $l/diversified-gcc-$w.so $([ $w = neon ] && echo $l/diversified-clang-neon.so) --only 'gcc\S+ (narrow|wide|decode|key|addr|seal|open|shared|shared-owner)$|clang\S+ (decode|open)$' --seconds 12 --finer 5 --rounds 1 "$@" ;;
rust) set -- $l/rust-$w.so --only 'padding|L34| dec$|(MK|KS)-.* addr$' $short "$@" ;;
heap) set -- $l/heap-glibc.so --seconds 8 --finer 6 --rounds 1 --calls 80000 "$@"
    export GLIBC_TUNABLES=glibc.malloc.trim_threshold=268435456:glibc.malloc.mmap_threshold=33554432:glibc.malloc.tcache_count=0 ;;
*) exit 2 ;;
esac
python3 $here/../../../../tools/ct/run.py "$out" "$@" --inputs $here/classes.py
code=$?; rm -rf "$out/cells"; [ $code = 3 ] && exit 77 || exit $code
