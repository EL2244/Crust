#!/bin/bash
# compilers.sh DIR: the portable C by the compilers in CCS (gcc clang) for wide targets, which valgrind does not run or ../taint.sh does not try; after run.sh DIR.
# One line a build: totals, then the masked moves and gathers that ran.  Needs a processor with AVX-512.
cd "$(dirname "$0")"; dir=$(realpath $1); small=../../../code/small; status=0
echo "# bash compilers.sh: the calls on secrets of adapter_small.c in the portable C; all masks and indices that ran are public unless a line says FAIL"
for cc in ${CCS:-gcc clang}; do for flags in '-Os -march=haswell' '-O2 -march=skylake' '-O2 -march=skylake-avx512' '-O3 -march=skylake-avx512' '-Os -march=skylake-avx512'; do
    $cc $flags -g -std=c99 -fno-jump-tables -D_DEFAULT_SOURCE -I$small/c -shared -fPIC -Wl,-z,now -DNAME='"c"' -o $dir/compiled.so adapter_small.c $small/c/*.c $small/asm/machine_x86_64.S || exit 2
    STEPTAINT_KINDS=1 python3 steptaint.py --build $dir --workers ${WORKERS:-4} --only '^(?!.*ecdh_peer)' $dir/compiled.so:0 > $dir/compiled.log || status=1
    echo "$cc $flags: $(tail -n 1 $dir/compiled.log); $(grep -oiE 'kind \w*(maskmov|gather|scatter)\w*' $dir/compiled.log | cut -d' ' -f2 | sort -u | xargs)" | sed 's/; $//'
    grep -A3 ^FAIL $dir/compiled.log | head -n 12
done; done
exit $status
