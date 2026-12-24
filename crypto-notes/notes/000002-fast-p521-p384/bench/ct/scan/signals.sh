#!/bin/bash
# signals.sh DIR [JOBS]: signals.c on ../../../code/small, built by gcc, clang and rustc, in each backend and set of routines that the processor runs,
# in threads that have used AMX or SVE where it has them.  BUILT=1 takes the programs in DIR as they are; BUILDS, CPUS and CALLS narrow the run.
cd "$(dirname "$0")"; mkdir -p $1; dir=$(realpath $1); small=../../../code/small
[ -n "$BUILT" ] || { make -s -C .. OUT=$dir $dir/small_shim.a &&
    for cc in gcc clang; do $cc -O2 -fno-jump-tables -static -I$small/c -o $dir/signals_$cc signals.c $small/c/*.c $small/asm/*_$(uname -m).S || exit 2; done &&
    gcc -O2 -static -I$small/c -o $dir/signals_rust signals.c $dir/small_shim.a 2> /dev/null; } || exit 2
has() { grep -q -w $1 /proc/cpuinfo && echo $2; }
# without routines; then with those of Cascade Lake and Zen 2, Sapphire Rapids and Zen 5, Apple's M4 and Neoverse V1, Neoverse N3, and V2
cpus="0 $(has adx '2 34') $(has avx512ifma '515 16899') $(has asimd 4) $(has dit 268) $(has sve2 2332)
    $(has fma '65538 65826') $(has avx512ifma '66115 65699') $(has dit '65932 327948') $(has sve2 67868) $(has 0xd4f 330012)"
mode=$(has amx_tile amx || has sve sve || echo plain)
echo "# bash signals.sh on $(uname -m), Linux $(uname -r | cut -d. -f1,2). cpu: the bits of code/small/c/fastp.h."
for build in ${BUILDS:-gcc clang rust}; do for cpu in ${CPUS:-$cpus}; do
    calls="public_key sign ecdh"; [ $cpu -ge 65536 ] || calls="$calls prepare_peer ecdh_prepared multiply public_keys8 sign8" # these run no routine
    echo $build $cpu 521 sign control; [ $mode = plain ] || echo $build $cpu 521 sign plain
    for bits in 384 521; do for call in ${CALLS:-$calls}; do echo $build $cpu $bits $call $mode; done; done
done; done | xargs -P ${2:-4} -L 1 bash -c 'out=$($0/signals_$1 ${@:2}); s=$?; echo "$([ $s = 0 ] && echo ok || echo FAIL) $1 $out"; exit $s' $dir | sort
exit ${PIPESTATUS[1]}
