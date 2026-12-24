#!/bin/bash
# build.sh OUT [x86|arm|mac] [REGEX]: links the adapters as OUT/@/NAME-BUILD.so.
# For arm on another machine, set CROSS=aarch64-linux-gnu.  The many-key KEM needs BLAKE3 (REQUIREMENTS.md).
set -e -o pipefail
here=$(cd "$(dirname "$0")" && pwd); code=$here/../../code; tools=$here/../../../../tools/ct
mkdir -p "$1"; out=$(cd "$1" && pwd); arch=${2:-x86}; only=${3:-.}; D=$code/delivery
gcc=${CROSS:+$CROSS-}gcc; clang="clang${CROSS:+ --target=$CROSS -fuse-ld=lld}"
room() { started+=($!); while [ $(jobs -r | wc -l) -ge ${JOBS:-8} ]; do sleep 0.2; done; }
finish() { for p in ${started[@]}; do wait $p; done; exit; }
cxx=${CXXLIB--l:libstdc++.a}; [ $arch != mac ] || { clang=${CC:-clang}; cxx=${CXXLIB--lc++}; }
one() { # name build compiler file.. flag..
    local name=$1-$2 set=$2 cc=$3; shift 3
    [[ $name =~ $only ]] || return 0
    CC=$cc bash $tools/link.sh $out $name -w -I$here -DSET="\"$set\"" "$@" & room
}
both() { local name=$1 set=$2; shift 2; one $name gcc-$set "$gcc" "$@"; one $name clang-$set "$clang" "$@"; }
scanner() { # build compiler flag..
    local set=$1 cc=$2 t=$D/trial-decapsulation; shift 2
    [[ scanner-$set =~ $only ]] || return 0
    { started=(); $cc -x c++ -std=gnu++17 -O2 -g -w -fPIC -fvisibility=hidden -fno-strict-aliasing -Wno-narrowing -flax-vector-conversions \
        -I$here -I$tools -I$t -I$t/bin -DSET="\"$set\"" "$@" -c $here/scanner.cpp -o $out/scanner-$set.cpp.o
      one scanner $set "$cc" $out/scanner-$set.cpp.o $t/mlkem_plain.c $t/mlkem_ct.c $cxx -lm; finish; } & room
}
(cd "$D/trial-decapsulation"; mkdir -p bin; python3 gen_keccak.py; python3 gen_interleave.py)
[ -f $D/diversified-kem/bin/id.h ] || bash $D/diversified-kem/gen.sh
plain="-fno-tree-vectorize -fno-tree-slp-vectorize"
memo="$here/diversified.c -O3 -I$D/one-key-kem-wallets -I$D/diversified-kem/bin -lm"
if [ $arch = mac ]; then
    scanner clang-noasm "$clang" -fno-exceptions $CXXFLAGS; one uniform clang-O2 "$clang" $here/uniform.c -I$code/shared/uniform-ciphertext
    one light clang-neon "$clang" $here/staged.c -O3 -I$code/sets/cell-light-clients
    finish
fi
one heap glibc "$gcc" $here/heap.c
for o in 1 2 3; do both uniform O$o $here/uniform.c -O$o -I$code/shared/uniform-ciphertext; done

if [ $arch = arm ]; then
    scanner clang-neon "$clang" -march=armv8-a+crypto; scanner gcc-neon "$gcc" -march=armv8-a+crypto
    scanner clang-sha3 "$clang" -march=armv8.2-a+crypto+sha3; scanner clang-noasm "$clang" -march=armv8-a+crypto -DNOASM
    scanner clang-plain "$clang" -DISA=99 -DPLAIN $plain; scanner gcc-plain "$gcc" -DISA=99 -DPLAIN $plain
    for m in 10 11 12 13 14 15; do scanner leak$m-neon "$clang" -march=armv8-a+crypto -DMUT=$m; done
    both diversified neon $memo
    one light clang-neon "$clang" $here/staged.c -O3 -I$code/sets/cell-light-clients
    finish
fi
for c in gcc clang; do
    scanner $c-avx2 $c -march=x86-64-v3; scanner $c-sse4 $c -march=x86-64-v2; scanner $c-plain $c -DISA=99 $plain
done
for m in 10 11 12 13 14 15; do scanner leak$m-avx2 clang -march=x86-64-v3 -DMUT=$m; scanner leak$m-plain gcc -DISA=99 $plain -DMUT=$m; done
wide="-march=x86-64-v4 -mprefer-vector-width=512"
both diversified avx512 $memo $wide -mno-gather; both diversified avx2 $memo -march=x86-64-v3; both diversified sse4 $memo -march=x86-64-v2
both diversified scans $memo -march=x86-64-v2 -DPLAIN; both diversified scalar $memo -msse4.2 -DLN=1 $plain
L=$D/lwe-diversified-addresses; sh $L/d87.sh tables; sh $L/check_field.sh tables
for t in avx512:"$wide" avx2:-march=x86-64-v3 sse4:-march=x86-64-v2; do
    one d87 D87-${t%%:*} gcc $here/d87.c -O3 -fno-strict-aliasing -I$L -I$L/bin ${t#*:}
    one light clang-${t%%:*} clang $here/staged.c -O3 -I$code/sets/cell-light-clients ${t#*:}
done
for t in avx512:"$wide" avx2:-march=x86-64-v3; do
    one check-field gcc-${t%%:*} gcc $here/star.c -O3 -fno-strict-aliasing -I$L -I$L/bin -I$code/shared/cell-prototype/delivery/c -DLN=4 -DTAB='"table23.h"' ${t#*:} -lm
done
K=$D/delivery-and-authority/many-key-kem
[[ many-key-clang-avx2 =~ $only || many-key-clang-avx512 =~ $only ]] || finish
b=${BLAKE3:?set BLAKE3 to the folder of the BLAKE3 C sources}; mkdir -p $out/many-key
for f in $K/common.c $b/blake3{,_dispatch,_portable}.c $b/blake3_{sse2,sse41,avx2,avx512}_x86-64_unix.S; do
    clang -O3 -g -fPIC -fvisibility=hidden -I$b -c $f -o $out/many-key/$(basename $f).o
done
one many-key clang-avx2 clang $here/many_key.c $out/many-key/*.o -O3 -I$K -mavx2
one many-key clang-avx512 clang $here/many_key.c $out/many-key/*.o -O3 -I$K -mavx2 -mavx512f -mavx512bw -mavx512dq -mavx512vl -mavx512vnni
finish
