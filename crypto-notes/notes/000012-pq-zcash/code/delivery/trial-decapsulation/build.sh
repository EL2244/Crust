# build.sh TARGET [flags]: bin/TARGET, or bin/$O. TARGET: a s c (x86), n n3 nc (AArch64; nc = plain C, no SIMD), g* = by g++
cd "$(dirname "$0")"; mkdir -p bin; [ -f bin/interleave.h ] || { python3 gen_keccak.py || exit 1; python3 gen_interleave.py || exit 1; }; t=$1; shift; C="clang"; X="clang++"; o=$t; case $t in g*) t=$(echo $t | cut -c2-); G=1;; esac
case $t in a) F="-march=x86-64-v3";; s) F="-march=x86-64-v2";; c) F="-DISA=99 -fno-tree-vectorize -fno-tree-slp-vectorize";; n) F="-march=armv8-a+crypto";; n3) F="-march=armv8.2-a+crypto+sha3";; nc) F="-march=armv8-a -DISA=99 -DPLAIN -fno-tree-vectorize -fno-tree-slp-vectorize";; esac
case $t in n*) A=arm; if [ $G ]; then C=aarch64-linux-gnu-gcc; X="aarch64-linux-gnu-g++ -flax-vector-conversions"; else C="clang --target=aarch64-linux-gnu"; X="clang++ --target=aarch64-linux-gnu -fuse-ld=lld"; fi;; *) A=x86; [ $G ] && C=gcc X="g++ -flax-vector-conversions";; esac
[ -f bin/k$A.o ] || { $C -O2 -w -c mlkem_plain.c -o bin/k$A.o || exit 1; $C -O2 -w -c mlkem_ct.c -o bin/c$A.o || exit 1; }
$X -std=gnu++17 -O2 -w -fno-strict-aliasing -Wno-narrowing -static -I. -Ibin $F "$@" test.cpp bin/k$A.o bin/c$A.o -o bin/${O:-$o} || exit 1
