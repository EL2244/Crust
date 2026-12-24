# vectors, round trips and negative tests for AArch64, by two compilers, on such a processor or under QEMU; run gen.sh first
cd "$(dirname "$0")"
[ -f bin/vectors.txt ] || { echo "run gen.sh first" >&2; exit 1; }
gcc=gcc clang=clang run=
[ $(uname -m) = aarch64 ] || gcc=aarch64-linux-gnu-gcc clang="clang --target=aarch64-linux-gnu -fuse-ld=lld" run=qemu-aarch64
set -e -o pipefail
for f in "" "-DLN=1 -fno-tree-vectorize -fno-tree-slp-vectorize"; do for cc in gcc clang; do
  ${!cc} -w -O3 -static -Ibin $f vectors.c -o bin/vec-arm -lm; $run bin/vec-arm | cmp - bin/vectors.txt
  echo "vectors equal ($(wc -l < bin/vectors.txt) lines): $cc $f"
  ${!cc} -w -O3 -static -Ibin $f test.c -o bin/test-arm -lm; $run bin/test-arm 2000
done; done
echo mutants
for m in 1 2 3 4 5 6 7 8 9 10 11; do
  $gcc -w -O3 -static -Ibin -DMUT=$m test.c -o bin/test-arm -lm
  ! $run bin/test-arm 500 || { echo "mutant $m passes"; exit 1; }
done
