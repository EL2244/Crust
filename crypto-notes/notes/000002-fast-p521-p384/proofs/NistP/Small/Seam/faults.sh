#!/bin/bash
# faults.sh: injects faults into table and pick, each of which has to be refused
set -e; cd "$(dirname "$0")"/../../..; export PATH=$PWD/.lake/build/bin:$PATH; ulimit -s 1000000
lake build seamc > /dev/null; [ -e /tmp/seam-words384.c ] || bash NistP/Small/Seam/rerun.sh
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
check() { sw=$(sed -n 's/.*\(cProgram\|switches\) "\([^"]*\)".*/\2/p' NistP/Small/Seam/Laws${1^}.lean); test -n "$sw"; [ -e /tmp/seam-$1.c ] || { echo "run gen.py first"; exit 1; }
  seamc $1 "$sw" NistP/Small/Dump/$1.txt $t/c /tmp/seam-$1 $t/c/fn check > $t/out 2>&1 || true; grep -q 'true\|false' $t/out; n=$(grep -o false $t/out | wc -l); echo "$1: $n checks refuse"; }
fresh() { rm -rf "$t/c"; cp -r ../code/small/c $t/c; }
seed() { fresh; sed -i "$3" $t/c/$2; cmp -s $t/c/$2 ../code/small/c/$2 && { echo "not seeded: $3"; exit 1; }; check $1; test $n -gt 0; }
for f in ifma384 ifma128521 neon384 neon521 mulx384 mulx521 avx2521 avx2384 sve521 words384; do fresh; check $f; test $n = 0; done
seed ifma384 ifma.c 's/+ at % 8 :/+ (at + 1) % 8 :/'
seed ifma128521 ifma.c 's/(bias\[k\] + 1) & sign/bias[k] \& sign/'
seed neon521 neon.c 's/negated(w >> 32, sign) << 32/(w >> 32) << 32/'
seed sve521 neon.c 's/at % 8 \/ 2,/(at + 2) % 8 \/ 2,/'
seed neon384 neon.c 's/>> j % 2 \* 32;/>> 32;/'
seed words384 neon.c 's/at % 2 ? (uint32_t)\*to/at % 2 ? 0/'
seed mulx384 p384.c 's/halves(\*high, w >> 32)/halves(*high, w)/'
seed mulx521 p521.c 's/j % 3 \* 4 + j \/ 3;/j % 3 * 4 + j \/ 4;/'
seed avx2521 avx2.c 's/halves(\*high, w >> 32)/halves(*high, w)/'
seed avx2384 avx2.c 's/(flipped >> 32) - sign/(flipped >> 32) + sign/'
seed words384 words.h 's/static void pick(\(.*\)) {/static void pick(\1) { first++;/'
