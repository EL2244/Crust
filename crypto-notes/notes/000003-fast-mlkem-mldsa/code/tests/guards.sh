#!/bin/bash
# guards.sh float|landing OUT: no floating point in the library; the tests under control-flow protection (tools/ct). RUN names an emulator.
# The record, from the note's folder: { code/tests/guards.sh float /tmp/g && code/tests/guards.sh landing /tmp/g; } | sed -n 's/^COUNT //p' |
#   python3 ../../tools/check/record.py write guards results/guards-$(uname -m).txt PASS code/{Makefile,asm,c,include,tests}
set -e; cd "$(dirname "$0")/.."; kit=../../../tools/ct; out=$(realpath -m "$2"); arch=$(uname -m)
build() { make -s -j"${JOBS:-4}" "$@"; }
if [ $1 = float ]; then wide=$([ $arch = aarch64 ] && echo -mcpu=neoverse-v2 || echo -march=x86-64-v4)
  for c in gcc clang; do for o in -O2 -O3 -Os "-O3 $wide" '-O2 -DFASTPQ_NO_ASM'; do
    rm -rf "${out:?}/f"; build OUT=$out/f CC=$c CFLAGS="$o"; r=$(python3 $kit/float/float.py $out/f/libfastpq.a) || { echo "$r"; exit 1; }; echo "COUNT $c $o: $r"; done; done; exit
fi
pads=$([ $arch = aarch64 ] && echo -mbranch-protection=standard || echo -fcf-protection)
land() { local r; r=$(python3 $kit/landing/landing.py --build $out "$@") || { e=$?; echo "$r"; return $e; }; echo "COUNT $c, $1: ${r%%$'\n'*}"; }
make -s -C $kit/landing OUT=$out
for c in gcc clang; do
  tests=$(for f in tests/*.c; do echo $out/$c/$(basename $f .c); done); jobs=
  build OUT=$out/$c CC=$c CFLAGS="-O2 -DFASTPQ_ALL_WIDTHS $pads" $tests
  land read $(for f in asm/$arch/*.S; do echo $out/$c/$(basename $f .S).o; done) --marks 'IBT SHSTK BTI'
  for t in empty vectors_kem vectors_sha3; do land step --program -- $out/$c/$t ../vectors & jobs+=" $!"; done
  [ $arch != aarch64 ] || for t in $tests; do land real --run "${RUN:-}" --program -- $t ../vectors & jobs+=" $!"; done
  for j in $jobs; do wait $j || { e=$?; [ $e = 77 ] || exit $e; skipped=77; }; done
done
exit ${skipped:-0}
