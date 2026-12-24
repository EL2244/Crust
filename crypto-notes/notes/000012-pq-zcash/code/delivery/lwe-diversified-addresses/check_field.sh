#!/bin/sh
# check_field.sh tables | test | build: the two-stage trial of Appendix K. tables only writes bin/l34_text.h, and build makes bin/check_field-TARGET for time.sh.
cd "$(dirname "$0")" || exit 1; mkdir -p bin; D=../../shared/cell-prototype/delivery
G="gcc -O3 -fno-strict-aliasing -w -Wno-psabi -Ibin -I$D/c -DLN=4 -DTAB=\"table23.h\" check_field.c -lm"
echo "static const unsigned char TEXT[] = {$(od -An -v -tu1 $D/src/l34.txt | sed 's/[0-9][0-9]*/&,/g')};" > bin/l34_text.h
case $1 in
test) $G -march=native -DCOUNT -o bin/check_field || exit 1; bin/check_field test $D/vectors.txt;;
build) $G -march=x86-64-v3 -o bin/check_field-avx2 || exit 1; $G -march=native -mprefer-vector-width=512 -o bin/check_field-avx512 || exit 1;;
esac
