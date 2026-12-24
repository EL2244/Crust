#!/bin/bash
# fixed.sh PROGRAM [quick]: what the tests of a changed copy need and a change does not touch (traces of the reference, tapes, other builds), in FIXED/PROGRAM
H=$(dirname "$(realpath "$0")")/../../$1/moulin/tests; F=${FIXED:-$HOME/.cache/threshold-ml-dsa/fixed}/$1; [[ -n $1 && -d $H ]] || exit 2; rm -rf "$F"; mkdir -p "$F"
ROWS=selftest bash $H/all.sh $F ${2:-full} reference && clang -O3 -march=native -w -fPIC -shared -I$F/c/c $H/lib.c -o $F/fast.so && bash $H/all.sh $F ${2:-full} calls
