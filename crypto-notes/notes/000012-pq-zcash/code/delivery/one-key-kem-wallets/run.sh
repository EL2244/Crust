#!/bin/bash
# run.sh test | timing [build | run]; each writes the .out file of its name. Run ../diversified-kem/gen.sh first.
cd "$(dirname "$0")"; mkdir -p bin; I=-I../diversified-kem/bin
F=("-march=x86-64-v4 -mprefer-vector-width=512 -mno-gather" "-march=x86-64-v3" "-march=x86-64-v2")
case $1 in
test) for cc in gcc clang; do for f in "${F[@]}"; do $cc -w -O3 $I $f memo_test.c -o bin/test -lm || exit 1; done; done
  for m in 1 2 3 4 5 6 7 8 9 10; do gcc -w -O3 $I ${F[1]} -DFAULT=$m memo_test.c -o bin/test -lm || exit 1; done
  { python3 memo_reference.py > bin/vector.txt
  for cc in gcc clang; do for f in "${F[@]}"; do $cc -w -O3 $I $f memo_test.c -o bin/test -lm && bin/test v | cmp - bin/vector.txt || exit 3; echo "$cc $f: vector equal; $(bin/test 400)"; done; done
  for m in 1 2 3 4 5 6 7 8 9 10; do gcc -w -O3 $I ${F[1]} -DFAULT=$m memo_test.c -o bin/test -lm && bin/test 400; done; } 2>&1 | tee test.out; [ "${PIPESTATUS[0]}" != 3 ];;
timing) n=0; [ "$2" = run ] || for f in "${F[@]}"; do for cc in gcc clang; do $cc -w -O3 $I $f memo_timing.c -o bin/tm$((n++)) -lm || exit 1; done; done; [ "$2" = build ] && exit
  for n in 0 1 2 3 4 5; do [ -x bin/tm$n ] || { echo "run run.sh timing build first" >&2; exit 1; }; done
  { grep -m1 "model name" /proc/cpuinfo; for pass in 1 2 3; do n=0; for f in "${F[@]}"; do for cc in gcc clang; do echo "$cc $f: $(bin/tm$n)"; n=$((n+1)); done; done; done; } 2>&1 | tee timing.out;;
esac
