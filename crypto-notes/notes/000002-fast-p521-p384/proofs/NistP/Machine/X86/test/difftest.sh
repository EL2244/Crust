#!/bin/sh
# difftest.sh FORMS N [SEED]: N states for each form; DIFFTEST names the compiled DiffTest.main, MODEL other forms for the model
set -e; here=$(dirname "$0")/../../../../../../000015-processor-model/test/x86; t=$(mktemp -d)
echo 'int main(void){return !__builtin_cpu_supports("avx512bw");}' > $t/p.c; cc -o $t/p $t/p.c
[ -n "$WIDE" ] || { $t/p && WIDE=1 || WIDE=0; }   # WIDE=1 or 0 overrides what CPUID says of AVX-512
python3 "$here/gen.py" "$1" $t/stubs.s $([ $WIDE = 1 ] || echo avx2)
cc -O1 -fno-builtin -no-pie -static -o $t/run "$here/run.c" $t/stubs.s
set +e; { $t/run "$2" ${3:-1} || touch $t/bad; } | ${DIFFTEST:-difftest} "${MODEL:-$1}"; e=$?; [ ! -e $t/bad ] || e=2; rm -r "$t"; exit $e
