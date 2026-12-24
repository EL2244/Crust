#!/bin/sh
# sh run.sh [tests | mutants | bench [n] | deep [depth] | reference]: builds into build/ and writes NAME.out beside each program. Needs AVX-512, GFNI and SHA-NI.
set -e; cd "$(dirname "$0")"; ulimit -s 262144; mkdir -p build
cc() { ${CXX:-g++} -std=c++17 -O2 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w -I../../shared/tower-kernels tests/$1.cpp -o build/$2 $3; }
case ${1:-tests} in
tests) for t in gates leaf_kernels spend ledger key payment final merge forgery; do cc ${t}_test $t; build/$t > tests/${t}_test.out; tail -1 tests/${t}_test.out; done
  for t in merge forgery; do cc ${t}_test ${t}_unsized -DUNSIZED; build/${t}_unsized > tests/${t}_test_unsized.out; tail -1 tests/${t}_test_unsized.out; done;;
mutants) python3 tests/mutants.py > tests/mutants.out; tail -1 tests/mutants.out;;
bench) cc bench bench; cc bench bench_unsized -DUNSIZED; for n in ${2:-910 75}; do build/bench $n; done > tests/bench.out; build/bench_unsized ${2:-910} > tests/bench_unsized.out; cat tests/bench.out tests/bench_unsized.out;;
deep) cc deep deep -DUNSIZED; build/deep $2 > tests/deep.out; cat tests/deep.out;;
reference) cc dump dump; build/dump build; python3 tests/reference.py build > tests/reference.out; cat tests/reference.out;;
*) echo "usage: sh run.sh [tests | mutants | bench [n] | deep [depth] | reference]" >&2; exit 1;;
esac
