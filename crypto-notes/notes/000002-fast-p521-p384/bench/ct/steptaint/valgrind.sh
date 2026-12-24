#!/bin/bash
# valgrind.sh DIR: the verdict of valgrind on each function of leaks.c that needs no AVX-512 (results/valgrind-leaks.txt).
cd "$(dirname "$0")"; mkdir -p "${1:?DIR}"; dir=$(realpath "$1"); t=$(mktemp -d) || exit 1; trap 'rm -rf "$t"' EXIT
make -s -C .. OUT=$dir $dir/taint && cc -O2 -g -shared -fPIC -DNO_AVX512 -o $t/leaks.so leaks.c || exit 2
python3 taint.py --build $dir $t/leaks.so > $t/log
$dir/list $t/leaks.so | while read -r _ _ f _; do
    case $(grep -E "^(ok|FAIL) .* $f: " $t/log) in *NOT\ RUN | "") echo $f not-run ;; ok*) echo $f passed ;; *) echo $f reported ;; esac
done
