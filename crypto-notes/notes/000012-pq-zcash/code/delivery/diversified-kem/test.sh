# vectors, round trips and negative tests on seven builds by two compilers; a long run, mutants, reductions left out and the decoder radius on one build; run gen.sh first
cd "$(dirname "$0")"
[ -f bin/vectors.txt ] || { echo "run gen.sh first" >&2; exit 1; }
F=("-march=x86-64-v4 -mprefer-vector-width=512" "-march=x86-64-v3" "-march=x86-64-v3 -DPLAIN" "-march=x86-64-v2" "-march=x86-64-v2 -DPLAIN" "-march=x86-64" "-DLN=1 -fno-tree-vectorize -fno-tree-slp-vectorize")
{ for cc in gcc clang; do for f in "${F[@]}"; do $cc -w -O3 -Ibin $f vectors.c -o bin/vec -lm || exit 3; bin/vec | cmp - bin/vectors.txt || exit 3; echo "vectors equal ($(wc -l < bin/vectors.txt) lines): $cc $f"; done; done
for f in "${F[@]}"; do echo "$f"; for cc in gcc clang; do $cc -w -O3 -Ibin $f test.c -o bin/test -lm || exit 3; bin/test 10000 || exit 3; done; done
echo "long run"; gcc -w -O3 -Ibin ${F[0]} test.c -o bin/test -lm || exit 3; bin/test 200000 || exit 3
echo "mutants"; for m in 1 2 3 4 5 6 7 8 9 10 11; do gcc -w -O3 -Ibin -march=x86-64-v3 -DMUT=$m test.c -o bin/test -lm || exit 3; bin/test 2000 && { echo "mutant $m passes"; exit 3; }; done
echo "reductions"; mkdir -p bin/c; cp test.c bin/c; for n in $(seq $(grep -v "define RED" kem.c | grep -o "RED(" | wc -l)); do # each is left out in turn, at all levels
perl -pe 'BEGIN{$n=shift}/define RED/ or s/RED\(/++$i==$n?"NOT(":"RED("/ge' $n kem.c > bin/c/kem.c
for f in -march=x86-64-v3 -march=x86-64-v2 -DLN=1 none; do [ $f = none ] && { echo "reduction $n is not missed"; exit 3; }
gcc -w -O2 -Ibin $f "-DNOT(T,a,i)=(a)" bin/c/test.c -o bin/test -lm || exit 3; bin/test 20 > bin/c/out || { echo "$n $f: $(tail -n 1 bin/c/out)"; break; }; done; done
gcc -w -O3 -Ibin -march=x86-64-v3 radius.c -o bin/radius -lm || exit 3; bin/radius || exit 3; } 2>&1 | tee test.out
if [ "${PIPESTATUS[0]}" = 3 ]; then exit 1; fi
