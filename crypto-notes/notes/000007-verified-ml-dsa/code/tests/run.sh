#!/bin/bash
# run.sh WORK [quick|full|STAGE..]: the tests of README.md on this machine. quick needs gcc, binutils, make and Python; README.md says what full needs.
# The output also goes to WORK/results.txt. CORE: the name of the processor for its first line. NIST: the folder SOURCES of note 000003's vectors/convert.py.
H=$(dirname "$(realpath "$0")"); W=$(realpath -m "${1:?folder for builds}"); shift; mkdir -p "$W" || exit 2; NIST=${NIST:+$(realpath "$NIST")}; BC_JAR=${BC_JAR:+$(realpath "$BC_JAR")}; cd "$H" || exit 2; bad=0
sets() { local p= e=0; for s in 44 65 87; do SET=$s "${@//@/$s}" > $W/out-$s.txt & p+=" $!"; done; for x in $p; do wait $x || e=1; done; cat $W/out-{44,65,87}.txt; return $e; }
case ${1-quick} in quick) set -- vectors same clean shell;; full) set -- vectors ${NIST:+nist} same clean shell ref oracles stock ct0 many builds api fuzz guards;; esac
bash libs.sh $W || exit 2; T=$H/../../../000003-fast-mlkem-mldsa
{ echo "$(uname -m), ${CORE:-$(lscpu | sed -n 's/^Model name: *//p' | head -1)}"; for c in gcc clang; do $c --version 2> /dev/null | head -1; done
for stage in "$@"; do echo "== $stage"; case $stage in
vectors) sets python3 vectors.py $W && for e in 95231/95230 95231/95232 8285186/8285185 8285186/8285187; do      # the bound on c t0 at 44, moved by one
    sed "/ p_far(/,/^}/s/$e/" ../44/c/mldsa.c > $W/moved.c; gcc -O2 -fPIC -shared -I../44/c lib.c $W/moved.c -o $W/moved.so
    SET=44 ONLY=$W/moved.so python3 vectors.py $W ct0.txt | sed "s|1 wrong|caught: $e|" | grep caught || { bad=1; echo "not caught: $e"; }; done;;
nist) python3 $T/vectors/convert.py "${NIST:?}" $W/nist && echo ACVP && sets python3 vectors.py $W $W/nist/acvp_dsa.txt &&
  echo Wycheproof && sets python3 vectors.py $W $W/nist/wycheproof_dsa.txt;;
fuzz) bash fuzz/run.sh $W;;
same) sets python3 diff.py 200 $W/@/c.so $W/@/bin.so && ODD=1 sets python3 diff.py 36 $W/@/c.so $W/@/bin.so;;
shell) bash shell/run.sh $W edges c;;
clean) for s in 44 65 87; do for k in binary c; do bash clean.sh $W/clean $s $k || bad=1; done; done;;
ref) sets python3 diff.py 36 python $W/@/bin.so $W/@/c.so;;
oracles) python3 oracles.py $W && ODD=1 python3 oracles.py $W;;
stock) bash stock/build.sh $W/stock && cat $W/stock/versions && sets python3 stock.py $W/@/bin.so $W/stock 56 && sets python3 stock.py $W/@/c.so $W/stock 56;;
ct0) bash stock/build.sh $W/stock && make -s -C $T/code OUT=$W/fastpq && gcc -shared -o $W/note-000003.so -Wl,--whole-archive $W/fastpq/libfastpq.a -Wl,--no-whole-archive,-Bsymbolic &&
  { [ -z "$NIST" ] || python3 $T/vectors/convert.py "$NIST" $W/nist; } && VECTORS=${NIST:+$W/nist} python3 ct0.py $W/note-000003.so $(ls $W/stock/bc 2> /dev/null);;
many) bash stock/build.sh $W/stock && bash many.sh $W $(ls $W/stock/openssl-* | head -1) 20000;;
builds) bash builds.sh $W 12;;
api) bash shell/run.sh $W api;;
guards) bash guards.sh $W;;
*) false;;
esac || { bad=1; echo "FAILED: $stage"; }; done
echo "tests: $([ $bad = 0 ] && echo passed || echo FAILED)"; exit $bad; } | tee $W/results.txt
exit ${PIPESTATUS[0]}
