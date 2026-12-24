#!/bin/bash
# run.sh key|pins PART (after build.sh), PART in the order rows, proof, ideal, filled, real, records, portable (key), symbol (key), tags, block; filled, real and records read the exports of ideal
export LC_ALL=C
cd "$(dirname "$0")"; . ./config.sh $1; cd "$OUT" || exit 1; [ -f libpay_64.so ] || { echo "run build.sh first" >&2; exit 1; }; C=../chain; S='s/; init.*//'
case $2 in
rows) for k in 64 256; do pay $P $OUT/fill$k $k "" test_fill.cpp || exit 1; pay $P $OUT/flips$k $k "" test_flips.cpp || exit 1; done; pay $P $OUT/idle 64 "" test_idle.cpp || exit 1; ./fill64 d/a d/b d/c d/d; ./fill256 d/k256
  for k in 64 128 256 512; do pay $P $OUT/census $k "" test_census.cpp || exit 1; ./census; done; ./idle; for x in a b c d; do ./flips64 d/$x 10 1; done; ./flips256 d/k256 5 2;;
proof) for k in 64 128 512; do pay $P $OUT/proof$k $k "$QUICK4" test_proof.cpp circuit.cpp || exit 1; done
  ./proof64 33 d/a.stm d/a.wit 3000; ./proof64 34 d/b.stm d/b.wit 7; ./proof64 12 d/c.stm d/c.wit; ./proof128 7 d/k128.stm d/k128.wit 4; ./proof512 5 d/k512.stm d/k512.wit 2000; pay $P $OUT/parallel 64 "$QUICK4 -fopenmp" test_proof.cpp circuit.cpp || exit 1; ./parallel 3 d/d.stm d/d.wit 3
  echo random tables; pay $P $OUT/random 64 "$QUICK4" demo.cpp random_tables.cpp || exit 1; ./random 1 | grep -oE '^prove . .*|^forcing.*|fold = definition .'
  for k in 128 256 512; do pay $P $OUT/demo$k $k "" demo.cpp circuit.cpp || exit 1; ./demo$k 2 d/k$k.stm d/k$k.wit | grep -oE '^K .*|^prove . .*|fold = definition .|differs on .|^fast.*' | sed "$S"; done;;
ideal) rm -rf neg rel; mkdir neg rel; DUMP=neg $PY $C/attacks.py; $PY $C/flood.py; $PY $C/refusals.py; $PY $C/walk.py 73 1000 .5; $PY $C/walk.py 11 170 .15 rel
  for x in test0 test1 file first last sdet; do echo "out: $x $(OFF=$x $PY $C/walk.py 5 250 .6 2>&1 | tail -1 | cut -d'}' -f1)}"; done;;
filled) $PY $C/test_rows.py ./librows.so rel neg; ROWS=./librows.so $PY $C/attacks.py; ROWS=./librows.so $PY $C/walk.py 81 300 .5;;
real) ./dump64 $(ls neg/*.stm | head -1) t.txt f > fams.txt; PAY=./libpay_64q.so FAMS=fams.txt $PY $C/attacks.py; PAY=./libpay_64q.so $PY $C/real.py neg neg - 0 1
  rm -rf ex few bad; mkdir ex few bad; PAY=./libpay_64.so $PY $C/walk.py 91 300 .08 ex; for f in $(ls ex/*.stm | head -8); do cp ${f%stm}* few; done
  PAY=./libpay_64t.so $PY $C/real.py bad few bad 0 1; PAY=./libpay_64t.so $PY $C/real.py bad neg bad 1 4; $PY $C/real.py two few . 0 1; $PY $C/real.py two bad . 0 1
  PAY=./libpay_64q.so $PY $C/real.py cut few - 0 4; $PY $C/test_checker.py . few; $PY $C/test_field.py; $PY $C/test_abi.py ./libpay_64.so rel;;
block) sh $TOP/../../../shared/keccak-block-proof/build.sh $([ $RT = 1 ] && echo w || echo pins) block || exit 1; block/program 15 block/program.bin > /dev/null; cp tab64.bin block/tables
  PAY=./libpay_64t.so BLOCK=block ENTRY=w-16 $PY $C/walk.py 91 200 .1;;
symbol) pay $P $OUT/symbol 256 "$QUICK4" test_symbol.cpp circuit.cpp || exit 1; ./symbol d/k256.stm d/k256.wit;;
tags) $PY $C/count_tags.py;;
records) for b in 15 17 21 29; do ./program $b program$b; done; ./simulate 21 64 sim.bin; ./check sim.bin; ./run_program program21 sim.bin 64; ./free_bits program21 sim.bin; ./simulate 15 $((15+4*RT)) false.bin 1 faults; ./check false.bin | xargs; ./run_program program15 false.bin 0; ./test_words sim.bin; ./test_words_avx2 sim.bin; ./test_big
  rm -rf pr; mkdir pr; ./prove rel pr 0 1 1; ./make_records tab64.bin pr rec.bin 60; $PY ../records/item.py 64 rec.bin tab64.bin; ./check rec.bin; ./run_program program15 rec.bin 320; ./record_flips tab64.bin rec.bin 576;;
portable) $PY $TK/portable/port.py $P ../portable > /dev/null || exit 1; pay $P $OUT/gfni 256 "$QUICK4" demo.cpp circuit.cpp || exit 1; ./gfni 1 d/k256.stm d/k256.wit | grep digest > gfni.txt
  for a in "avx512bw -march=x86-64-v4 -mpclmul -mprefer-vector-width=512" "avx2 -march=x86-64-v3 -mpclmul -DA2"; do set -- $a; d=$1; shift; ARCH="$*"; pay $OUT/$d $OUT/$d/demo 256 "$QUICK4" demo.cpp circuit.cpp || exit 1
    $d/demo 1 d/k256.stm d/k256.wit | grep digest | cmp -s - gfni.txt && echo $d: proof equal || echo $d: proof DIFFERS; pay $OUT/$d $OUT/$d/proof 64 "$QUICK4" test_proof.cpp circuit.cpp || exit 1; $d/proof 1 d/a.stm d/a.wit 500; done;;
esac
