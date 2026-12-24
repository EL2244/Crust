#!/bin/bash
# run.sh base|middle key|pins narrow|wide : builds and tests one type. run.sh alone runs all eight, JOBS at a time
cd "$(dirname "$0")"; H=$PWD; [ $1 ] || { T=$(echo {base,middle}-{key,pins}-{narrow,wide}); mkdir -p build; echo $T | xargs -n 1 -P ${JOBS:-2} bash -c 'bash run.sh ${0//-/ } > build/$0.log' || exit 1; for t in $T; do cat build/$t.log; done; exit; }
. ./config.sh $*; echo "== $*"; Q="-DGS=4,4,4,4,4,4 -DTEST"; I="python3 $TW/payment/instance.py"; mkdir -p d
pids=; for k in 128 256 512; do pay $OUT/demo$k $k "" demo.cpp circuit.cpp & pids="$pids $!"; $I $k d/k$k 5; done; for p in $pids; do wait $p || exit 1; done
pids=; for f in test_proof read; do pay $OUT/$f 64 "$Q" $f.cpp circuit.cpp & pids="$pids $!"; done; pay $OUT/simulator 64 -DTEST simulator.cpp circuit.cpp & pids="$pids $!"; for p in $pids; do wait $p || exit 1; done
pids=; for f in test_fill test_flips; do pay $OUT/$f 64 "" $f.cpp & pids="$pids $!"; done; pay $OUT/libpay_t.so 64 "-fPIC -shared -fvisibility=hidden -DTEST" prover.cpp circuit.cpp & pids="$pids $!"
$I 64 d/a 1; $I 64 d/b 2 40 0 1 0 41 0; $I 64 d/c 3 0 1 0 0 0 0; for p in $pids; do wait $p || exit 1; done
for k in 128 256 512; do echo $(./demo$k 1 d/k$k.stm d/k$k.wit | grep -oE '^K .* B|^prove . check .|fold = definition .|fast = slow bytes .'); done
./test_fill d/a d/b d/c | tail -3; ./test_flips d/a 3 1; ./test_flips d/b 3 2; ./read d/a.stm d/a.wit; ./read d/b.stm d/b.wit
./test_proof 33 d/a.stm d/a.wit 600 > t1 & ./test_proof 34 d/b.stm d/b.wit 3 > t2 & ./test_proof 4 d/c.stm d/c.wit > t3 & wait; cat t1 t2 t3; ./simulator d/a.stm d/a.prt 20
F="-O2 -w -march=native -fno-strict-aliasing -fopenmp $RF $FB -I$FO -I$R -I$P"; gcc $F -O3 -c $R/words.c -o words.o || exit 1
for f in simulate check test_words program run_program free_bits; do g++ -std=gnu++17 -fpermissive $F $R/$f.cpp words.o -o $f || exit 1; done; g++ -fpermissive $F $R/test_flips.cpp words.o ./libpay_t.so -o record_flips || exit 1
for b in 15 17 21 29; do ./program $b program$b; done; ./simulate 21 16 sim; ./check sim; ./run_program program21 sim 64; ./free_bits program21 sim; ./simulate 15 $((RT>1?23:17)) false 1 faults; echo $(./check false) "(17 and 18 hold no fault in six rounds)"; ./run_program program15 false 0; ./test_words sim
JOBS=3 bash $C/shared/flat-releases/releases.sh $1-$2-$3 64 16 rel || exit 1; python3 $R/item.py 64 rel/records rel/tables; ./run_program program15 rel/records 320; ./record_flips rel/tables rel/records 288
