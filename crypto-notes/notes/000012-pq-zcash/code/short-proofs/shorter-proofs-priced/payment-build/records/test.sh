#!/bin/bash
# test.sh [stock 8|S0 4] : builds and tests the records of set A with the standard signer or with ours, on simulated bodies and on proofs of the prototype at K = 64
cd "$(dirname "$0")/.."; . ./config.sh A ${1:-stock} ${2:-8}; export MM; B="15 17 21 29"; S=a; [ $MU8 = 4 ] && B="4 6 10" S=a-s0; set -- $B; R=../records; W=$TOP/../../../quantum-proofs/quantum-ledger-reductions-set/toy-build/records; export OMP_STACKSIZE=64M
F="-O2 -w -fno-strict-aliasing -fopenmp -DC_OM=$OM -DMU=$MU8 $FB -I$FO -I$R -I$TOP"; X="g++ -std=gnu++17 -fpermissive $F -idirafter $W"
pay libpay_t.so 64 "-fPIC -shared -fvisibility=hidden -DTEST" prover.cpp circuit.cpp & P=$!
gcc $F -O3 -march=native -mprefer-vector-width=512 -c $R/words.c -o words.o || exit 1; gcc $F -O3 -mpclmul -mavx2 -c $R/words.c -o words_avx2.o || exit 1
for f in check simulate test_words run_program program; do $X -march=native $R/$f.cpp words.o -o $f || exit 1; done; for f in test_words check; do $X $R/$f.cpp words_avx2.o -o ${f}_avx2 || exit 1; done
wait $P || exit 1; $X -march=native $R/test_flips.cpp words.o ./libpay_t.so -o record_flips || exit 1; $X $R/test_flips.cpp words_avx2.o ./libpay_t.so -o record_flips_avx2 || exit 1
for b in $B; do ./program $b program$b; done; ./simulate $3 16 sim.bin; ./check sim.bin; ./run_program program$3 sim.bin 200 forge; echo "words: $(./test_words sim.bin)"; echo "words, AVX2: $(./test_words_avx2 sim.bin)"
rm -rf rel; KEEP=1 bash $TK/../flat-releases/releases.sh $S 64 16 rel || exit 1; gcc $F $R/test_anchor.c $PWD/rel/libpay.so -o test_anchor || exit 1; ./test_anchor rel/d/1; $PY $R/item.py 64 rel/records rel/tables; ./check_avx2 rel/records; ./run_program program$1 rel/records 400; ./record_flips rel/tables rel/records 576; echo "AVX2, $(./record_flips_avx2 rel/tables rel/records 0 | tail -n 1)"
