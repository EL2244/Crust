#!/bin/bash
# build.sh [key|pins] : needs g++ with AVX-512, GFNI, VBMI; Python with numpy, blake3, pycryptodome; an OpenSSL with SLH-DSA and ML-KEM (OPENSSL = program, SSL_INC = headers)
set -e; cd "$(dirname "$0")"; . ./config.sh $1; cd "$OUT"; printf %s $SRC > src.id; $PY ../chain/params.py . > /dev/null
# the library is copied under another soname, so that it loads beside the one that Python holds
sed 's/libcrypto\.so\.3/libcryptq.so.3/g' $(ldd $(command -v ${OPENSSL:-openssl}) | awk '/libcrypto/{print $3}') > libcryptq.so.3
gcc -O2 -shared -fPIC -I${SSL_INC:-/usr/include} ../chain/prim.c -o libprim.so -Wl,--no-as-needed -l:libdl.so.2 -l:libpthread.so.0 ./libcryptq.so.3 -Wl,-rpath,'$ORIGIN' || exit 1
mkdir -p d; for a in "64 a 1" "64 b 2 40 0 1 0 41 0" "64 c 3 0 1 0 0 0 0" "64 d 4 63 0 0 1 0 62" "128 k128 5" "256 k256 6" "512 k512 7"; do set -- $a; k=$1; o=$2; shift 2; $PY $P/instance.py $k d/$o $*; done
L="-fPIC -shared -fvisibility=hidden"
rm -f libpay_64.so libpay_64t.so libpay_64q.so librows.so dump64 tables64; pay $P $OUT/libpay_64.so 64 "$L" prover.cpp circuit.cpp || exit 1; pay $P $OUT/libpay_64t.so 64 "$L -DTEST" prover.cpp circuit.cpp || exit 1; pay $P $OUT/libpay_64q.so 64 "$L $QUICK4" prover.cpp circuit.cpp || exit 1
pay $P $OUT/librows.so 64 "-fPIC -shared" rowlib.cpp || exit 1; pay $P $OUT/dump64 64 "" dump.cpp circuit.cpp || exit 1; pay $P $OUT/tables64 64 "" tables.cpp circuit.cpp || exit 1; [ -x ./tables64 ] || exit 1; for f in libpay_64.so libpay_64t.so libpay_64q.so librows.so dump64; do [ -f $f ] || exit 1; done; PID=pid.bin ./tables64 tab64.bin > /dev/null
R=../records; F="-O2 -w -fno-strict-aliasing -fopenmp $RF -I$R -I$P"; X="g++ -std=gnu++17 -fpermissive $F"
gcc $F -O3 $ARCH -c $R/words.c -o words.o || exit 1; gcc $F -O3 -mpclmul -mavx2 -c $R/words.c -o words_avx2.o || exit 1
for f in check simulate test_words run_program; do $X -march=native $R/$f.cpp words.o -o $f || exit 1; done; $X -march=native -xc++ - -xnone words.o -o free_bits < $TOP/../../../systems/flat-ledger-theorems/block-proof/free_bits.cpp || exit 1; $X $R/program.cpp words_avx2.o -o program || exit 1; $X $R/test_words.cpp words_avx2.o -o test_words_avx2 || exit 1; gcc $F $R/test_big.c words_avx2.o -o test_big || exit 1
gcc $F -DWD=$WD $R/prove.c ./libpay_64.so -o prove || exit 1; $X -march=native -DPAY $R/make_records.cpp words.o ./libpay_64.so -o make_records || exit 1; $X -march=native $R/test_flips.cpp words.o ./libpay_64t.so -o record_flips || exit 1
