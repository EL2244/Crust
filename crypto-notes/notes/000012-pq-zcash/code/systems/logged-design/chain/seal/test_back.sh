# test_back.sh : steps 4 and 5 alone, on shapes of one, two and three levels, with a cheating prover; the reader. ARCH = flags in place of -march=native
cd "$(dirname "$0")" || exit 1; mkdir -p ../build; C="g++ -std=c++17 -O3 ${ARCH:--march=native -mprefer-vector-width=512} -fno-strict-aliasing -w -pthread back.cpp"; set -e
$C -include cheats.h test_back.cpp -o ../build/test_back & $C test_reader.cpp -o ../build/test_reader; wait $!
../build/test_back
for n in "500 1" 1800 "6300 1" 100000 "400000 4"; do set -- $n; ../build/test_back $1 ${THR:-4} $2; done
for n in 500 2000; do ../build/test_reader $n; done
