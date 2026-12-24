# grind.sh: builds and runs grind.cpp (AVX-512)
cd "$(dirname "$0")" || exit; C=../../logged-design/chain; mkdir -p $C/build
grep -m1 'model name' /proc/cpuinfo
g++ -std=c++17 -O2 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w -I$C -I$C/node/engine -I../../../shared/tower-kernels/node grind.cpp -o $C/build/grind && $C/build/grind
