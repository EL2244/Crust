# test_tops.sh [flips] : the head and top programs against Open and Check, at the capacities in KS (after build.sh with the same KS)
cd "$(dirname "$0")/.." || exit 1; ulimit -s 262144; export LD=$PWD/build/lying/lib; rm -rf "$LD"; mkdir -p "$LD"; cp -p build/lib/lib* "$LD" || exit 1
g++ -std=c++17 -O2 -march=native -w -shared -fPIC seal/test_tops.cpp -o build/libtest_tops.so -pthread -ldl & P=$!
g++ -std=c++17 -O2 -march=native -mprefer-vector-width=512 -mno-vzeroupper -fno-aggressive-loop-optimizations -fno-strict-aliasing -w -shared -fPIC -fvisibility=hidden \
  -I. -Inode/engine -I../../../shared/tower-kernels/node node/lying.cpp -o "$LD/nd.o" -pthread -ldl || exit 1; wait $P || exit 1
for f in "$LD"/libnd_*; do cp "$LD/nd.o" "$f" || exit 1; done
for k in ${KS:-256}; do BR=0:M:$k python3 seal/test_tops.py build/libtest_tops.so ${1:-64} || exit 1; done
