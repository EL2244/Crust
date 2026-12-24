# test_rows.sh : forgeries against each constraint of a pair, at capacity 64 in both stages (after ../build.sh). THR = threads
cd "$(dirname "$0")"; D=../build/rows; mkdir -p $D; ulimit -s 262144
g++ -std=c++17 -O2 ${ARCH:--march=native} -w test_rows.cpp -o $D/test -pthread || exit 1
for p in Q M; do python3 dump_items.py $p 64 $D/$p || exit 1; echo stage $p; $D/test $D/$p ${THR:-4} 0 4 || exit 1; done
