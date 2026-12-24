#!/bin/bash
# planted.sh : builds the test with each planted bug of wallet.h, and prints how it ends. Number 99 plants nothing, and
# runs the same shortened test. J sets the number of jobs.
cd "$(dirname "$0")/.."; mkdir -p bin
one() {
  g++ -std=gnu++17 -O2 -fno-strict-aliasing -fno-aggressive-loop-optimizations -fopenmp -w -march=native -DMU=$1 -Ifiles \
    streaming/wallet_test.cpp files/server.cpp -o bin/planted-$1 || exit 255
  T=$(mktemp -d) || exit
  timeout 900 bin/planted-$1 t $T > $T.log 2>&1
  case $? in
    0) echo "bug $1: passes" ;;
    1) echo "bug $1: fails a check" ;;
    134 | 139) echo "bug $1: crashes" ;;
    *) echo "bug $1: no verdict" ;;
  esac
  rm -r "$T" "$T.log" "bin/planted-$1"
}
export -f one
(seq 1 31; echo 99) | xargs -P ${J:-4} -I{} bash -c 'one {}' | sort -k2n
