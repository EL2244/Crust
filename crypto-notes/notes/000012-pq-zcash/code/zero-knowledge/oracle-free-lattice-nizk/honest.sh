#!/bin/sh
# three proofs at each of the four sizes; writes honest.out. RUN is an optional prefix, such as "taskset -c 2"
cd "$(dirname "$0")" || exit 1
{
  echo "machine: $(lscpu | sed -n 's/^Model name: *//p'), one core; $(g++ --version | head -1)"
  for s in 16:4 40:21 60:24 383:19; do
    g++ -O3 -march=native -std=c++17 -DNBIT=${s%:*} -DNK=${s#*:} honest.cc -o honest_sized || exit 1
    $RUN ./honest_sized 256 3 || exit 1
  done
} > honest.out
rm honest_sized
