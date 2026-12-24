#!/bin/bash
# run.sh DIR : builds the stand-in programs at both sizes, their images, and compares them with the pages -> sample.out
set -e; D=$(realpath -m "${1:?usage: run.sh DIR}"); cd "$(dirname "$0")"; mkdir -p "$D/small" "$D/full"
g++ -std=gnu++17 -fpermissive -w -O2 -march=native -I../../../shared/binary-kernels sample.cpp -o "$D/sample"
for s in small full; do
  "$D/sample" $s 16 1 "$D/$s"
  python3 build.py "$D/$s/V.prog" "$D/$s/S.prog" "$D/$s/image" > /dev/null
  python3 section2.py "$D/$s/image"
done
