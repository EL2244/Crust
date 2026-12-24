#!/bin/sh
# builds into ${OUT:-build} and runs the tests: sh run.sh > run.out (times go to stderr).  clang, AVX-512 VNNI; BIG=1 adds the runs at size; TH sets the workers of the table builds
cd "$(dirname "$0")" || exit 1
F="-O3 -march=native -mprefer-vector-width=512 -ffp-contract=off -w"; TH=${TH:-1}; O=${OUT:-build}; mkdir -p "$O" || exit 1
for x in vectors table fileread edge samplers pads refusals client; do clang $F $x.c -o "$O/$x" -lm -lpthread || exit 1; done
clang $F -DNO512 client.c -o "$O/narrow" -lm -lpthread || exit 1
r(){ echo "# $*"; x=$1; shift; "$O/$x" "$@" || exit 1; }
r vectors; r samplers > "$O/samplers.txt"; python3 samplers.py < "$O/samplers.txt" || exit 1; r pads; r refusals
r table 0 8192 4096 2048 4 4 4 10 $TH 1; r table 0 8192 256 16 32 24 4 10 $TH 2; r table 0 9000 64 16 512 496 8 10 $TH 1; r table 0 1000 64 16 64 64 2 40 $TH
export LP=2; r table 0 1500 256 16 32 24 4 6 $TH; unset LP; export WIDE=1; r table 5 3000 2048 2048 1 1 2 3 $TH; unset WIDE; r table 77777 4192 2048 2048 2 2 2 10 $TH
r fileread 300001 2,1 64,52 8,31,1,2048 16,5 4 $TH 50000
echo "# client: write a session, replay it with 4-lane vectors"; "$O/client" w "$O/session" && "$O/narrow" r "$O/session" || exit 1
[ -z "$BIG" ] || { r table 0 32768 1024 16 128 120 4 64 $TH; r table 0 22800 16384 2048 4 4 4 64 $TH; r fileread 14745600 2,2 128,116 8,31,1,2048 32,7 64 $TH; r fileread 122880000 6,3 8,6 8,31,0,512 256,4 64 $TH; r fileread 147456000 6,2 128,116 8,31,1,2048 64,9 4 $TH; }
