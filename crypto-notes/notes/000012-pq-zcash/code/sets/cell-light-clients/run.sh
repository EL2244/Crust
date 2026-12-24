#!/bin/sh
# sh run.sh writes stage_one.out, xor_reads.out and trial.out. RUN may name a wrapper that pins a core.
set -e
cd "$(dirname "$0")"
t=$(mktemp -d)
cpu=$(sed -n 's/^model name.*: //p' /proc/cpuinfo | head -1)
clang -O3 -march=native stage_one.c -o "$t/stage_one"
clang -O3 -march=native xor_reads.c -o "$t/xor_reads"
{ echo "$cpu"; $RUN "$t/stage_one"; } > stage_one.out
{ echo "$cpu"; for a in '10912 4040 4' '1086 4320 8' '200000 4616 4' '200000 4608 8'; do $RUN "$t/xor_reads" $a; done; } > xor_reads.out
{
  echo "$cpu"
  for flags in -march=native -mavx2 -msse2; do
    clang -O3 -g $flags trial.c -lcrypto -o "$t/trial$flags"
    echo "built with $flags"
    $RUN "$t/trial$flags" time
  done
  "$t/trial-march=native" test
} > trial.out
rm -r "$t"
