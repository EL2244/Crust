#!/bin/sh
# kernels.sh DIR: builds into DIR, and writes wallet_kernels.out and kernels_times.out.
# It times wallet_kernels.c, and the cross-prover batcher on 1,024 state proofs.
set -e
S=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; B=$(cd "$1" && pwd)
gcc -O3 -fno-strict-aliasing -march=native -w -I$S/../../shared/binary-kernels $S/wallet_kernels.c -o $B/wallet_kernels
(cd "$S/../cross-prover-batching" && sh build.sh $B -DGAPN)
echo "one core of $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | xargs), gcc $(gcc -dumpversion)" > $S/kernels_times.out
$B/wallet_kernels > $S/wallet_kernels.out 2>> $S/kernels_times.out
cd "$B"; [ -f wires ] || ./wallets 1024 1 wires > /dev/null
./node p 10 wires 5 out >> $S/kernels_times.out
