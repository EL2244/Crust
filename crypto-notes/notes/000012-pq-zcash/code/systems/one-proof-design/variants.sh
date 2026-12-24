#!/bin/bash
# variants.sh DIR : on the folder that run.sh has filled, the wallet's prover without AVX-512, and batches at round errors of 2^-136; prints variants.out
set -e; W=$(realpath $1); cd "$(dirname "$0")"; H=$PWD; P=$H/../../shared/wallet-proof; export OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1; ulimit -s 65536
for a in "native" "haswell -mpclmul" "westmere"; do
  d=$W/arch-${a%% *}; mkdir -p $d/bin; cp $W/{circuit,prog,shape,fd} $d/; gcc -O3 -march=$a -w -c $P/keccak8.c -o $d/k.o
  g++ -std=c++20 -O3 -march=$a -fno-strict-aliasing -w -Wno-psabi -I$P -DWALLET_CODE_DIGEST=0,0,0,0 cell/wallet.cpp $d/k.o $W/target/release/libonecell.a -lpthread -ldl -o $d/bin/wallet
  echo "built for $a:" $($d/bin/wallet time $d 21 | grep '^prover\|^proof' | paste -sd';')
done
d=$W/error-136; mkdir -p $d; cp -r $W/bin $W/reg.txt $d/; sh cell/proofs.sh build $d $(grep error-136 cell/options.txt | cut -d' ' -f2-) > /dev/null; sh cell/proofs.sh make $d 64 0 64 $d/p
head -c $((61050 * 64)) $W/all.rec > $W/p.rec
for f in $W/p.rec $d/p.rec; do for i in $(seq 16); do cat $f; done > $f.16; mv "$f.16" "$f"; done   # full batches, since the prover skips empty slots
for x in "$W 9 4" "$d 10 8"; do set -- $x; cd "$1"
  for n in small large; do read _ g _ s < <(grep ^$n $H/steps/shapes.txt); $P/batch/bin/format prog $g $2 10 $3 $s v.kf > /dev/null
    echo "errors 2^-$((128 + $3)), $((8 << g)) slots:" $($P/batch/bin/prove v.kf p.rec v.batch 5 2>&1 | grep -o 'proof [0-9]* B\|[0-9.]* ms a slot' | paste -sd,); done
done
echo "one core of$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2); milliseconds"
