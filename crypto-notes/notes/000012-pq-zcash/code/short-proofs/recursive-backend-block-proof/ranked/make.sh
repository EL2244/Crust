#!/bin/bash
# make.sh DIR [runs] : formats and proofs of the ranked merges over the batches in DIR (see make.py). One core a prover unless OMP_NUM_THREADS says otherwise.
set -e; D=$(realpath $1); cd "$(dirname "$0")/.."; bash build.sh compile-ranked; S=../../shared; N=$S/proof-node; P=../../systems/one-proof-design/steps
A="-O3 -march=native -fopenmp -fno-strict-aliasing -w -DFORM=2 -DNW=6 -DFB0=1 -I$P -I$N/batch -I$N/common"
for h in "" -hooks; do gcc $A ${h:+-DHOOKS} $P/step.c bin/o/ranked.{blake3,commit,formats,interpreter,tables,blake3_batch}.o -lm -o bin/prove-ranked$h; done
gcc $A -shared -fPIC -Wl,-Bsymbolic ranked/item_hash.c -o bin/item_hash.so
ulimit -s 65536; export OMP_NUM_THREADS=${OMP_NUM_THREADS:-1}; python3 ranked/make.py $D ${2:-1}
