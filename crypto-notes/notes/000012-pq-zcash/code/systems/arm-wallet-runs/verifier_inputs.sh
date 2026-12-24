#!/bin/bash
# verifier_inputs.sh DIR: circuit files, statements and proofs for verifiers.sh. Needs AVX-512 with GFNI, 6 GB and about 25 core-minutes.
set -e; C=$(cd "$(dirname "$0")/../.."; pwd); T=$C/systems/tower-specification; M=$C/systems/proof-tower-machine-checks/image; B=$C/short-proofs/short-tower-block
R=$C/short-proofs/recursive-backend-block-proof; A=$C/recursion/masked-wallet-aggregation/circuit; mkdir -p $1; cd "$1"; ulimit -s 65536
bash $M/tools.sh; bash $T/proofs/build.sh; sh $T/circuits/make.sh circuits; python3 $M/compile.py $M/main.txt circuits files
$T/target/release/payments pay payments=1024; bash $T/proofs/wallets.sh circuits files pay 1024 records $JOBS; python3 $T/proofs/blocks.py files pay records blocks
for n in 75 1024; do FRESH=1 $B/bin/block-proof prove files/image blocks/statement.$n block.$n blocks/batch.0; done
bash $R/build.sh terminal compile-batch; bash $C/shared/terminal-common/gather.sh files pay blocks terminal; printf %032d 1 > terminal/secret
for n in 512 12288; do ROOMS=$n BLOCKS=1 bash $R/blocks.sh terminal fast; mv terminal/proof.0 "terminal/proof.$n"; done
bash $A/real.sh seal 64; cd seal; gcc -O3 -march=native -fopenmp -fno-strict-aliasing -w -I$C/shared/binary-kernels $C/shared/masked-seal/main.c -o seal
for n in 75 910; do
  mkdir -p $n; python3 $A/pack.py image records $n $n table; ./seal admit image $n/list $n/records $n/witness; SEED=1 ./seal prove image $n/list $n/witness $n/seal; rm "$n"/{records,witness}
done
