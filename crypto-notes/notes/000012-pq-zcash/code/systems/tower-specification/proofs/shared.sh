#!/bin/bash
# shared.sh : builds the programs, and links work/ in this folder to the output of all.sh. That output is kept under TMPDIR, named by a
# hash of its sources, so that several copies of the code make it once.
set -e; here=$(cd "$(dirname "$0")"; pwd); cd "$here/../../.."; image=systems/proof-tower-machine-checks/image
key=$(cat $image/*.{py,txt} $(cat $image/sources.txt) shared/wallet-proof/{,batch/}*.{h,c*} shared/proof-node/*/*.[ch] shared/keccak-batch/*.[ch] \
  short-proofs/short-tower-block/*.{cc,py} systems/tower-specification/{src/*.rs,src/bin/payments.rs,circuits/*.{c,h,cpp},circuits/text/*,proofs/*.*} \
  sets/pruned-epoch-nonspend/child/*/*.h | sha256sum | cut -c1-16)
work=${TMPDIR:-/tmp}/tower-$key; mkdir -p $work; ln -sfn $work $here/work
exec 9> $work/lock; flock 9
if [ -e $work/done ]; then flock -u 9; bash $image/tools.sh; bash $here/build.sh; else bash $here/all.sh $work; touch $work/done; fi
