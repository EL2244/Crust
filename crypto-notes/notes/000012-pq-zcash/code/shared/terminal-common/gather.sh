#!/bin/bash
# gather.sh FILES PAYMENTS BATCHES DIR : collects in DIR what blocks.py and the terminals' scripts blocks.sh read, from the folders that
# ../../systems/tower-specification/proofs takes and writes
set -e; mkdir -p $4
cp $1/{batch.kf,union.prog,union.prog.cov,reg.txt,top.prog,top.fmt} $2/table $4; cp $1/tag.bin $4/tag
for f in $3/batch.*; do cp $f $4/b${f##*.}; done
