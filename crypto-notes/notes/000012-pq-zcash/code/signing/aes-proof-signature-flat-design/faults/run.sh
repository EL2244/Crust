#!/bin/bash
# bash run.sh : short sampled fault runs on the two suite C signers in the test frame
cd "$(dirname "$0")" || exit 1; P=../../../shared/aes-signer/device/campaign.py; t(){ python3 $P tested.c c "$@"; }; r(){ python3 $P rerun.c c "$@"; }
K="-DKAT=512 -DKM=6"
for s in short fast; do t $s "" stat 8; t $s "$K" stat 8; r $s "" stat 8; r $s -DKAT=512 stat 8; done
t fast "" rand 200; t fast "" aim 200; t fast -DNOCMP rand 100; t fast "" flash 100; ST=1 t fast "" stuck 100
t fast "" ever 150; t fast "$K" ever 150; t fast "" fever 100; t fast "$K" both 100; t fast "" fboth 50
t fast -DNOIMG builds 10; t fast "" builds 10; t fast "$K" abort 256; MK=51,32,52,33,34,35,36,37 t fast "" dep 100
r fast "" abort 128; r fast -DNOLATE=1 flash 200; r fast "" flash 200; ST=1 SD=2 r fast -DNOLATE=1 stuck 200; ST=1 SD=2 r fast "" stuck 200
FN='go|stage|sel|sign|resume|side' r fast "" aim 200; MK=61,63,34,35,36,37 r fast "" dep 100
