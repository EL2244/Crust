#!/bin/bash
# bash faults.sh : sampled fault runs on signer.c.  bash faults.sh all : the sweeps over all sites
cd "$(dirname "$0")"; t(){ python3 ../../../shared/aes-signer/device/campaign.py signer.c p "$@"; }
K="-DKAT=512 -DKM=5"; S="-DKAT=512 -DKM=15"; C='sign|side|same|find2?|wipe|image|send|gate|pos2?'
if [ "$1" = all ]; then t fast "$K" ever 0; t fast "$K" evm 2; FN=$C t fast "$K" all 1; t short "$S" ever 0; exit; fi
t fast "" stat 8; t fast "$K" stat 8; t short "" stat 8; t short "$S" stat 8; t fast -DFIXC=1 trace 5; t short -DFIXC=1 trace 4
t fast "$K" abort 256; t fast "" builds 10; t fast -DNOIMG builds 10; t fast -DNOCMP rand 100
t fast "$K" rand 200; t fast "$K" flash 100; ST=1 t fast "$K" stuck 100; t fast "$K" both 100; t fast "$K" fboth 50; FN=$C t fast "$K" aim 200
t fast "$K" ever 200; FN=back t fast "$K" ever 0; FN=back t fast "$K" evm 2; t short "$S" rand 60
FN=send t fast "$K" all 1; FN=send t fast "$K" ever 0
for n in 2 3 4 5 6 7 8; do NT=$n FN=back t fast "$K" ever 0; done  # the sites that pass the known-answer test depend on the network id
t fast "$K" cond 0
