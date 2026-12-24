#!/bin/bash
# bash frame_faults.sh > frame_faults.out : faults in column_check.c, in the test frame of shared/aes-signer/device
cd "$(dirname "$0")"; t(){ python3 ../../../shared/aes-signer/device/campaign.py column_check.c p fast "$@"; }; K="-DKAT=512 -DKM=5"
FN=fill t -DONCE=1 once 40; t "$K" abort 256; t "$K" both 100; t "$K" ever 0; t "$K" evm 2; t "$K" cond 0
