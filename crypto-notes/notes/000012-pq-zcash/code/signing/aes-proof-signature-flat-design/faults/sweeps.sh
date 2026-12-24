#!/bin/bash
# bash sweeps.sh > sweeps.out : the key from the time of the reply under schedule S, and every instruction of tested.c as a lasting skip
cd "$(dirname "$0")"; P=../../../shared/aes-signer/device/campaign.py; t(){ python3 $P tested.c c fast "$@"; }; K="-DKAT=512 -DKM=6"
python3 $P rerun.c c fast "" delay 256; t "" fever 300; t "$K" cover 0; t "$K -DNOLEAST=1" ever 0; t "$K -DNOLEAST=1" evm 2; t "$K" ever 0; t "$K" evm 2; t "$K" cond 0
FN="fill|cells|kd|ch" t "" fever 0
