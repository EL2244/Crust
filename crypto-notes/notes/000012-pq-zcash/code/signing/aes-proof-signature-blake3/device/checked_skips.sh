#!/bin/bash
# bash checked_skips.sh > checked_skips.out : the lasting skips of attack 3, on the build that checks the verifier's equations before it sends
cd "$(dirname "$0")/../../aes-signature-residue-tail/device" || exit
for n in 2 4 8; do NT=$n FN=back python3 ../../../shared/aes-signer/device/campaign.py column_check.c p fast "-DKAT=512 -DKM=5" ever 0; done
# in the wallet, every skip in zero() against the check, with and without the known answer
export FN=zero; t(){ python3 ../../../shared/aes-signer/device/wallet_faults.py "$@"; }
t columns-82 "" lasting 0; t columns-82 -k lasting 0
