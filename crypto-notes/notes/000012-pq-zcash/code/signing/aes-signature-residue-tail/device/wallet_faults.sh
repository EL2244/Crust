#!/bin/bash
# bash wallet_faults.sh > wallet_faults.out : faults in these signers inside the wallet shell.
cd "$(dirname "$0")"; t(){ python3 ../../../shared/aes-signer/device/wallet_faults.py "$@"; }
t 85 "" refusals; t 85 "" equal 200; t 85 "" fresh 200; t 85 "" single 600; t 85 "" control 500; t 85 "" selftests
t 87 "" single 600; t columns-82 "" refusals; t columns-82 "" equal 200
