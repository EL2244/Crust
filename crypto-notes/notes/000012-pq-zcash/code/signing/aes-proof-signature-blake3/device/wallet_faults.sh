#!/bin/bash
# bash wallet_faults.sh > wallet_faults.out : faults in the signer of suite P inside the wallet shell. The sweep tries every instruction as a lasting skip. "sweep" runs it alone, and "sample" runs all but the sweep.
cd "$(dirname "$0")"; t(){ python3 ../../../shared/aes-signer/device/wallet_faults.py "$@"; }
if [ "$1" != sweep ]; then
t 82 "" single 600; t 82 "" control 1000; t 82 "" flash 300; t 82 "" stuck 150; t 82 "" equal 200; t 82 "" fresh 200
t 82 -DNOCMP single 100; t 82 "-k -DNOIMG" builds 10; t 82 -k builds 10; t 82 "" refusals; t 82 "" selftests; t 81 "" refusals; t 81 "" single 100; t 81 "" lasting 300
fi
[ "$1" = sample ] || { t 82 "" lasting 0; t 82 "" quiet 16; }
