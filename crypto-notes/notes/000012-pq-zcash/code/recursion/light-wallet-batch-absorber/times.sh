#!/bin/sh
# Times on one core, after build.sh. Wallets: medians over 301 proofs, in microseconds; "total" includes the check of the table.
cd "$(dirname "$0")/bin" || exit
for h in "turbo256 222222" "turbo128 444" "shake128 444"; do set -- $h
  echo "# wallet $1: warm, then with the caches evicted before each proof"
  AR=$2 GB=4 TOUCH=1 ./$1 52 64 512 26 0 2>&1 >/dev/null
  AR=$2 GB=4 TOUCH=2 ./$1 52 64 512 26 0 cold 2>&1 >/dev/null
done
echo "# the validator's field work, without and with one pass over the table for the batch"
AR=222222 GB=4 TABLE=1 ./turbo256 52 64 512 26 0 2>&1 >/dev/null | tail -3
echo "# block proofs: turbo256, turbo128, shake128"
for b in 15 17 18; do ./block_turbo256 $b 7 0 2>&1 >/dev/null; done
for b in 15 17 18; do ./block_turbo128 $b 7 0 2>&1 >/dev/null; done
for b in 15 17; do ./block_shake128 $b 7 0 2>&1 >/dev/null; done
