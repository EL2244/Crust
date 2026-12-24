#!/bin/bash
# times.sh [DIR]: times of the reference code in each format; DIR = output of shared/aes-signer/build.sh c
# Each figure is the mean over 200 inputs of the best of 7 signings, or of 30 verifications, of that input.
cd "${1:-$(dirname "$0")/../../../shared/aes-signer/build/c}" || exit 1
[ -x ./sets ] || { echo "run shared/aes-signer/build.sh c first" >&2; exit 1; }
grep -m1 'model name' /proc/cpuinfo
for t in "1 1 3328 7 8 15 5 10 6 107 5 0" "1 2 1024 6 8 20 5 0 9 98 5 0" "2 3 3072 7 16 17 6 10 2 113 7 0" "2 4 1536 6 16 20 6 0 1 110 7 0" \
  "1 5 864 5 8 27 6 0 0 135 5 1" "1 6 4352 8 8 17 6 0 0 136 5 1" "3 7 3072 7 16 17 6 10 2 113 7 0" "3 8 1536 6 16 20 6 0 1 110 7 0"; do
  set -- $t; echo "format $2: $(F=$2 Q=200 ./sets $1 "${@:3}" 2>&1 >/dev/null)"
done
