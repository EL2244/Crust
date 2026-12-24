#!/bin/bash
# times.sh DIR : after build.sh and build.sh port (moved to bin-port/), times on one core a validator's close of an epoch at 100 payments
# a second, with uniform words and with 24 top bits ground to zero, and the scanning wallet's epoch at one payment a second. DIR holds 4 GB.
set -e; D=$(cd "${1:?usage: times.sh DIR}" && pwd); cd "$(dirname "$0")/.."; export OMP_NUM_THREADS=1
echo "processor: $(lscpu | sed -n 's/^Model name: *//p'), one core"
for d in bin bin-port; do for skew in 0 24; do $d/close_epoch 1.2288e8 "$D" $skew; done; done
bin/wallet_test m "$D" 1228800 8 1
