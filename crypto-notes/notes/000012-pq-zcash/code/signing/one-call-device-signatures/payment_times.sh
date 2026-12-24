#!/bin/sh
# Proving and verifying times, on one core, for the payments of payment_counts.sh with this signature, at the smaller tree depth.
# bench reports the mean of 20 proofs and of 9 verifications. Each setting is run five times, and the median is printed.
B=${BIN:-../../shared/blake3-proof/target/release}
export RAYON_NUM_THREADS=1
grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //'
median() { sort -n | sed -n 3p; }
for s in ONE_CALL=23:1 ONE_CALL=23:2 "ONE_CALL=23:3 ROWS=51" "ONE_CALL=23:4 ROWS=51"
do
  runs=$(for i in 1 2 3 4 5; do env $s SLACK=14 "$B/bench" S 2 2 auto 2>/dev/null || exit 1; done) || exit 1
  calls=$(echo "$runs" | sed -n -E '1s/.*, calls ([0-9]+) .*/\1/p')
  prove=$(echo "$runs" | sed -E 's/.*prove ([0-9.]+) ms.*/\1/' | median)
  verify=$(echo "$runs" | sed -E 's/.*verify ([0-9.]+) ms.*/\1/' | median)
  echo "$s: calls $calls, prove $prove ms, verify $verify ms"
done
