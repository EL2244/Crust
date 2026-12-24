#!/bin/sh
# Single-core times and peak memory for the payments of payment_counts.sh. Each figure is the median of three runs; a run of bench averages 20 proofs and 9 verifications.
# Usage: payment_times.sh [proofs-S] [proofs-L] [step] [merges-S] [merges-L]; no argument runs all, in about half an hour.
# PIN is an optional prefix that pins a command to an idle core, such as "taskset -c 3".
B=${BIN:-../../shared/blake3-proof/target/release}; export RAYON_NUM_THREADS=1
[ -x "$B/bench" ] || { echo "build $B/bench first" >&2; exit 1; }
C630=CODED=4,11,0,0,4,75,8,0/2,10,5,5,5,5,5,5,5,5,5,5; C453=CODED=4,7,0,0,4,86,10,0/2,12,8,8,8,8,8,7
med() { awk '{ for (i = 1; i <= NF; i++) v[i] = v[i] " " $i } END { for (i = 1; i <= NF; i++) { split(v[i], a, " "); x = a[1]; y = a[2]; z = a[3]; printf "%s ", (x - y) * (x - z) <= 0 ? x : (y - x) * (y - z) <= 0 ? y : z } print "" }'; }
slack() { [ $1 = S ] && echo SLACK=14 || echo SLACK=0; }
proof() { e=$1; shift; printf '%s | bench %s | calls, prove ms, bytes, verify ms, verifier calls, peak MB: ' "$e" "$*"
  for i in 1 2 3; do $PIN /usr/bin/time -f ' %M' env $(slack $1) $e $B/bench "$@" 2>&1 | tr '\n' ' ' | sed -E 's/.* calls ([0-9]+) \(.*prove ([0-9.]+) ms, ([0-9]+) B, verify ([0-9.]+) ms, verifier calls ([0-9]+).* ([0-9]+)[0-9]{3} $/\1 \2 \3 \4 \5 \6\n/'; done | med; }
merge() { printf '%s | bench %s 2 2 auto wide 128 | merging ms per payment, final proof bytes, with one more wrap: ' "$1" $2
  for i in 1 2 3; do $PIN env $1 $(slack $2) $B/bench $2 2 2 auto wide 128 | awk '/^aggregate/ { a = $5 } /block of 128/ { a = a " " $11 } END { print a }'; done | med; }
for p in ${*:-proofs-S proofs-L step merges-S merges-L}; do case $p in
  proofs-*) for e in WALKS=2 QUORUM=1 QUORUM=2 $C630:1 $C630:2 $C453:2 HYPERTREE=11 HYPERTREE=12; do proof $e ${p#*-} 2 2 auto; done;;
  # one circuit in the largest shape below the step (1,983 calls) and in the smallest above it; then four inputs and outputs
  step) proof "QUORUM=2 SLACK=199" S 2 2 auto; proof "QUORUM=2 SLACK=215" S 2 2 auto; proof QUORUM=2 S 4 4 auto;;
  merges-*) for e in WALKS=2 QUORUM=1 QUORUM=2 HYPERTREE=12; do merge $e ${p#*-}; done;;
esac; done
