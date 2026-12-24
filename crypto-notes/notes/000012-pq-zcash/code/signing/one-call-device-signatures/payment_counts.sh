#!/bin/sh
# Circuit and verifier counts of a two-in, two-out payment with one to four checks of this signature, one or two of the ladder hypertree, or two walks, at both tree depths (S small, L large).
# Times are filtered out here and measured by payment_times.sh. Proof lengths depend on random challenges and are rounded to the nearest kB, so a run can differ by 1 kB.
B=${BIN:-../../shared/blake3-proof/target/release}
run() { echo "$*"; o=$(env "PATH=$B" "$@" 2>/dev/null) || exit 1; printf '%s\n' "$o" | sed -E 's/ (prove|verify) [0-9.]+ ms,//g; s/(validator hashes [0-9]+).*/\1/' | awk '{ for (i = 2; i <= NF; i++) if ($i == "B," && $(i - 1) > 9999) { $i = "KB,"; $(i - 1) = int(($(i - 1) + 500) / 1000) } print }'; }
C=CODED=4,11,0,0,4,75,8,0/2,10,5,5,5,5,5,5,5,5,5,5   # 630 calls
D=CODED=4,7,0,0,4,86,10,0/2,12,8,8,8,8,8,7            # 453 calls
for s in ONE_CALL=23:1 ONE_CALL=23:2 "ONE_CALL=23:3 ROWS=51" "ONE_CALL=23:4 ROWS=51" $C:1 $C:2 $D:1 ""
do run $s SLACK=14 bench S 2 2 auto; run $s bench L 2 2 auto; done
