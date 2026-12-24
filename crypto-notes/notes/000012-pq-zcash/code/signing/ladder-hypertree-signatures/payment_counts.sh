#!/bin/sh
# Circuit and verifier counts of a two-in, two-out payment for two walks and the quorum, coded and uncoded hypertree circuits, at both tree depths (S small, L large). Proof lengths depend on random challenges and are rounded to the nearest KB, so a run can differ by 1 KB.
B=${BIN:-../../shared/blake3-proof/target/release}
[ -x "$B/bench" ] || { echo "build $B/bench first" >&2; exit 1; }
run() { echo "$*"; o=$(env "PATH=$B" "$@" 2>/dev/null) || exit 1; printf '%s\n' "$o" | sed -E 's/ (prove|verify) [0-9.]+ ms,//g; s/(validator hashes [0-9]+).*/\1/' | awk '{ for (i = 2; i <= NF; i++) if ($i == "B," && $(i - 1) > 9999) { $i = "KB,"; $(i - 1) = int(($(i - 1) + 500) / 1000) } print }'; }
for s in "" QUORUM=1 QUORUM=2 CODED=4,11,0,0,4,75,8,0/2,10,5,5,5,5,5,5,5,5,5,5:1 CODED=4,11,0,0,4,75,8,0/2,10,5,5,5,5,5,5,5,5,5,5:2 CODED=4,7,0,0,4,86,10,0/2,12,8,8,8,8,8,7:2 HYPERTREE=11 HYPERTREE=12
do run $s SLACK=14 bench S 2 2 auto; run $s bench L 2 2 auto; done
