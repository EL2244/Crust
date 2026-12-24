#!/bin/bash
# times.sh DIR [shape..] : a warm proof of each input, on the cores that OMP_NUM_THREADS allows, and 50 warm checks on one core
. "$(dirname "$0")/common.sh"
for s in $(shapes "$@"); do image $s
 a=$(date +%s.%N); $T p $img $prog proof.$s input.0 list > /dev/null || exit 1; b=$(date +%s.%N)
 WARM=1 $T p $img $prog proof.$s $(pairs) > log.$s || exit 1; c=$(date +%s.%N)
 p=$(grep '^input' log.$s | grep -v cold | sed 's/.*core-s \([0-9.]*\).*/\1/' | sort -n | awk '{t[NR] = $1; s += $1} END {printf "mean %.1f core-s, median %.1f (%.1f to %.1f)", s / NR, t[int((NR + 1) / 2)], t[1], t[NR]}')
 e=$(echo "$a $b $c" | awk '{printf "%.2f", ($3 - $2 - ($2 - $1)) / n}' n=$(pairs | wc -l))
 v=$($T v $img $pin list proof.$s.0 50) || exit 1
 v=$(echo "$v" | sed 's/.*FD \([0-9.]*\) ms.*format) \([0-9.]*\), warm mean \([0-9.]*\) min \([0-9.]*\)/\1 \2 \3 \4/' | awk '{printf "mean %.1f ms, least %.1f, cold %.2f s", $3, $4, ($1 + $2) / 1000}')
 echo "$s, ${OMP_NUM_THREADS:-all} cores: prove $p, mean elapsed with the prover's own check $e s; check $v"
done
