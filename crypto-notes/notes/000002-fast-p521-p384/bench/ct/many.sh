#!/bin/bash
# many.sh OUT CPUS ROUNDS SWITCH BUILD:BACKEND CURVE OP: a long series of the finer test, ROUNDS processes on each CPU, with 0 to 70 further stores between the copy of the input
# and the call (sample -z), and then stale.py; prints a row of results/stale.csv.  SWITCH (none, SSBD, hook), BUILD:BACKEND, BUILD and OPTIONS as in narrow.sh; SECONDS_EACH (8),
# LINKS (8), FIXED (the number of an input that is the same in all records, from 0).  within.py reads the files OUT/*.npz.
here=$(cd "$(dirname "$0")" && pwd); b=$(cd "${BUILD:-$here/build}" && pwd); out=$1; cpus=$2; n=$(($3 * $(tr , '\n' <<< "$cpus" | wc -l)))
case $4 in SSBD) o=-b ;; hook) o=-h ;; *) o= ;; esac
case $5 in go:*) a=${5#go:} s=$b/@/ctgo ;; *) a=$b/@/${5/:/.so:} s=$b/sample ;; esac
name=$out/$(basename "$b").$5.$6.$7${FIXED:+-fixed$FIXED}.$4; mkdir -p "$name.cache"
taskset -c "$cpus" python3 "$here/follow.py" "$name.cache" "$a" $6 $7 --sample "$s" --only sample --records 256 --processes $n --seconds "${SECONDS_EACH:-8}" \
    --cpus "$cpus" --no-smt --times "$name.npy" --halves "$name.npz" --links "${LINKS:-8}" ${FIXED:+--fixed $FIXED} "--options=-p -z 71 $o $OPTIONS" > "$name.txt"
python3 "$here/stale.py" "$name.cache"/*.table "$name.npy" >> "$out/stale.txt"
python3 "$here/rows.py" stale head=no "$name.txt"
