#!/bin/sh
# run.sh DIR: nine processes on the performance cores (DIR/wide-N.txt; warm and cold) and three on the efficiency cores (DIR/narrow-N.txt; warm),
# for which copies of speed keep the other cores busy.  small_rows.py reads the files.
B=${OUT:-$(dirname "$0")/build} failed=0
mkdir -p "$1" && n=$($B/speed | cut -d' ' -f1) || exit 1
run() {
    $B/speed "$@" $B/aws-lc.so $B/small.so:auto $B/small.so:noroutines $B/small.so:nopairs $B/small.so:portable || failed=1
}
for i in 1 2 3 4 5 6 7 8 9; do run -r 4 -k W$n >"$1/wide-$i.txt"; done
busy=
for i in $(seq 2 "$(getconf _NPROCESSORS_ONLN)"); do $B/speed -z & busy="$busy $!"; done
for i in 1 2 3; do run -s warm -r 8 -k N$n >"$1/narrow-$i.txt"; done
kill $busy
exit $failed
