#!/bin/bash
# left.sh MOULIN BUILD OUT: the demo and callertest.py on the calling program of left.c. Each name in its log must stand in tests/left.txt, the list of what may be in memory at a call out. BUILD: that of binary/Makefile.
set -e; K=$(dirname "$(realpath "$0")"); M=$1; B=$(realpath $2); mkdir $3; O=$(realpath $3); I=$M/binary/gen/$([ $(uname -m) = aarch64 ] && echo a64 || echo x64); cp $B/coord $O; mkdir $O/log
sed 's/ moulin_j_/ left_j_/' $B/names/prog.h > $O/prog.h; awk '$1 == "entry" {printf "WRAP(%s, moulin_%s)\n", $2, $2}' $I/image.spec > $O/entries.h
gcc -std=gnu99 -O1 -w -DLOG="\"$O/log\"" -I$O -I$M/caller -idirafter $I $K/left.c $M/caller/system.c $B/{glue,image,checks,tests}.o -DZEROS=$(python3 -c "import hashlib; print(*hashlib.sha3_512(bytes(576)).digest(), sep=',')") -Wl,--wrap=unlink,--wrap=write,--wrap=getrandom -o $O/moulin
demo() { MOULIN_UNLOCKED=1 COORD_WAIT=30000 MOULIN_CLOCK=/dev/zero MOULIN_OUTSIDE=/dev/$1 bash $M/caller/demo.sh $O $O/$1 &> /dev/null; }
demo urandom; demo zero; ! demo null || exit 1
mkdir $O/short; cp $(find $O/zero -name 1.text | head -n 1) $O/short; ! (ulimit -f 2; MOULIN_UNLOCKED=1 $O/moulin make $O/short 1 0 2> /dev/null) || exit 1      # a file that cannot be written whole
python3 $M/tests/callertest.py $O $O/test > $O/cases
ls $O/log | sort | grep ' .* ' > $O/seen; new=$(comm -23 $O/seen <(sort $M/tests/left.txt)); echo "$(ls $O/log | wc -l) kinds of calls out, $(wc -l < $O/seen) with secrets in memory${new:+; not in the list: $new}"; [ -z "$new" ]
