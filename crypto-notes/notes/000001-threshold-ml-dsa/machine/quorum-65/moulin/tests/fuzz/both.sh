#!/bin/bash
# both.sh PRINT BINARY READY OUT SECONDS: records calls of the coordinator and runs both.c on them. PRINT: a folder of ../build.sh, BINARY: one of ../../binary/Makefile.
set -e; H=$(dirname "$(realpath "$0")"); M=$H/../..; A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64); O=$4; mkdir $O; cp -r $1/c $1/lib.so $1/inplace $O; S='-O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=all'
gcc -O2 -w -fPIC -I$M/caller -I${PRINTS:=$M}/gen-batch -c $H/trace.c -o $O/batchcoord.o; gcc -O2 -w -fPIC -shared -I$O/c $M/caller/coord.c $1/core.o $O/batchcoord.o -o $O/coord.so
gcc $S -c $PRINTS/gen-phase/prog.c -o $O/r.o & gcc $S -c $PRINTS/gen-batch/prog.c -o $O/l.o; wait
gcc $S -DWORK="$(awk '$1 == "entry" {printf "%s,", $4}' $M/binary/gen-phase/$A/image.spec $M/binary/gen-batch/$A/image.spec)" $H/both.c $O/r.o $O/l.o $2/phase.o $2/batch.o -o $O/both
TRACE=$O/r python3 $H/../stage.py $1 $3 y 20 c > /dev/null; TRC=$O/l TRL=$O/l.log python3 $H/../large.py $O $O/coord.so 5 1 2 > /dev/null || :; ! grep PREMISE $O/l.log
for k in r rw c cw; do $O/both $k $O/$([ ${k:0:1} = r ] && echo r || echo l) 9 1 $(($5 / 4)) > $O/$k.txt; cat $O/$k.txt; done
cat $O/{r,rw,c,cw}.txt | awk '$1 == "bent" {b += $2; d += $5} $2 == "calls" {c += $3; d += $7 + $9} END {print c, "calls,", b, "changed,", d, "differ"; exit d > 0}'
