#!/bin/bash
# printed.sh PROGRAM PART STAGE. PART: c, rust (a party), phase, batch (the coordinator), caller (the tests of the calling program). STAGE: build; reference, tests against a second implementation;
# other, tables and procedures against the other printed language; binary and sanitizer, the tape of kit/calls against the proved binary; procedures, single procedures against Python integers and a stock library.
. "$(dirname "$0")/common.sh"; C="gcc -O2 -w -fPIC"; T=gen; G=$M/gen/$part; [ -d $G ] || { T=gen-$part; G=$M/$T; }
replay() { ulimit -S -t 400; $P $H/replay.py $1 $(bash $K/calls/short.sh) | sed -u 's/.*DIFFERENT$/FAIL &/'; }
changed() { local x; if quorum; then for x in 2of6-gaps@honest 2of6-gaps@phases 3of4-w4@plays keygen-3of4 reshare-3of9-2of7; do MOST=40 $P $H/diffmut.py c traces/$x.bin 3 1 py || return; done
  else for x in 3of5-keygen 3of7-reshare; do $P $H/diffmut.py c traces/$x.bin 1 1 py || return; done; fi; }
stage() { CORE=c/core.so $P $H/stage.py c $1 s $2 both; }
case $part.$3 in
*.build) bash $K/calls/build.sh $([ $part = rust ] && echo rust || echo c) $G play;;
c.reference) fresh; cp $M/gen/c/* c/c; $C -shared -Ic/c $H/lib.c -o c/lib.so && replay c && changed;;
rust.reference) fresh; rm c-rust; cp -r $M/gen/rust c; bash $H/variants.sh c rust && replay c-rust;;
phase.reference) fresh; $C -shared -I$M/gen-phase $M/caller/core.c -o c/core.so && stage ready 10 && stage $F/ready:5,2,7,3,7 10 && WILD=1 stage $F/ready:5,2,7,3,7 10 && NOPAIR=1 stage $F/ready:5,2,7,3,7 8;;
batch.reference) fresh; $C -I$M/gen-batch -c $M/caller/batchcoord.c -o c/batchcoord.o && $C -O1 -fopenmp -shared -Ic/c $M/caller/coord.c c/core.o c/batchcoord.o -o c/coord.so &&
  $P $H/ledger.py c 1000 && STEP=1 $P $H/judge.py c table sets cells;;
caller.reference) $P $K/caller/checks.py $M w 8000 asan;;
rust.other) cd w || exit; $P $K/calls/tables.py $M/gen/c/prog.c $G/src/lib.rs $M/gen/c/prog.c || exit; bash $K/build.sh c d rust-checked; ulimit -S -t 100; $P $K/calls/answers.py d/rust-checked $F/calls/procedures;;
*.other) $P $K/calls/tables.py $G/prog.c $M/gen/rust/src/lib.rs $M/gen/c/prog.c && gcc -O1 -w -I$G $K/drv/procs.c -o procs && ulimit -S -t 100 && $P $K/calls/answers.py ./procs $F/calls/procedures;;
caller.sanitizer) bash $K/calls/build.sh c $G checked -fsanitize=address && ./checked -e $F/calls/$T.{lines,tape};;
*.sanitizer) ulimit -S -t 2400; gcc -O1 -w -fsanitize=address -I$G $K/drv/procs.c -o procs && $P $K/calls/answers.py ./procs $F/calls/procedures && bash $K/calls/build.sh c $G checked -fsanitize=address && ./checked -e $F/calls/$T.{lines,tape};;
*.binary) ./play -e $F/calls/$T.{lines,tape};;
phase.procedures) $P $H/edge/own.py ./procs -;;
batch.procedures) $P $H/edge/own.py - ./procs;;
*.procedures) b=$([ $part = c ] && echo gcc-O1 || echo rust-checked); cd w || exit; [ -e d/$b ] || bash $K/build.sh c d $b
  $P $K/kem.py 100 d/$b && $P $H/edge/units.py c d/$b && { [ $part = rust ] || ! quorum || $P $H/edge/folds.py c small; };;
*) exit 2;;
esac
