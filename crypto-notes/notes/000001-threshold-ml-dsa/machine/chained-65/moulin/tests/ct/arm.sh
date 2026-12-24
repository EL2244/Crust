#!/bin/bash
# arm.sh IMG SCEN WORK: the binary for AArch64 on an Arm processor. Traces on other secrets, upper halves of factors on the secrets of another run,
# what a call leaves behind, and five planted leaks that these tests must show.
H=$(dirname "$(realpath "$0")"); C=$H/../../../../kit/ct; I=$(realpath "$1"); S=$(realpath "$2"); mkdir -p "$3"; cd "$3" || exit 2; ulimit -S -s 1000000; bad=0
sed 's/moulin_/prog_/g' $I/image.s > image.s; sed 's/moulin_/prog_/g; s/MOULIN_/PROG_/g' $I/moulin.h > prog.h
gcc -O2 "-DENTRIES=$(awk '$1 == "entry" {printf "X(%s) ", $2}' $I/image.spec)" -I. -c $C/adapt.c $C/event.c && gcc -O2 -I$H -c $C/runner.c || exit 1
link() { gcc -static -no-pie runner.o event.o adapt.o $1 -o $2 || exit 1; }
traced() { CT_HALVES=$2 python3 -B $C/arm.py image.s $1.s $3 && link $1.s run.$1 || exit 1; }
link image.s run.plain; traced trace; traced halves 1; traced product 1 product; for p in branch division shift register; do traced $p '' $p; done
row() { echo "a64 $1 $2 $3"; [ "${3%% *}" = $4 ] || bad=1; }
for s in $S/*.sc; do n=$(basename $s .sc)
  row $n trace "$(./run.trace $s trace | tail -1)" same; row $n halves "$(NOSIDE=1 VARY=3 ./run.halves $s trace | tail -1)" same
  ./run.plain $s residue 2 > left && k=$(grep -v ': clean, stack used' left | wc -l) || k=cut; row $n residue "$k of $(wc -l < left) calls leave a trace of a secret" 0
done
for p in branch division shift product; do
  k=$(for s in $S/*.sc; do NOSIDE=1 VARY=3 ./run.$p $s trace | tail -1; done | grep -c LEAK); echo "a64 planted $p: shown in $k scenarios"; [ $k != 0 ] || bad=1
done
k=$(for s in $S/*.sc; do NOSIDE=1 EACH=4 ./run.register $s residue 1; done | grep -c 'v8 .*left behind'); echo "a64 planted register: shown in $k calls"; [ $k != 0 ] || bad=1
exit $bad
