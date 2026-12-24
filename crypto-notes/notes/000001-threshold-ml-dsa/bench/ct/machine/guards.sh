#!/bin/bash
# guards.sh BUILD: the binaries have no floating point, landing pads at their entries and the marks IBT and BTI alone, and the recorded calls,
# whose commits succeed, run under landing pads and a shadow stack (checked at each branch; BTI enforced on AArch64). BUILD is the folder of build.sh. RUN names an emulator.
set -e -o pipefail; H=$(dirname "$(realpath "$0")"); M=$H/../../../machine; T=$H/../../../../../tools/ct; B=$(realpath "$1"); O=$B/guards; mkdir -p $O
if [ $(uname -m) = aarch64 ]; then A=a64 pads=-mbranch-protection=standard how="step real"; else A=x64 pads=-fcf-protection how=step; fi
inner='^m_|_image$'; make -s -C $T/landing OUT=$O; ulimit -S -s 1000000
count() { local r; r=$("${@:2}") || { e=$?; echo "$r" | grep -v ^ok; return $e; }; echo "COUNT $1: ${r##*$'\n'}"; }
for f in $M/*/moulin/binary/gen*/$A/image.s; do o=$O/$(echo ${f#$M/} | tr / -).o; as -o $o $f; count "float, ${f#$M/}" python3 $T/float/float.py $o --data $inner; done
count read python3 $T/landing/landing.py read $O/*.s.o --only '^(?!.*_image$)' --marks 'IBT BTI'
CC="cc $pads" bash $H/build.sh $O link
for m in $how; do run=${RUN:-}; [ $m = real ] || run=
  count $m python3 $T/landing/landing.py $m $(for p in $B/calls/*; do echo $O/0/${p##*/}.so:$p; done) --build $O --data $inner --first --workers ${JOBS:-4} --run "$run"; done
