#!/bin/bash
# spy.sh OUT [GEN IMG [T F B N]]: the demo of the calling program on the binary for this processor, with tests at each entry, callback and return; OF=checks: at those of the binary that makes the tests of the calling program
set -eu; A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64); T=$(dirname "$(realpath "$0")"); mkdir -p "$1"; O=$(realpath "$1"); G=$(realpath ${2:-$T/../../gen}); I=$(realpath ${3:-$T/../gen/$A}); shift $(($# < 3 ? $# : 3))
X=${OF:-moulin}; J=$I; [ $X = moulin ] || I=$(realpath $T/../gen-caller/$A)
awk '$1 == "entry" {print "WRAP " $2}' $I/image.spec > $O/names.inc; awk '$1 == "entry" {printf "{\"%s\", %s, %s},\n", $2, $3, $4}' $I/image.spec > $O/spec.inc
sed s/moulin_/${X}_/g $T/spy.S > $O/spy.S; gcc -c -I$O $O/spy.S -o $O/spyS.o
gcc -O2 -w -mgeneral-regs-only -fno-stack-protector -c -I$O -Dmoulin_image=${X}_image -DSTK=$(awk '$1 == "stack" {print $2}' $I/image.spec) -DIMG=$(stat -c %s $I/image.bin) $T/spy.c -o $O/spy.o
make -s -C $T/.. OUT=$O GEN=$G IMG=$J SPY="$O/spyS.o $O/spy.o" WRAP="$(awk -v x=$X '$1 == "entry" {printf "-Wl,--wrap=%s_%s ", x, $2}' $I/image.spec)" $O/moulin $O/coord
: > $O/spy.log; SPY_IMG=$I/image.bin SPY_LOG=$O/spy.log MOULIN_UNLOCKED=1 bash $T/../../caller/demo.sh $O $O/demo.$$ "$@"
for t in {1..60}; do [ $(grep -c ' ENTRY ' $O/spy.log) = $(grep -c ' LEFT ' $O/spy.log) ] && break; sleep 1; done      # the coordinator does not wait for the last calls of free
echo "calls $(grep -c ' ENTRY bad=0' $O/spy.log), returns $(grep -c ' RET bad=0' $O/spy.log), commits and replies $(grep -c ' CB k=. bad=0' $O/spy.log), failed tests $(grep -c 'bad=[1-9]\|BAD' $O/spy.log), wide registers with secrets $(grep -c WIDE $O/spy.log), deepest callback $(awk '$2 == "REVEALS" {sub(/.*=/, "", $4); if ($4 + 0 > m) m = $4} END {print m}' $O/spy.log)"
! grep -q 'bad=[1-9]\|BAD' $O/spy.log
