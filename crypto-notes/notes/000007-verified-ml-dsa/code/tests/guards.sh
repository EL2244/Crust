#!/bin/bash
# guards.sh WORK: no floating point and, on x86-64, no conditional move from memory (one exception below) in binaries, C and shell; all three under control-flow protection (tools/ct). RUN names an emulator.
set -e; cd "$(dirname "$0")/../shell"; kit=../../../../tools/ct; W=$(realpath -m "${1:?}")/guards; rm -rf "$W"; tables='mldsa_image|m_keccak_rc'
if [ $(uname -m) = aarch64 ]; then A=a64 pads=-mbranch-protection=standard; else A=x64 pads=-fcf-protection; fi
land() { python3 $kit/landing/landing.py --build $W --data $tables "$@" > $W/log || { e=$?; cat $W/log; return $e; }; echo "$1: $(head -n 1 $W/log)"; }
make -s -C $kit/landing OUT=$W
for k in gcc:$A gcc:c clang:c; do c=${k%:*} d=$W/${k/:/-}; echo $k
  make -s CODE=${k#*:} OUT=$d CC="$c $pads"; $c -O2 $pads -I. -o $d/entries ../tests/entries.c $d/libmldsa.a
  python3 $kit/float/float.py $d/entries --data $tables
  [ $A = a64 ] || python3 $kit/cmov/cmov.py $d/entries --data $tables --accept <([ $c = gcc ] || echo '^sign$')      # clang picks the entry by the flags of the call
  land step --program -- $d/entries
  [ $A = x64 ] || land real --run "${RUN:-}" --program -- $d/entries
done
land read $W/gcc-$A/code*.o --only 'mldsa_(?!image)' --marks 'IBT SHSTK BTI'
