#!/bin/sh
# formats.sh IMAGE RECORDS TABLE WORK [slots ...] : one seal in each format, checked by the verifier, by the second verifier and, if SEALCHECK names it, by Lean's.
# Lists fall a little short of the format, so that spare slots are used, and alternate between the two kinds of tail.
here=$(cd "$(dirname "$0")" && pwd); image=$1; records=$2; table=$3; work=$4; shift 4
[ -x $work/seal ] || { echo "build $work/seal first" >&2; exit 1; }
kind=list
for n in ${@:-16 32 64 128 256 384 512 640 768 1024 1280 1536 2048 2560 3072 4096 5120 6144 8192}; do
  d=$work/$n; mkdir -p $d; g=$((n - n / 16)); python3 $here/../circuit/pack.py $image $records $d $g $table || exit 1
  $work/seal admit $image $d/$kind $d/records $d/witness > /dev/null || exit 1; rm "$d/records"
  $work/seal prove $image $d/$kind $d/witness $d/seal > $d/log || exit 1; rm "$d/witness"
  python3 - $d/seal $d/bad <<'E'
import sys
b = bytearray(open(sys.argv[1], 'rb').read()); b[20000] ^= 1; open(sys.argv[2], 'wb').write(b)
E
  ( echo "slots $n groups $g $kind bytes $(wc -c < $d/seal):" $($work/seal verify $image $d/$kind $d/seal) "| second:" $(python3 $here/../second-verifier/verify.py -t $image $d/$kind $d/seal) \
      "| altered:" $($work/seal verify $image $d/$kind $d/bad) $(python3 $here/../second-verifier/verify.py $image $d/$kind $d/bad | cut -d: -f1) \
      ${SEALCHECK:+"| Lean:" $(ulimit -s unlimited; $SEALCHECK seal $image $d/$kind $d/seal $d/bad 2> /dev/null | cut -d' ' -f2)} > $d/out ) &
  [ $kind = list ] && kind=list-marked || kind=list
done
wait
for d in $(ls $work | grep -x '[0-9]*' | sort -n); do cat $work/$d/out; done
