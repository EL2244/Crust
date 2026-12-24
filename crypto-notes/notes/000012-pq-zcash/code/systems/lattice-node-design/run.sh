#!/bin/bash
# run.sh [DIR [PROGRAM...]]: runs the programs built in DIR (default: build beside this script) and writes PROGRAM.out beside this script: verdicts, counts and bytes.
# cut_times drops what changes from run to run: times, the setup line, and the top limb of a co-payer's padded value, which joint prints.
S=$(cd "$(dirname "$0")" && pwd); B=${1:-$S/build}; shift; cd "$B" || exit 1; ulimit -s 65536; export FIXED_SEED=1; set -o pipefail; status=0
[ -x ./end_to_end ] || { echo "run build.sh first" >&2; exit 1; }
cut_times(){ sed -E '/^setup/d; s/, z top limb .*//; s/; roots .* ms$//; / ms$/d; s/ +n +[0-9]+ .* ms +([0-9]+ B)$/: \1/'; }
each(){ ./${1}_mock 2>&1 >/dev/null | while read a; do ./$1 $a; done; } # every attack on the node, then with the checks that stop it deleted
for p in ${@:-end_to_end end_to_end_gaps end_to_end_stock end_to_end_stamp options mutation attacks_mock attacks attacks_gaps attacks_stamp joint refusals unlink_controls delivery device_costs fuzz}; do case $p in
  end_to_end_stamp) ./$p 1 3600 0 2080;;
  end_to_end*) ./$p 1 3600 1 2080;;
  options) MODEC=1 REBOT=1 RESLIM=1 ./end_to_end_gaps 1 3600 0 2080; BYBK=1 NOSLIM=1 ./end_to_end 1 3600 0 2080;;
  mutation) ./$p 1 300 0;;
  attacks_mock) ./$p 2>/dev/null;;
  attacks*) each $p;;
  joint) ./$p 1 3; for n in $(seq 0 19); do a=$(./$p -1 $n); echo "$a"; ./$p -1 $n ${a%%|*}; done;;
  refusals) ./$p 160 1 3600;;
  unlink_controls) ./$p; ./$p 26; ./$p 27; ./$p -1 1;;
  delivery) for r in 2 1 0; do ./$p $r 1 300; done;;
  device_costs) for r in 2 1 0; do ./$p $r; done;;
  fuzz) ./$p a 0 0; ./$p m 7000 1; ./$p w 160 1; for r in 2 1 0; do echo "delivery row $r, real signatures: $(DK=$r SIG=1 ./$p a 0 0 | tail -1)"; done; DK=1 ./$p a 0 0 | sed -n 's/^payable */payable, under ML-KEM          /p'; PM=2 ./$p m 300 1; PM=2 ./$p w 8 1;;
esac | cut_times > $S/$p.out || { echo "$p failed" >&2; status=1; }; done; exit $status
