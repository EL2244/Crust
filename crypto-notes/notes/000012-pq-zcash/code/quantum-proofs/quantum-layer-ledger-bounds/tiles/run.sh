#!/bin/sh
# Builds the checker; prints the simulation, the verdict counts per mutant, the totals of the exhaustive runs and the trace comparison.
rustc --edition 2021 -O listing.rs -o listing || exit 1
./listing real 300
echo "mutant, reorganisation depth/kept depth, verdict: configurations"
./listing mut 10 ${J:-2} 2>/dev/null | awk '{v=/DOUBLE/?"double spend":!/inv=\[\]/?"invariant fails":/stuck=no/?"safe, live":"safe, pauses"; c[$1" "$12" "v]++} END{for(k in c) print k": "c[k]}' | LC_ALL=C sort
for m in "full 7" "fullscale 8" "chain 8"; do echo "exhaustive, $m epochs"; ./listing $m ${J:-2} 2>/dev/null | python3 summary.py; done
for s in 0 1 2 3 4 5 6 7 8 9 10 11; do
  [ "$(./listing trace $s)" = "$(python3 listing_trace.py $s)" ] && echo "trace $s equal" || { echo "trace $s differs"; bad=1; }
done
rm -f listing; exit ${bad:-0}
