#!/bin/bash
# seeded.sh: runs the seeded scripts, after a build, and compares what they print with seeded.txt, which gives after "  # " the reason why a change passes.
set -eo pipefail; cd "$(dirname "$0")"/../../..; export PATH=$PWD/.lake/build/bin:$PATH; a=NistP/GoSmall/Asm; out=.lake/seeded.txt
lake build planesx pairsx stagex lanex svex triox triorx sixx > /dev/null
for c in "sh $a/seeded_dump.sh ../go" "python3 $a/seeded.py 30" "python3 $a/seeded_trios.py 100" "python3 $a/seeded_trios.py 100 words" "python3 $a/seeded_scan.py"; do echo "== ${c#* $a/}"; $c; done > $out
diff <(sed 's/  # .*//' $a/seeded.txt) $out
