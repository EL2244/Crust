#!/bin/bash
# extract.sh : the extractor on corrupted batches, in work/. Run run.sh first. Times go to standard error.
# found = the agreement bound A of each level, slack = j (../../../short-proofs/folded-tower-openings/level_bits.out).
cd "$(dirname "$0")/work" || { echo "run run.sh first" >&2; exit 1; }; B=../bin; ulimit -s 65536
[ -x $B/extract ] && [ -x $B/check ] || { echo "run build.sh first" >&2; exit 1; }
found=1433259,158165,19919,2515
run() { echo "== $1"; shift; env $1 $B/extract batch.kf full corrupt "${@:2}"; echo "the verifier on this batch: $($B/check batch.kf verifier corrupt)"; }
run "errors up to the bound" X= 7175 1025,270,77,19 $found
run "twice the slack at the first level, more at the second" X= 7175 2052,2048,0,0 1440000,158165,19919,2515
run "erasures only" X= 0 0,0,0,0 $found
run "one error too many" EXTRA=1 0 1025,270,77,19 $found
run "mixing weights known to the attacker" KNOWN=1 0 1025,270,77,19 $found
run "the same error, fresh weights" KNOWN=2 0 1025,270,77,19 $found
run "direct sums for syndromes and roots" X= 7175 1025,270,77,19 $found direct
run "direct sums, twice the slack" X= 7175 2052,2048,0,0 1440000,158165,19919,2515 direct
