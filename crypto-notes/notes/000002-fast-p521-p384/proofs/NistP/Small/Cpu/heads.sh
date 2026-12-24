#!/bin/bash
# heads.sh: the curves for Vec384 and Vec521.  Needs smallr on the path.  Not trusted.
cd "$(dirname "$0")" || exit 1; for x in mulx384:2 ifma521:4099; do smallr vec-x86.ll arch ${x%:*} ../../../../code/small/c 5 ${x#*:} > head-${x%:*}.txt; done
