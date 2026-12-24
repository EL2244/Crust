#!/bin/sh
# funds model, intact and with mutants: sh funds.sh > funds.out
set -e
cd "$(dirname "$0")"
python3 funds.py 1000
for m in jobfin jobnofin noopen openflag openother nolam nohead nokp dvchk dvpw dvtag dvct dvlb fpshort ordered creditnoopen rcmnolam etanopost; do python3 funds.py 120 $m; done
for m in noa ancdep; do python3 funds.py 800 $m; done
for m in "" sealnoz sealnodg sealnosalt; do echo "ancestors [$m]"; python3 ancestors.py $m; done
python3 values.py
