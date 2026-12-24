#!/bin/bash
# writes NAME.out beside each program
set -e
cd "$(dirname "$0")"
(cd ../../shared/stream-proof && gcc -O2 -shared -fPIC kernels.c -o kernels.so)
python3 tuned_costs.py > tuned_costs.out
python3 general_entry.py > general_entry.out
python3 ram_row.py > ram_row.out
(cd toy; python3 completeness.py '[((1,5,2,4,4),1,0,.2),((1,6,3,4,4),1,0,.1),((2,4,4,8,4),1,0,.1),((1,5,2,4,4),0,1,.1),((1,5,3,4,4),1,1,.1)]') > toy/completeness.out
(cd toy; python3 cheats.py '((1,6,4,4,4),1,0)' 100 dev:naive,end,gam,dev; python3 cheats.py '((1,5,3,4,4),1,1)' 30 val,cell,cell:tape) > toy/cheats.out
