#!/bin/sh
# Writes every .out file of this folder; JOBS sets the number of parallel processes.
set -e; cd "$(dirname "$0")"
python3 class_links.py > class_links.out
for a in "- 3" "- 40" "- 0" "keys 3" "oldall 3" "tryown 3" "nocls 3" "kdcls 3" "statnk,statr 3" "statnk 3" "statr 3" "at0all 3" "dedupe 3" "sweep 3"; do printf '[%s] ' "$a"; python3 traces.py 0 0 $a; done > traces.out
python3 closed_forms.py 0 560 - 3 > closed_forms.out
for r in none full0 full2 host job again; do python3 order_law.py 1 200 - 3 - $r; done > order_law.out
python3 search.py > search.out
