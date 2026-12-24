#!/bin/bash
# twice.sh PRINT OUT: a fault that skips the verdict in accuse, witness and show lets out zeros only (FAULT=1); without the second tests, keys and notes leave (FAULT=2, control)
set -e; H=$(cd "$(dirname "$0")" && pwd); mkdir -p $2; cp -r $1/c $2/
sed -i -E -e '1i #include <stdlib.h>\n#define FAULT(n) (atoi(getenv("FAULT")) >= n)' -e '/ p_j_(accuse|witness|show)\(.*\{$/,/^\}/{s/if \(y == 1/if ((y == 1 || FAULT(1))/;s/ct_sel32\(c,/ct_sel32(c | FAULT(2),/;s/p_j_notes\(io, /p_j_notes(io, FAULT(2) | /}' $2/c/prog.c
[ $(grep -c 'FAULT([12])' $2/c/prog.c) = 6 ]; gcc -O2 -w -fPIC -shared -I$2/c $H/lib.c -o $2/lib.so
# safe: heard.py fails under the faults, and the lines below judge the log
for n in 0 1 2; do echo "fault $n: $(FAULT=$n python3 $H/heard.py $2 300 | grep 'random calls\|all replies' | tr '\n' ';')"; done | tee $2/log
grep -q '^fault 0.* 0 differ' $2/log; grep -q '^fault 1.*[0-9] differ, 0 of' $2/log; ! grep -q '^fault 1.* 0 differ' $2/log || exit 1; grep -q '^fault 2: FAIL.*differ, [1-9]' $2/log
