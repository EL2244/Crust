#!/bin/bash
# kernel.sh ROWS ifma|avx2|neon|sx1|sa1 JOBS [spoil]: Lean's kernel has to accept every row, and with spoil to refuse every row with one bit changed
set -eo pipefail; cd "$(dirname "$0")"; rm -rf Rows; n=$(python3 kernel.py $1 $2 $(($3 * 4)) $4)
if ls Rows/*.lean | xargs -P $3 -I@ sh -c 'lake env lean @ > @.out 2>&1' && ! grep -q . Rows/*.out; then echo "KERNEL $n: $([ -z "$4" ] && echo accepted || echo refused with one bit changed)"
else echo "KERNEL $n: FAULT"; cat Rows/*.out | head -c 600; exit 1; fi
