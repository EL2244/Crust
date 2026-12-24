#!/bin/bash
# counts.sh > counts.out: the size of the family, and what became of the prime norms up to the hit, the hit included.
set -eo pipefail; cd "$(dirname "$0")"; n=$(./family 5 25 | wc -l); echo "family: $n"
echo "rejected on s: $(grep -c '^s ' cat3_k5.out)"; echo "passed to step 4: $(grep -cE '^(c|HIT) ' cat3_k5.out)"
