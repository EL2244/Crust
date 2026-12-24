# the failure bound at the chosen widths (first line), at neighbouring bit widths, and with key-shaped errors (last line)
cd "$(dirname "$0")" || exit; set -o pipefail; mkdir -p bin; gcc -O3 -march=x86-64-v3 -fopenmp failure.c -o bin/failure -lm || exit 1; V=34494482432
for a in "16 $V 12 11 5" "16 $V 12 11 4" "16 $V 12 12 4" "16 $V 11 11 5" "16 $V 12 11 6" "16 $V 13 11 5" "16 $V 12 11 5 2147483648"; do bin/failure $a || exit 1; done | tee failure.out
