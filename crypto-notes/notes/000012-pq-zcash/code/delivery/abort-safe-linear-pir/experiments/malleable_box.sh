#!/bin/sh
# the protocol (mode 0), broken rules (modes 1, 2, 3), few alarms (mode 4)
cd "$(dirname "$0")" || exit 1; clang -O3 -march=native -w malleable_box.c -o malleable_box -lm || exit 1
o=$({ echo "c 7 2 1 1 2 0 6"; for c in 6 2 12; do for s in "a 5 2 1 1 1" "a 7 2 1 1 1" "a 11 2 1 1 1" "a 31 2 1 1 1" "a 5 3 1 1 1" "a 5 4 1 1 1" "a 5 3 1 2 1" "a 5 2 2 1 1" "a 7 2 1 2 1" "c 5 2 1 1 2" "c 5 1 2 1 2" "c 3 2 1 1 3" "c 3 2 2 1 2"; do echo "$s 0 $c"; done; done
for s in "a 7 2 1 1 1 1 7" "a 11 2 1 1 1 1 11" "c 3 2 1 1 2 1 9" "c 5 2 1 1 2 1 25" "a 7 2 1 1 1 2 49" "a 11 2 1 1 1 2 40" "c 3 2 1 1 2 2 81"; do echo "$s"; done
for s in "a 5 2 1 1 1" "a 31 2 1 1 1" "c 7 2 1 1 2"; do echo "$s 3 2"; done
for s in ".25 4" ".0625 16" ".0156 64"; do echo "a 31 2 1 1 1 4 2 $s"; echo "c 5 2 1 1 2 4 2 $s"; done; } | xargs -L 1 ./malleable_box) || exit 1
echo "$o" | LC_ALL=C sort -k13,13n -k1
