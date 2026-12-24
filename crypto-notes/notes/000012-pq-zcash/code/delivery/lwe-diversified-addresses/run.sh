#!/bin/sh
# run.sh gaussian | plain | eight | search | sampler
cd "$(dirname "$0")" || exit 1; mkdir -p bin; C=../../shared/cell-prototype/delivery/c; G="gcc -O3 -march=native -fopenmp -fno-strict-aliasing -w"
case $1 in
gaussian) $G failure_gaussian.c -o bin/failure_gaussian -lm || exit 1
  for x in "L34 65537 3 4 23.00182 11 14 4 2" "L35 65537 3 5 23.00182 11 14 4 3" "L24 65537 2 4 29.00144 10 14 4 2" "L25 65537 2 5 29.00144 10 14 3 1" "L24a 32257 2 4 19.00220 11 13 4 1"
  do set -- $x; printf '%s ' $1; shift; bin/failure_gaussian $* || exit 1; done;;
plain) $G failure_plain.c -o bin/failure_plain -lm || exit 1
  for x in "L34 65537 3 4 23.00182 11 14 4 2" "L35 65537 3 5 23.00182 11 14 4 3"
  do set -- $x; printf '%s ' $1; shift; bin/failure_plain $* || exit 1; done;;
eight) $G failure_eight_sample.c -o bin/failure_eight_sample -lm || exit 1
  for x in "2048 1024 16" "1024 1024 32" "2048 2048 16"; do bin/failure_eight_sample $x 196 1280.216 7169 || exit 1; done;;
search) $G failure_gaussian.c -o bin/failure_gaussian -lm || exit 1
  python3 search.py > bin/search.txt || exit 1
  while read -r name rest; do if [ "$name" = "#" ]; then echo "$rest"; else printf 'full bound, %s ' $name; bin/failure_gaussian $rest || exit 1; fi; done < bin/search.txt;;
sampler) for x in "23 400 1024" "23 400 1280" "29 504 1024" "14 230 32256 discrete 170"; do python3 $C/table.py $x 2>&1 > /dev/null || exit 1; done;;
esac
