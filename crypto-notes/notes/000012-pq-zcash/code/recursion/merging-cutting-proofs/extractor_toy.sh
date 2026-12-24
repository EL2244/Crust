#!/bin/sh
# 40,000 runs over ten seeds and nine parameter sets, then three controls that must show violations.
set -e
cd "$(dirname "$0")"
g++ -O2 -w -o extractor_toy extractor_toy.cpp
printf '%s\n' "11 0 0 0 0 1 0 6000" "12 .3 0 0 0 1 0 5000" "13 0 .5 0 0 1 0 5000" "14 0 0 .5 .3 1 0 4000" "15 .3 .4 .7 .2 .5 .2 3000" "16 0 .9 .8 0 1 0 2500" "17 .3 .4 .7 .2 .5 .2 3000" "18 .6 .6 .2 .8 1 .5 4000" "19 .9 0 0 0 1 0 5000" "20 .2 .9 .75 0 1 .1 2500" | xargs -L 1 ./extractor_toy
for c in 1 2 3; do printf 'control %s: ' $c; CTL=$c ./extractor_toy 18 .6 .6 .2 .8 1 .5 400; done
