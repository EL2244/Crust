#!/bin/bash
# The three errors of the staggered test (Theorem 5 of its page) for the staggered layers of all shapes.
# staggered_layers.py lists the layers. In staggered.out, eps1, g1 and g2 are the bits of the sample and of the
# two projections before grinding, "need" is 132.1 (or 128.1) less the layer's grinding, and the last lines name the shapes.
# The layers that pass go to ../terminal/staggered_table.h, where the loader looks them up.
set -eo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
g++ -O2 -std=c++17 -fopenmp ../../projected-quotient-staggered/certificate.cpp -o "$tmp/certificate"
python3 staggered_layers.py > "$tmp/layers"
{ "$tmp/certificate" < "$tmp/layers" | sort -n; python3 staggered_layers.py names; } > staggered.out
{ echo "// written by bounds/staggered.sh: n, k, L, a, t, kappa D, D, and the bits that Theorem 5 gives the sample and the projections"
  awk 'NR == FNR {ok[$1] = ok[$1] || $12 == "OK"; next} ok[$1] {$1 = ""; gsub(/ /, ", "); print "{" substr($0, 3) "},"}' staggered.out "$tmp/layers"
} > ../terminal/staggered_table.h
