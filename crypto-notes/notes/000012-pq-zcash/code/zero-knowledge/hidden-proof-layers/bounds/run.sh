#!/bin/bash
# run.sh : layer table, list-test bits and tag levels of every shape; least round error and reruns of every shape; pooling parameters of three samples, ranges over the untagged shapes
export LC_ALL=C
set -eo pipefail; cd "$(dirname "$0")"; S=$(ls -v ../shapes/*.txt)
python3 shape_table.py $S > shape_table.out
python3 ../../../shared/terminal-layers/list_test_bits.py < shape_table.out > list_test_bits.out
python3 tag_levels.py $S > tag_levels.out
for f in $S; do echo "$(basename $f .txt): $(python3 round_errors.py $f | tail -1)"; done > round_errors.out
python3 reruns.py $S > reruns.out
{ python3 pooling.py; echo "untagged shapes | $(python3 pooling.py ../../../short-proofs/recursive-backend-block-proof/shapes/*.txt | tail -1)"; } > pooling.out
python3 security_bits.py > security_bits.out
# the staggered last layers, by Theorem 5 of projected-quotient-staggered. Those that pass go to the loader's table
X=$(mktemp); trap 'rm -f "$X" "$X.rows"' EXIT; g++ -O2 -std=c++17 ../../../short-proofs/projected-quotient-staggered/certificate.cpp -o "$X"
python3 staggered_rows.py $(ls -v ../shapes/four-*.txt) > "$X.rows"; "$X" < "$X.rows" > staggered.out
{ echo "// written by bounds/run.sh: n, k, L, a, t, kappa D, D, and the bits that Theorem 5 gives the sample and the projections"
  awk 'NR == FNR {ok[$1] = / OK /; next} ok[$1] {$1 = ""; gsub(/ /, ", "); print "{" substr($0, 3) "},"}' staggered.out "$X.rows"; } > ../terminal/staggered_table.h
