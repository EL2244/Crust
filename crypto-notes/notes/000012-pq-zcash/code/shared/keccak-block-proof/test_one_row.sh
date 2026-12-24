#!/bin/bash
# test_one_row.sh : protocol R on random tables, at every entry of the level lists. Sizes go to stdout and times to stderr. JOBS=n runs n entries at once.
cd "$(dirname "$0")" || exit; mkdir -p build; set -o pipefail; bad=0
g++ -std=gnu++17 -O3 -march=native -fno-strict-aliasing -w -I../../systems/logged-design/chain/seal test_one_row.cpp one_row_prover.cpp one_row_verifier.cpp -o build/test_one_row -lpthread || exit 1
for x in "72411 16 0.21 3000" "72411 192 2.57 1000" "32866 33 0.8 1000"; do build/test_one_row $x || bad=1; done
awk '$1 != "#" && !($1 == 132) {print $2, $3, $4}' ../../short-proofs/flat-block-proof/shapes.txt | xargs -P "${JOBS:-1}" -L 1 build/test_one_row | sort -k2,2nr -k4,4n -k6,6n && exit $bad
