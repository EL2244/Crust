#!/bin/bash
# test_opening.sh : the encoder, and the openings with folded rows on random tables at every entry. Sizes go to stdout and times to stderr. JOBS=n runs n entries at once.
cd "$(dirname "$0")" || exit; mkdir -p build; set -o pipefail; bad=0
F="-std=gnu++20 -O3 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -pthread -Wno-ignored-attributes -I. -I../../systems/logged-design/chain/seal"
g++ $F test_code.cpp -o build/test_code & g++ $F test_opening.cpp lists.cpp -o build/test_opening && wait $! || exit 1
[ "$(build/test_code)" = "$(python3 -c 'import hashlib; print(hashlib.blake2b(bytes(range(128)), person=b"pq-block-G-calls").hexdigest()[:64])')" ] && echo "a call agrees with hashlib" || { echo "A CALL DIFFERS"; bad=1; }
for x in "32 5 9 3" "44 71 1000 20" "88 432 60000 12" "64 140800 600000 50" "128 281600 1000000 50"; do build/test_code $x || bad=1; done
for x in "base-16 0" "base-16 13" "w-16 0" "w-32 50" "cube-16 0" "mult-16 0" "mult-16 7"; do build/test_opening $x 1000 || bad=1; done
for x in "w-80 355" "w-256 566" "w-128-long 283" "mult-128 549" "mult-128 1" "cube-128 547" "base-256 1097"; do build/test_opening $x 100 || bad=1; done
awk '$1 != "#" {print $1}' entries.txt | xargs -P "${JOBS:-1}" -L 1 bash -c 'set -o pipefail; build/test_opening $0 | paste -s' | sort -V && exit $bad
