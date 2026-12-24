#!/bin/sh
# Writes top.out, search.out and chain.out. JOBS=n runs n searches at once.
cd "$(dirname "$0")" && g++ -O2 -w keel.cpp -o keel && python3 top.py > top.out || exit 1
tmp=$(mktemp -d) || exit 1; export tmp; trap 'rm -r "$tmp"' EXIT
run(){ cat -n | xargs -P "${JOBS:-1}" -L 1 sh -c 'CHAIN=$1 python3 search.py $2 $3 $4 > "$tmp/$(printf %02d $0)"' && cat "$tmp"/* && rm "$tmp"/* || exit 1; }
run > search.out <<E
- W 80 1.28,1.92,3.81
- W 912 11.14,16.7,33.4
- W 16 .8,3.81
- W 128 1.28,3.81
- W 384 5.44
- W 512 5.44
- W 640 11.14
- W 768 11.14
- W 1024 11.14
- W 2048 22.3
- W 4096 44.6
- W 8192 89.1
E
run > chain.out <<E
0 W 80 3.81
0 W 912 11.14
1 W 80 3.81
1 W 912 11.14
2 W 80 3.81
2 W 912 11.14
E
