#!/bin/bash
# small.sh DIR : the whole tie on small shapes, with Protocol S: a window, an epoch, a join, and faults
K=$(cd "$(dirname "$0")"; pwd); S=$K/hash/shapes.txt; T="python3 $K/steps/tie.py"; mkdir -p $1; cd "$1" || exit
$T release-small r small epoch-small | grep -E '^(circuit|one)' | sort -u
window() { mkdir -p $1; SURPLUS=5 $K/bin/window $S small $1 0.06 0.1 $2 > /dev/null 2>&1; }
window w; JOIN=1 $T prove small r/small w 2> /dev/null; $K/bin/wallet $S small r/small w 20 2> /dev/null
printf 'reading only Words: '; WORDS_ONLY=1 $K/bin/wallet $S small r/small w 2> /dev/null
JOIN=1 $T prove epoch-small r/epoch-small e 50000 2> /dev/null; $K/bin/epoch-tie check epoch-small r/epoch-small e 20 2> /dev/null
SWAP=1 $T join r j small:w epoch-small:e 2> /dev/null
bad() { printf '%s: ' "$1"; { $T prove small r/small f 2>&1 > /dev/null && $K/bin/wallet $S small r/small f; } 2> /dev/null | grep -E 'refused|accepted'; }
FAULT=omit window f; bad 'a bundle left out'
FAULT=path window f; bad 'a false path to the cap'
FAULT=overlap-run window f; bad 'rows of Tags that do not overlap'
window f; LINKFAULT=1 bad 'a false hint'
window f; LINKFAULT=2 bad 'a link on another row'
window f; SFAULT=1 bad 'a false value of a circuit table, which U takes on trust'
