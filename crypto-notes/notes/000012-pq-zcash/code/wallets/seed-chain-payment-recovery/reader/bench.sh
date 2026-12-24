#!/bin/bash
# bench.sh LANES ARCH : times bench.c with 16, 8 or 4 hash lanes; ARCH is the matching -march value
set -e; [ $# = 2 ] || { echo "usage: bench.sh LANES ARCH" >&2; exit 2; }; cd "$(dirname "$0")"; t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
grep -qF 'vector_size(64)' hash.h && grep -qF 'i+=16)' lists.c && grep -qF 'l<16;l++)if(y' lists.c || { echo "the number of lanes is not where it is edited" >&2; exit 1; }
sed "s/vector_size(64)/vector_size($((4*$1)))/" hash.h > "$t/hash.h"; sed "s/i+=16)/i+=$1)/g; s/l<16;l++)if(y/l<$1;l++)if(y/" lists.c > "$t/lists.c"; cp bench.c "$t"
clang -O3 -w -I. -march="$2" -mprefer-vector-width=512 "$t/bench.c" -o "$t/bench" -lm; "$t/bench"
