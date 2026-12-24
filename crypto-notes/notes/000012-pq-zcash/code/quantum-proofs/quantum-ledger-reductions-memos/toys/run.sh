#!/bin/bash
# writes NAME.out beside each script
set -eo pipefail
cd "$(dirname "$0")"
r(){ n=$1; shift; python3 $n.py "$@" | sed -E 's/np\.(float|int)64\(([^()]*)\)/\2/g; s/np\.(True|False)_/\1/g' >> $n.out; }
rm -f ./*.out
r tag_compile
r tag_compile_twice
r tag_sponge_counts
