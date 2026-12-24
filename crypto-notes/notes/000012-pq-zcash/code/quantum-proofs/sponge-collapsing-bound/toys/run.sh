#!/bin/bash
# writes NAME.out beside each script
set -eo pipefail
cd "$(dirname "$0")"
r(){ n=$1; shift; python3 $n.py "$@" | sed -E 's/np\.(float|int)64\(([^()]*)\)/\2/g; s/np\.(True|False)_/\1/g' >> $n.out; }
rm -f ./*.out
r cells
r layer_blocks 1 30
r layer_blocks 2 30
r layer_blocks 3 30
r layer_blocks 4 30
r layer_blocks 5 30
r layer_counts 1 3400
r layer_counts 2 3400
r layer_counts 3 3400
r layer_counts 4 3400
r layer_counts 5 3400
r layer_counts 6 3400
r wide_layers 1 60 4
r wide_layers 2 60 4
r wide_layers 3 60 4
r wide_layers 4 60 4
r wide_layers 5 25 5
r wide_layers 6 25 5
r wide_layers 7 25 5
r wide_layers 8 25 5
r wide_layers 9 5 6 1
r wide_layers 10 5 6 2
r wide_layers 11 5 6 1
r wide_gap 1 120
r wide_gap 2 120
r wide_gap 3 120
r key_patch
r key_records
r records 5 2
r records 6 2
r records 7 2
r records 8 2
r paths
r gap_chain 1 2 3
r gap_chain 1 1 3
r gap_chain 2 1 3
