#!/bin/bash
# writes NAME.out beside each script
set -eo pipefail
cd "$(dirname "$0")"
r(){ n=$1; shift; python3 $n.py "$@" | sed -E 's/np\.(float|int)64\(([^()]*)\)/\2/g; s/np\.(True|False)_/\1/g' >> $n.out; }
rm -f ./*.out
r energy_cover 1
r energy_epoch 1
r energy_join
r cut_shares
r tags_game
r tags_provers
r tags_reader
r device_leaf
r device_gating
