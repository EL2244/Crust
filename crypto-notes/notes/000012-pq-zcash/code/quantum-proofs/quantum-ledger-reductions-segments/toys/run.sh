#!/bin/bash
# writes NAME.out beside each script
set -eo pipefail
cd "$(dirname "$0")"
r(){ n=$1; shift; python3 $n.py "$@" | sed -E 's/np\.(float|int)64\(([^()]*)\)/\2/g; s/np\.(True|False)_/\1/g' >> $n.out; }
rm -f ./*.out
r pins_price
r clock_forks 0 6 2 c
r clock_forks 0 26 4
r clock_forks 0 8 4 wide
r clock_detector
r clock_detector sharp
r clock_circuit
r clock_min_form
r layers_identity
r layers_commutator
r layers_table
r random_function
r random_function_layer
r wide_absence
