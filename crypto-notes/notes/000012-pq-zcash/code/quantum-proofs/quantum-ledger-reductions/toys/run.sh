#!/bin/bash
# writes NAME.out beside each script
set -eo pipefail
cd "$(dirname "$0")"
r(){ n=$1; shift; python3 $n.py "$@" | sed -E 's/np\.(float|int)64\(([^()]*)\)/\2/g; s/np\.(True|False)_/\1/g' >> $n.out; }
rm -f ./*.out
r commutator
r forks 4 A
r forks 5 A plain
r forks 1 B
r forks 2 B
r forks 3 B plain
r forks 6 A
r forks 7 B
r forks 8 B plain
r read 4 4 40
r read 5 5 3
r cover 1 12
r cut_amplify
r entry
r amplify_tries
r main_term_once
r key_finders
r key_decider
