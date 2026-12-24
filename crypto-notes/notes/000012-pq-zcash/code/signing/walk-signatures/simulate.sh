#!/bin/sh
# Builds the two simulators in the directory given (default: this one) and runs them.
S=$(dirname "$0"); B=${1:-$S}
for p in layer_sim many_keys_sim; do g++ -O2 -o "$B/$p" "$S/$p.cpp" || exit 1; done
layer() { o=$("$B/layer_sim" "$@") || exit 1; printf '%s\n' "$o" | head -1; }
for q in 4096 8192 16384 32768 65536; do layer 4 256 256 $q 300 1 92:1; done
layer 4 256 256 4096 300 1 71:1
layer 4 512 256 4096 300 1 5:1 32:2
layer 4 256 4096 4096 300 1 60:1
layer 4 512 4096 4096 300 1 4:1 25:2
"$B/many_keys_sim" 91 4096 16 1 || exit 1
"$B/many_keys_sim" 91 8192 14 1
