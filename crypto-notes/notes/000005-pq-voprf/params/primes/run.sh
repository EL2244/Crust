#!/bin/bash
# run.sh CAT LIST [workers start step]: the fixed rule.  Stages: curves:B1:B2:minimum log2(l) found to go on.
# Prints the prime norms in the order of the list, up to the first hit.
case $1 in 1) L=128; B=3; P=416;; 3) L=205; B=6; P=668;; *) echo "CAT is 1 or 3" >&2; exit 2;; esac
set -o pipefail
./search "$2" $L $B $P 24 ${3:-$(nproc)} ${4:-0} ${5:-1} 10:300:30000:-1 30:2000:200000:$((L-170)) 100:11000:1100000:$((L-100)) 300:50000:5000000:0 |
  sort -k2,2n | awk '!hit && $1 != "END"; $1 == "HIT" {hit = 1}'
