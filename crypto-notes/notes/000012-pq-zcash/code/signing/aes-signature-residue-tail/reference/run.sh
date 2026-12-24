#!/bin/bash
# all formats: writes the three outputs and build/vector-FMT.json
set -e; cd "$(dirname "$0")"
while read a; do set -- $a; Q=200 build/sign_verify $a build/vector-$2.json; done < formats.txt > sign_verify.out
while read a; do build/reject_rank neg $a; done < formats.txt > reject.out
while read a; do build/reject_rank rank $a; done < formats.txt > rank.out
