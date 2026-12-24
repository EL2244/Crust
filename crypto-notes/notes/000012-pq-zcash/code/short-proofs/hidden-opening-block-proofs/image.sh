#!/bin/sh
# Writes image.out: builds the program that lists set W's constraints for Check and Tie (K = 256), and runs image.py on its file.
cd "$(dirname "$0")" || exit 1; T=../../quantum-proofs/quantum-ledger-reductions-set/toy-build; tmp=$(mktemp -d) || exit 1
F="-O1 -w -fno-strict-aliasing -DROUTE=1 -DC_WD=59 -DC_OM=60 -DC_LK=1 -DC_KR=1 -DC_MM=1679 -DC_TQ=62 -I$T/records -I$T/payment -I../../shared/flat-oracles"
gcc $F -mpclmul -mavx2 -c $T/records/words.c -o "$tmp"/words.o && g++ -std=gnu++17 -fpermissive $F $T/records/program.cpp "$tmp"/words.o -o "$tmp"/program &&
  "$tmp"/program 21 "$tmp"/file > /dev/null && python3 image.py "$tmp"/file > image.out
status=$?; rm -r "$tmp"; exit $status
