#!/bin/bash
# builds and runs every option; counts on stdout, times on stderr
cd "$(dirname "$0")"; mkdir -p build; A=../../../shared/aes-signer
b(){ g++ -std=c++17 -O2 -march=native -w -I. $3 $1 -o build/$2 -lcrypto || exit 1; echo "# $2 $3"; }
s="3328 7 8 15 5 10 6 107 5 0"; f="1024 6 8 20 5 0 9 98 5 0"; hs="3072 7 16 17 6 10 2 113 7 0"; hf="1536 6 16 20 6 0 1 110 7 0"; export Q=100
b sealed.cpp sealed -DSEAL=1; build/sealed 4 12 $s; build/sealed 4 13 $f; build/sealed 5 14 $hs; build/sealed 5 15 $hf
b tag.cpp tag -DSEAL=1; build/tag 16 $hs; build/tag 17 $hf
b $A/sets.cpp sha256 -DSUITE=3; F=1 build/sha256 1 $s; F=2 build/sha256 1 $f
b rank.cpp rank; for t in "4 12 $s" "4 13 $f" "5 14 $hs" "5 15 $hf" "6 16 $hs" "6 17 $hf"; do build/rank $t | tail -1; done
