#!/bin/sh
# timings.sh [dir [s12|s24|r12|r24|nostub ..]]: builds and times the prototypes on one core. All proofs in a batch are distinct.
cd "$(dirname "$0")"; o=${1:-times}; [ $# -gt 0 ] && shift; mkdir -p $o; o=$(cd "$o" && pwd); [ $# -gt 0 ] || set s12 s24 r12 r24 nostub
grep -m1 'model name' /proc/cpuinfo
state() { $1/node p $2 $1/w 5 $1/b; $1/node v $2 $1/b; }
row() { $1/node p $2 $1/w $((1 << $2)) 5 $1/b; $1/node v $2 $1/b; }
for v; do d=$o/$v; echo "== $v"; case $v in
  s12) sh build.sh $d -DGAPN || exit 1; $d/wallets 1152 1 $d/w; state $d 10; state $d 8; echo "one submission in nine spoiled:"; SUB=1152 SPOIL=9 $d/node p 10 $d/w 5;;
  s24) sh build.sh $d -DGAPN -DSR=24 -DHR=24 -DTQ=14 -DAR=4 -DDEP=6 -DSZ=4096 -DNL=9 -DG4=19 || exit 1; $d/wallets 1024 1 $d/w; state $d 10;;
  nostub) sh build.sh $d -DGAPN -DMR=1 || exit 1; $d/wallets 1024 1 $d/w; state $d 10
    d=$o/nostub24; sh build.sh $d -DGAPN -DMR=1 -DSR=24 -DHR=24 -DTQ=14 -DAR=4 -DDEP=6 -DSZ=4096 -DNL=9 -DG4=19 || exit 1; $d/wallets 1024 1 $d/w; state $d 10;;
  r12) sh row/build.sh $d || exit 1; $d/wallets 4096 1 $d/w; $d/node d $d/w 1024; row $d 10; row $d 8; row $d 12; echo "one submission in nine spoiled:"; SPOIL=9 $d/node p 10 $d/w 1152 5;;
  r24) sh row/build.sh $d -DHR=24 || exit 1; $d/wallets 1024 1 $d/w; $d/node d $d/w 1024; row $d 10;;
  esac; rm -f "$d/w" "$d"/b.*; done
