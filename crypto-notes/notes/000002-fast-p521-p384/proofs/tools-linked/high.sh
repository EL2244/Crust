#!/bin/bash
# high.sh NAME SEED STATES CALLS: Go's assembly routines and the lines of the shared assembly with the memory at other addresses
cd "$(dirname "$0")"; . ./bases.sh; [ $(uname -m) = aarch64 ] && u=neon l=sa v=1 || u=ifma l=sx v=0; export n=$1 seed=$2 N=$3 C=$4 u l v
for d in $n-high $n-$l-high; do mkdir -p out/$d; { head -5 out/$n/cpu.txt; sha256sum hw; } > out/$d/cpu.txt; done
for b in $BASES; do echo $b; done | xargs -P 8 -I@ sh -c 'export BASE=@; o=out/$n-high; H="./hw $u.S $u.map"
  part() { f=$1; shift; { echo ==; $*; } > $f.@; }
  part $o/each $H each $N $seed 0 1 -- ./$u.bin; part $o/whole $H whole $C $seed -- ./$u.bin; part $o/native $H native $C 9$seed -- ./$u.bin; part out/$n-$l-high/each ./hw lines$v $l.map each $((N / 10)) $seed 0 1 -- ./$l.bin'
for f in $n-high/each $n-high/whole $n-high/native $n-$l-high/each; do cat out/$f.[0-9a-f]* > out/$f.txt; rm out/$f.[0-9a-f]*; done; python3 table.py out/$n-high out/$n-$l-high
