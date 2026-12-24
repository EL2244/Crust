# sourced by the build scripts: compiles proof-node into $O and sets the flags
N=$S/proof-node; mkdir -p $O
A="-O3 -march=native -fopenmp -fno-strict-aliasing -w -DFORM=2 -DNW=6 -DFB0=1 -I$N/batch -I$N/common -I$C"
for f in $N/batch/*.c $N/common/blake3_batch.c; do o=$O/$(basename $f .c).o
  [ $o -nt $f ] || gcc $A -mprefer-vector-width=512 -c $f -o $o & done; wait
P="g++ $A -std=c++17 -fpermissive"
