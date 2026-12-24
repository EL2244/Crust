#!/bin/sh
# Prints discharge.out. Arguments: log2 of the columns, vectors z, nibbles a cell, slots of 2^14 nibbles, runs.
gcc -O3 -march=native -DINOUT discharge.c -o inout && gcc -O3 -march=native create.c -o create || exit 1
echo "full seal, out opening:"; ./inout 9 1 4 61 7
echo "full seal, in opening:"; ./inout 9 1 5 139 7
echo "small seal, out opening:"; ./inout 9 1 4 20 7
echo "small seal, in opening:"; ./inout 9 1 5 22 7
echo "creating a name:"; ./create || exit 1
echo "tampered proofs (63 accepts):"; ./inout 9 1 5 22 1 t | tail -7
