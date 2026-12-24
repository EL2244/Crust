#!/bin/sh
# run.sh [thread counts] : builds the validator, checks its hashes against Python, and writes the .out files
set -e; cd "$(dirname "$0")"; T=$(mktemp -d); trap 'rm -r "$T"' EXIT
gcc -O3 -march=native -fopenmp -w -I../../../shared/binary-kernels validator.c -o "$T/validator"
python3 - > "$T/want" <<'E'
import blake3, hashlib, struct
data = lambda l: struct.pack("<37Q", *range(l, l + 37))
a = hashlib.blake2b(data(5), digest_size=32, person=struct.pack("<Q", 9)).digest()
b = blake3.blake3(data(13), key=struct.pack("<8I", *range(9, 17))).digest()
print("blake2b %016x blake3 %016x" % (struct.unpack("<Q", a[:8]) + struct.unpack("<Q", b[:8])))
E
"$T/validator" | cmp - "$T/want"
for t in ${*:-4 16}; do for e in 2080 2976; do echo "cells of $((e + 192)) bytes, $t threads"; OMP_NUM_THREADS=$t "$T/validator" 21 27 $e; done; done > validator.out
python3 index.py > index.out
