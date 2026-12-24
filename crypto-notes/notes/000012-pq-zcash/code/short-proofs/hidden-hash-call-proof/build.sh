#!/bin/sh
# Needs AVX-512 with GFNI, VAES and VPCLMULQDQ, and SHA-NI.
set -e; cd "$(dirname "$0")"; O=${O:-.}
CC="clang -O3 -march=native -fno-integrated-as -w"
$CC main.c -o "$O/prove" -lm
$CC commitment/test.c -o "$O/test-commitment" -lm
$CC layer/test.c -o "$O/test-layer" -lm
