#!/bin/sh
# Builds bin/ledger. Needs clang, and AVX-512 with VBMI, GFNI, VPCLMULQDQ and AES-NI.
cd "$(dirname "$0")" && mkdir -p bin || exit 1
clang++ -std=c++17 -O2 -march=native -w -I../../shared/aes-signer/suite-c -c link.cpp -o bin/link.o &&
clang++ -std=c++17 -O2 -march=native -I../../short-proofs/lean-payment-proof/lib main.cpp bin/link.o -o bin/ledger
