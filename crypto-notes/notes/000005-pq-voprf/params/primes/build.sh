#!/bin/bash
# Needs gcc and GMP.
gcc -O3 search.c -o search -lgmp -lm && gcc -O3 family.c -o family -lm && gcc -O3 cofactor.c -o cofactor -lgmp -lm
