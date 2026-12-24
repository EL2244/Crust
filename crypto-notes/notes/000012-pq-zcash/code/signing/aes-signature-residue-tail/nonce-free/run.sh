#!/bin/bash
# writes tests.out, walk.out and payment_rows.out (verify.py needs pycryptodome); times on stderr
# the shared test program also tries other nonces; this suite has none, so that empty line is dropped
cd "$(dirname "$0")" || exit 1
A="1 864 5 8 27 6 0 0 135 5 1"; B="1 1472 6 8 23 6 0 0 138 5 1"; C="1 4352 8 8 17 6 0 0 136 5 1"; G="2 928 5 16 29 7 0 0 145 7 1"; H="2 1536 6 16 24 7 0 0 144 7 1"; I="2 4608 8 16 18 7 0 0 144 7 1"
build/test vec > build/vectors.json && build/test_walk vec > build/vectors-walk.json && build/test rel > build/relation.json || exit 1
{ python3 verify.py build/vectors.json build/relation.json; for q in 0 1; do build/test neg $q; done; for q in 0 1 2; do build/test rank $q | tail -1; done
  F=70 build/sets $B; F=72 build/sets $G; F=73 build/sets $H; F=74 build/sets $I; build/hidden_outer; } | grep -v 'other nonces' > tests.out
{ F=75 build/sets_walk $A; F=76 build/sets_walk $B; F=77 build/sets_walk $C; F=78 build/sets_walk $G; F=79 build/sets_walk $H; F=80 build/sets_walk $I
  python3 verify.py build/vectors-walk.json; build/test_walk neg 0; } | grep -v 'other nonces' > walk.out
python3 payment_rows.py build/vectors.json > payment_rows.out
