#!/bin/bash
# writes NAME.out beside each program
set -e
cd "$(dirname "$0")"
(cd ../../shared/stream-proof && gcc -O2 -shared -fPIC kernels.c -o kernels.so)
python3 crossovers.py > crossovers.out
python3 proof_length.py > proof_length.out
(cd toy; python3 completeness.py) > toy/completeness.out
(cd toy; for i in 0 1 2 3; do python3 stream_queries.py $i; done) > toy/stream_queries.out
(cd toy; for i in 0 1; do python3 nested_proofs.py $i; done) > toy/nested_proofs.out
(cd toy; python3 micro_states.py 1 16 1000 4; python3 micro_states.py 2 32 500 4) > toy/micro_states.out
(cd toy; python3 cheats.py '(1,6,4,4,4,4)' 1000) > toy/cheats.out
(cd toy; python3 single_checks.py) > toy/single_checks.out
(cd toy; python3 forged_records.py) > toy/forged_records.out
(cd toy; gcc -O2 shear_loss.c -o shear_loss && ./shear_loss 3 8 16 8 200000) > toy/shear_loss.out
(cd toy; gcc -O2 hash_miss.c -o hash_miss -lm && ./hash_miss) > toy/hash_miss.out
(cd toy; python3 find_step.py) > toy/find_step.out
(cd checks; python3 oracle_removal.py) > checks/oracle_removal.out
