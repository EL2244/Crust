#!/bin/bash
# Regenerates every .out file but kernels_time.out, which price.py reads.
set -e; cd "$(dirname "$0")"; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
for s in instance instance_decimal block_size counts one_address mix_toy mix_bounds coarse_digit packing price relation_cost; do python3 $s.py > $s.out; done
for r in q27; do for k in 1 8; do (python3 toy.py $r,$k 4000 250; python3 toy.py $r,$k m 60) > toy_${r}_${k}x$((2048/k)).out; done; done
(for w in s2 s4 s2b s8; do python3 toy.py $w 8000 1500; python3 toy.py $w m 500; done; python3 toy.py tiny 8000 500) > toy_small.out
(for w in s2 s2b s4; do python3 toy_event.py $w 3000; done; for w in q27,1 q27,8; do python3 toy_event.py $w 300; done) > toy_event.out
(python3 toy_mutants.py dith; python3 toy_mutants.py inner a 400000; python3 toy_mutants.py bot q27 1 a 16000; python3 toy_mutants.py bot q27 8 a 12000; python3 toy_mutants.py uni 1 20000) > toy_mutants.out
