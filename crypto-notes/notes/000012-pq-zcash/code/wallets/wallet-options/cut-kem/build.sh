#!/bin/sh
# Builds both programs and writes failure_bound.out, shared_trial.out and shared_trial_times.out.
set -e
cd "$(dirname "$0")"
grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //' > shared_trial_times.out
for m in 8 64; do for c in 0 1; do
  gcc -O3 -mavx2 -DCUT=$c -DM=$m shared_trial.c -o shared_trial
  ./shared_trial
done; done > shared_trial.out 2>> shared_trial_times.out
gcc -O3 -fopenmp failure_bound.c -o failure_bound -lm
{
./failure_bound 4 512 16
./failure_bound 3 512 8
# controls: shorter ciphertexts at rank 4
./failure_bound 4 256 16
./failure_bound 4 512 16 2 256
./failure_bound 4 512 8
} > failure_bound.out
