# A build against its own copy

For the figure `12-null` in [this note](../../../../README.md) on fast constant-time P-384 and P-521, `race.c` alternately times a function in two copies of one shared object ([interleaved timing](../../../../writeup/12-search-measure.md#interleaved-timing)) and places a probe for an active SMT sibling thread before and after each pair of timings. The commands below time key generation on P-384 in the [C implementation](../../../../code/small/C.md), using the backend mulx and its [routine](../../../../code/small/MACHINE.md#routines) for $[k]G$, which works in general registers. `run.sh` launches the processes sequentially, giving each fresh copies. It needs x86-64 Linux with ADX and AVX2, and a core whose sibling thread has work that comes and goes. The figures depend on that work.

    make -C ../../../../bench aws-lc.so && sh ../../../../bench/tuning/build.sh built
    sh run.sh ../../../../bench/build/tuning/key-mulx_routines__built-p384.so public_key 2 200 10000 > raw.txt      # core, processes, pairs in each
    python3 summary.py raw.txt "Ice Lake (Xeon 8375C)" "P-384 key generation, mulx with its routine" > ../../data/12-null.json
