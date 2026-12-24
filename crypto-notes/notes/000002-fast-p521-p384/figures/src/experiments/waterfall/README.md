# Timings for the waterfall figure of appendix E

The waterfall figure in [appendix E](../../../../writeup/E-results.md#by-step) of [this note](../../../../README.md) on fast P-384 and P-521 splits the speedup of the [C implementation](../../../../code/small/C.md) over AWS-LC into steps: first the step to its backend mulx, which, like AWS-LC, uses 64-bit word products, and then the step to ifma. This folder holds the programs behind that figure and behind the [comparison with s2n-bignum](../../../../writeup/09-field-scalar.md#comparison-with-s2n-bignum). They need x86-64 Linux with BMI2, ADX, AVX2 and FMA, and `make aws-lc.so` in [bench](../../../../bench).

    make
    taskset -c 2,3 ./waterfall 60 > results/ice-lake-1.csv        # 60 seconds; moves to the core that is not shared
    python3 counts.py > results/counts.csv
    python3 ../../E-waterfall.py table > results/steps.txt        # the steps of the figure

`waterfall.c` compares our results with AWS-LC's and then times, within one process:

| rows | what |
|---|---|
| aws384, aws521 | AWS-LC's ECDH and [k]G with their scalar multiplications (`core`); s2n-bignum's field multiplications and point operations; the mixed addition in C that [k]G runs (`madd_c`; `madd` is the s2n-bignum mixed addition, which AWS-LC does not call) |
| mulx384, mulx521 | ECDH and key generation in mulx with [its routines](../../../../code/small/MACHINE.md#routines) (`FASTP_MULX` and `FASTP_TUNED`, which detection gives on Cascade Lake), and the scalar multiplications alone (`core`, [ours.c](ours.c)); [k]G on P-521 has no routine there and runs the comb as a program |
| ifma384, ifma521 | the same calls as detected, on a core with IFMA |
| our384, our521 | field multiplications called from C through entry points that save six registers ([fields.S](fields.S)). On P-384 these are the multiplications that the routines call, and on P-521 they are the handlers of the interpreter, which form their sums in vector registers. The routines for [k]P run the same methods, but mostly in line or in separate pieces of code, so these rows are only proxies for them |
| control | a loop of 60,000 cycles |

The files of timings have the columns name, samples, lower quartile, median and upper quartile, in core cycles. Rows `mul` and `sqr` time one dependent chain, rows `mul2` and `sqr2` time two independent chains, and rows `mul8` and `sqr8` time eight independent operations. In our521 the two chains, or the eight operations, share one call, since there a multiplication ends inside the next one.

The stack, which holds the scratch memory of both sides, is shifted at random. A probe, a quick timed test of the core's state, detects whether the core is shared. On a busy host, `ALONE=x` in the environment fixes the probe's value for an unshared core; on Ice Lake (Xeon 8375C) this value is 0.98, and on Cascade Lake (Xeon 8259CL) it is 1.42.

[counts.csv](results/counts.csv) records where each count comes from. The counts for AWS-LC are read from its source files. Our counts are the multiplications and squarings that a scalar multiplication executes. `waterfall count` single-steps through the scalar multiplication and counts the word products and, of those, the ones that square a word ([steps.h](steps.h)). `counts.py` checks the part of these counts that comes from the windows of [k]P against the formulas in the generator.
