# Double-scalar multiplication on secret scalars

This experiment computes $[a]G+[b]P$ on P-384 and P-521 in constant time, for secret scalars $0\le a,b<n$, as one [bytecode program](../../../code/small/MACHINE.md#bytecode-programs) of the [C implementation](../../../code/small/C.md). The combs or [routines](../../../code/small/MACHINE.md#routines) of key generation and ECDH make the two multiples [separately](../../../writeup/04-variable-base.md#double-scalar-multiplication). [One complete addition](../../../writeup/06-exceptions.md#two-base-points) joins them, and one inversion follows. The call takes 0.98 to 1.00 of the time of key generation followed by ECDH, and 2 to 8.5% longer than the sum that [verification](../../../writeup/08-verification.md#variable-time-double-scalar-multiplication) forms for public scalars; verification reads its tables of $G$ by address but multiplies $P$ in much the same way. It is one of the [ablations](../README.md) of [this note](../../../README.md).

    CORES=0-7 sh run.sh my-machine   # Linux; five minutes, and half an hour for steps.c

## Results

Each entry expresses a time as a multiple of the time of the call with the complete addition, back to back, and ranges over both curves on [Ice Lake](../results/ice-lake/double-base.csv), [Granite Rapids](../results/granite-rapids/double-base.csv) and [Zen 4](../results/zen-4/double-base.csv). Entries are medians of nine processes, and the ratios of the individual processes span up to 0.02 on Zen 4, 0.03 on Ice Lake and 0.045 on Granite Rapids.

The columns are [backends](../../../code/small/MACHINE.md#backends), with and without routines. All three cores select ifma and the routine for $[k]G$ on P-384; only Granite Rapids also selects the routine for $[k]P$ on P-521. The other backends are forced by the [CPU feature word](../../../code/small/C.md#choosing-the-backend). The routines used with mulx are those for Skylake and Cascade Lake servers: the routines for $[k]G$ and $[k]P$ on P-384 and the routine for $[k]P$ on P-521. The backend avx2 was run only on Zen 4, and without routines.

| form | ifma, routines | ifma | avx2 | mulx, routines | mulx | portable |
|---|---|---|---|---|---|---|
| unified addition | 1.01 | 1.01 to 1.02 | 1.01 | 1.00 | 1.00 | 1.00 |
| incomplete addition | 0.98 to 0.99 | 0.98 to 0.99 | 0.99 | 0.99 to 1.00 | 0.99 to 1.00 | 1.00 |
| key generation and ECDH | 1.00 | 1.00 to 1.02 | 1.01 | 1.00 to 1.01 | 1.01 to 1.02 | 1.01 |
| variable time | 0.94 to 0.95 | 0.93 to 0.94 | 0.95 | 0.96 to 0.98 | 0.95 to 0.96 | 0.92 to 0.95 |
| verification (see below) | 0.96 | 0.94 to 0.95 | 0.96 | 0.97 to 0.99 | 0.96 to 0.97 | 0.93 to 0.95 |

The last row has a different base: its entries give the time of `fastp_verify` as a multiple of the time of ECDSA verification with the complete addition.

The sum performs one inversion fewer than key generation followed by ECDH, but most of the time saved by the missing inversion is spent on the addition, its masks and the second coordinate of $[b]P$.

## Forms

[double.h](double.h) writes the programs, and [time.c](time.c) writes the programs of the variable-time form. The combs deliver their sums as $(X, 2Y, F^2, F^3)$ at a scale $F$, which are XYZZ coordinates.

- *Complete addition*: [xyzz-complete-13m2s](../../../formulas/catalogue/addition/xyzz-complete-13m2s.formula). For a zero scalar the last step of a comb reaches the point at infinity and leaves $F=0$; a routine is given 1 and has its $F$ masked. The other multiple is then selected. Scalars not below $n$ are refused. If the result is the point at infinity, the call fails as other calls do.
- *Unified addition*: [jac-add-unified](../../../formulas/catalogue/standard/jac-add-unified.formula). Each point costs two multiplications to take $F^2$ as its $Z$ (with the Jacobian result of a routine these could be skipped), and two more recompute $F^2$ and $F^3$. Zero scalars are replaced by 1, opposite points yield the double of one of them and a flag for infinity, and for scalars in range the inversion never has zero as its input. The model `jacMul2` in [Shell.lean](../../../proofs/NistP/Protocol/Shell.lean) has this structure.
- *Incomplete addition*: just the chord, which fails for equal points and for zero scalars. It shows that completeness costs 0.3 to 2% of the call.
- *Variable time*: the sum formed as in `fastp_verify`, with both coordinates. The inversion stops early, the [scale](../../../writeup/04-variable-base.md#random-scale) is fixed and nothing is cleared. The tables of $G$ are larger and are read by address; where no routine multiplies $P$, the columns of $G$ join those of $P$, and the table of $P$ is still scanned. On P-384, in mulx with routines, both routines run just as they do for secrets.
- *Verification*: ECDSA verification that passes its two scalars to the call with the complete addition. It has one path for all inputs, so one signature can be slower than another only in the public inversion and the comparison.

No instruction selects field elements, so a mask is an element 0 or 1 and is applied by a multiplication. For $v<p$, two conditional subtractions give $((v+p) \bmod (p+1)) \bmod p$, which is 0 for $v=0$ and $v-1$ otherwise, and the mask is $v$ minus that number. Masks add twelve multiplications to the fifteen of the complete addition.

## Tests

The programs are tested, not proved, and were not in the [timing tests](../../ct/README.md).

- *Results.* [test.c](test.c) runs on every backend and setting that the processor offers (it was run on x86-64 with IFMA and, on AArch64, in the backends neon and words). It sets $P=[t]G$ and compares the result with the public key of $a+bt$, for equal and opposite multiples, zero scalars, scalars at the ends of the range and random ones. [agree.py](agree.py) checks a list of such sums against Python's integers. Verification returns the right verdict on signatures with equal or opposite multiples or a zero digest.
- *Controls.* The incomplete addition and programs that never select the tangent must fail on equal points.
- *Secrets.* Every program in double.h passes [the reader](../../../code/small/tests/follow.h) that checks bounds, overlaps and clearing for all inputs. [steps.c](steps.c) substitutes the sum for signing in [step_test.c](../../../code/small/tests/step_test.c), which follows both scalars through each instruction. On Zen 5 under all x86-64 settings, and on Neoverse V2 under all AArch64 settings, with the complete or the unified addition, no branch or address depends on them, and none of their words is left behind. The seed of the random scale, which takes the path it has in ECDH, is not followed.

## Limits

- A program reads its tables from one place, so the table of $P$ is written after a copy of the tables of $G$, in memory for one call at a time. It is left in that memory at its [random scale](../../../writeup/04-variable-base.md#random-scale), from which the seed can be recovered. Some routines for $G$ are given the address of their own code rather than the tables, so that they can load that code ahead. Here they are not given it, and this makes a difference only to cold calls.
- On AArch64 the comb multiplies $G$ wherever a routine multiplies $P$. The assembly for AArch64 does not put addresses in places that hold secrets, and a second routine in one run would save its addresses in places where the first routine has left secrets.
- ECDH gives one coordinate, and the sum gives both. With IFMA and a routine for $[k]P$, ECDH ends in a division and the sum ends in an inversion and multiplications.
- A run has one setting of [fences and widths](../../../code/small/MACHINE.md#settings-by-core), the setting for ECDH without a routine, in which key generation alone on Granite Rapids runs P-521 in 512 bits.
- The additions are written to handle one element at a time, so in ifma and avx2 some lanes have nothing to do.
- The variable-time form is a comb or a routine with fixed windows. Chains with sparse digits are timed in [verification](../verification/README.md#one-chain-of-doublings).
