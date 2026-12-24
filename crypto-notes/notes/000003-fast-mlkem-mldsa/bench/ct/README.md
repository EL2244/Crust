# Timing tests

On fourteen cores, the time of a call shows no dependence on its secrets, with one exception on Zen 5. For the assembly targets, the detection limits are at most 2 cycles in a hash, 7 in ML-KEM, 20 in generating and precomputing ML-DSA keys and 50 in a signing attempt, and on most servers the medians are under a third of these figures. On Zen 5, signing is between 1 and 4 cycles faster, out of 22,000 to 30,000, on keys with a constant or sparse $t_0$; the difference disappears when time is counted in core cycles. Two further [differences](#differences), on Zen 5 and Emerald Rapids, appear only in a build without the step that [rewrites loads](../../code/README.md#loads-in-compiled-code).

The test is that of [tools/ct](../../../../tools/ct/README.md#the-timing-test). It compares the times of calls on *classes* of special secrets with those on random ones, the *reference*, repeats what it flags in new processes, and inserts known delays to measure its *detection limit*, the shift that it flags nine times in ten. A *finer test* checks whether 256 random inputs differ at all. A pass applies to the classes, the core and the build that were run, with warm caches.

```sh
make -C ../../../../tools/ct && ./build.sh out      # out/0..7/plain.so and marked.so
./time.sh out results-here kem --cpus 1,2,3,4       # groups: see time.sh; 5 to 15 minutes each on four idle cores
./summary.py                                        # the tables below, from results/cells.csv
```

## What is timed

The [adapter](adapter.c) calls the public functions of [the library](../../code/README.md) in two builds. *plain* is the default build. In *marked*, the values that a call [may reveal](../taint/README.md#declassification) are overwritten with those of one recorded call, and the samplers of $s_1$ and $s_2$ are made to refuse the recorded candidates. This makes the results wrong, yet every call follows the same path, which lets the test vary secrets that would otherwise change the public values: seeds, $K$, $rnd$, the mask and the message.

| operations | build | special inputs ([classes.py](classes.py)) |
|:--|:--|:--|
| six hash functions on 500 bytes; SHAKE256 with output in short pieces | plain | zeros, ones, single bits, runs, repeated bytes and words, words in the form of addresses |
| ML-KEM encapsulation | plain | $m$: zeros, ones, single bits, repeated bytes and words |
| ML-KEM decapsulation and precomputation | plain | $\hat s$ constant, sparse or at its ends; $z$; valid ciphertexts, also of special $m$, with the first or last byte changed, or random. The reference has a random $\hat s$, so the ciphertext is refused |
| ML-DSA precomputation | plain | $K$; $s_1$, $s_2$ and $t_0$ zero, constant, sparse or at their ends |
| signing, one attempt (`sign_s`) | plain | $s_1$ and $s_2$ as above. The mask passes the checks for any $s_1$ and $s_2$, and $t_0-s_2$ is fixed, so the challenge and the hints do not change |
| key generation | marked | the seeds: zeros, ones, one bit, fixed; for ML-DSA-65 also with a sampler that needs more blocks |
| signing, one attempt | marked | $rnd$, $K$, the message or $\mu$, $s_1$, $s_2$ and $t_0$, each alone |
| signing, four attempts | marked | the same, with one attempt refused at each kind of check |

The tests cover encoded and precomputed keys, and the main operations at all three parameter sets; [time.sh](time.sh) divides them into named groups. The signing keys correspond to no public key, which no step of signing can detect.

## Results

The tables give the median and the largest detection limit in cycles, for calls between 2,500 and 330,000 cycles long (up to 1.7 million for portable), the first for the classes of special inputs and the second for the finer test. The library was built by gcc 13 (clang 22 for macOS). The servers are shared hosts ([models](results/processors.txt)) and the Macs are virtual machines; times are read from the constant-rate counter and converted to cycles. For an operation timed twice, the tables count a run that does not pass; otherwise they count the run with more classes or the lower limit. [cells.csv](results/cells.csv) has a line, a *cell*, for each run of an operation or control on a core and target.

| classes | target | passed | hashes | ML-KEM | ML-DSA keys | signing, one attempt | four attempts |
|:--|:--|--:|--:|--:|--:|--:|--:|
| Granite Rapids | avx512 | 51 of 51 | 0.48, 0.52 | 0.57, 1.3 | 5.4, 18 | 6.8, 13 | 16, 26 |
| Emerald Rapids | avx512 | 51 of 51 | 0.33, 0.42 | 0.6, 1.3 | 5.3, 11 | 5.2, 13 | 11, 11 |
| Sapphire Rapids | avx512 | 51 of 51 | 0.36, 0.43 | 0.63, 2.2 | 7.5, 13 | 6.6, 15 | 12, 14 |
| Ice Lake | avx512y | 51 of 51 | 0.57, 1.1 | 1.4, 3.6 | 3.8, 7.2 | 6, 12 | 13, 27 |
| Ice Lake | avx2 | 8 of 8 | 1.8, 1.8 | 1.8, 2.8 | 6.1, 6.1 | 4.5, 5.2 | 14, 14 |
| Ice Lake | portable | 8 of 8 | 1.3, 1.3 | 23, 35 | 55, 55 | 140, 146 | 1383, 1383 |
| Cascade Lake | avx512y | 51 of 51 | 0.25, 0.3 | 1, 2.5 | 4.6, 8 | 9, 24 | 18, 22 |
| Zen 5 | zen | 48 of 51 | 0.51, 0.56 | 0.72, 1.1 | 2.3, 4 | 3.3, 9.1 | 6.1, 10 |
| Zen 4 | zen | 51 of 51 | 0.56, 0.69 | 0.75, 1.8 | 4, 7.6 | 5.5, 19 | 13, 22 |
| Zen 4 | portable | 8 of 8 | 0.36, 0.36 | 4.4, 10 | 22, 22 | 38, 42 | 200, 200 |
| Zen 3 | avx2 | 51 of 51 | 0.45, 1.6 | 1.8, 6.5 | 6.5, 17 | 12, 32 | 26, 34 |
| Zen 2 | avx2 | 51 of 51 | 0.59, 0.78 | 0.73, 1.6 | 3.4, 6.2 | 6.2, 26 | 14, 21 |
| Neoverse V2 | v2 | 51 of 51 | 0.37, 0.48 | 0.73, 1.7 | 2.8, 5.7 | 4.9, 14 | 8.4, 18 |
| Neoverse V1 | sha3 | 51 of 51 | 0.22, 0.32 | 1.1, 4.5 | 3.3, 4.8 | 12, 49 | 14, 54 |
| Neoverse N1 | neon | 51 of 51 | 0.25, 0.29 | 0.95, 4.1 | 4.2, 6.5 | 16, 24 | 25, 31 |
| Neoverse V2 | portable | 8 of 8 | 0.32, 0.32 | 5.8, 11 | 15, 15 | 76, 86 | 1021, 1021 |
| Apple M4 | apple | 49 of 49 | 1.5, 1.9 | 1.8, 2.6 | 5.3, 6.8 | 7.7, 20 | 16, 17 |
| Apple M2 | apple | 49 of 49 | 1.4, 1.5 | 1.5, 1.9 | 2.1, 3.2 | 4.6, 17 | 12, 19 |

| finer test | target | passed | hashes | ML-KEM | ML-DSA keys | signing, one attempt | four attempts |
|:--|:--|--:|--:|--:|--:|--:|--:|
| Granite Rapids | avx512 | 51 of 51 | 0.055, 0.062 | 0.084, 0.5 | 1.4, 6.9 | 1.4, 5.2 | 3, 34 |
| Emerald Rapids | avx512 | 51 of 51 | 0.046, 0.057 | 0.12, 0.3 | 1.3, 5.3 | 1.1, 2.4 | 2, 3 |
| Sapphire Rapids | avx512 | 51 of 51 | 0.053, 0.064 | 0.12, 0.74 | 2, 5.5 | 1.4, 2.2 | 2.3, 2.6 |
| Ice Lake | avx512y | 51 of 51 | 0.22, 0.49 | 0.25, 3.9 | 0.99, 1.7 | 1.1, 2.4 | 2.2, 4.2 |
| Ice Lake | avx2 | 8 of 8 | 0.37, 0.37 | 0.35, 0.67 | 1.7, 1.7 | 0.85, 0.92 | 2.5, 2.5 |
| Ice Lake | portable | 8 of 8 | 0.18, 0.18 | 7, 9.3 | 21, 21 | 47, 56 | 250, 250 |
| Cascade Lake | avx512y | 51 of 51 | 0.038, 0.049 | 0.23, 0.47 | 1, 2.2 | 1.7, 5.6 | 3.3, 6.3 |
| Zen 5 | zen | 48 of 51 | 0.065, 0.073 | 0.11, 0.21 | 0.55, 1.2 | 0.63, 1.6 | 1.3, 1.8 |
| Zen 4 | zen | 51 of 51 | 0.059, 0.08 | 0.12, 0.43 | 0.94, 2 | 1.2, 3.7 | 2.2, 4.4 |
| Zen 4 | portable | 8 of 8 | 0.047, 0.047 | 1, 2.1 | 7.7, 7.7 | 12, 12 | 422, 422 |
| Zen 3 | avx2 | 51 of 51 | 0.059, 0.077 | 0.33, 4 | 1.5, 6.2 | 2.3, 11 | 4.4, 16 |
| Zen 2 | avx2 | 51 of 51 | 0.073, 0.13 | 0.17, 0.33 | 0.86, 1.4 | 1.4, 5.7 | 3, 3.4 |
| Neoverse V2 | v2 | 51 of 51 | 0.049, 0.063 | 0.17, 0.34 | 0.7, 1.4 | 0.96, 4.2 | 1.5, 5.9 |
| Neoverse V1 | sha3 | 51 of 51 | 0.039, 0.056 | 0.24, 0.73 | 0.76, 1.2 | 2.2, 21 | 12, 24 |
| Neoverse N1 | neon | 51 of 51 | 0.036, 0.05 | 0.19, 0.79 | 1, 1.8 | 2.3, 5.2 | 3.5, 14 |
| Neoverse V2 | portable | 8 of 8 | 0.048, 0.048 | 1.3, 1.9 | 3.8, 3.8 | 22, 23 | 195, 195 |
| Apple M4 | apple | 49 of 49 | 0.22, 0.26 | 0.25, 0.47 | 1.3, 2.3 | 1.6, 5.3 | 3.8, 4.4 |
| Apple M2 | apple | 49 of 49 | 0.18, 0.2 | 0.2, 0.33 | 0.56, 0.74 | 1.1, 4.1 | 2.8, 4.6 |

All operations pass but three on Zen 5, all of them signing with a precomputed key on $t_0=0$, which differ by roughly 2 cycles. Most runs also time the four controls of tools/ct: arithmetic in registers, which must pass, and two branches and a table lookup, which must differ. They behave as intended, apart from the one that computes in registers on Zen 5 ([below](#differences)). For 17 of the 742 operations the run gave no limit on the share of late calls, one of the [figures](../../../../tools/ct/README.md#the-timing-test) by which a class is compared with the reference. On the Macs, signing on chosen inputs with an encoded key was timed at ML-DSA-65 only, and the hashes without the classes of addresses; the evidence on their prefetcher is a [separate probe](../dmp/README.md).

## Differences

**What signing reveals.** The signature contains the challenge and the hints, and the time depends on both. In the finer test at ML-DSA-65 (group `revealed`), keys with hints in different places differ by 6 to 20 cycles r.m.s. on thirteen cores, and different challenges by 23 to 300. When both are held fixed, random $s_1$, $s_2$ and $t_0$ show no difference at the limits above.

**Two clocks on Zen 5.** Longer runs on a few classes (group `zeros`; [figures.csv](results/figures.csv)) find zeros faster by the constant-rate counter but not in core cycles (`--options=-a`). The three operations that do not pass above pass in core cycles with all classes, at limits between 1.6 and 2.6 (run `cycles`). The control that computes in registers shows the same pattern. By the constant-rate counter its random inputs differ by 0.1 cycle out of 5,000; in core cycles it passes at a limit of 0.02. This is consistent with a clock frequency that follows the data, as in [note 000002](../../../000002-fast-p521-p384/bench/ct/README.md#two-clocks-on-zen-5). The table is for calls that follow another input; after the same input the shifts in signing are smaller. The test does not flag the shifts in ML-KEM-512 and for $s_2$. A sparse $t_0$ is timed by adding `--classes 'T0:(random|0|ends|sparse)'`.

| class | cycles a call | shift, constant rate | shift, core cycles |
|:--|--:|--:|--:|
| ML-KEM-512 decapsulation, $\hat s=0$ | 6,600 | −0.06 ± 0.03 | −0.02 ± 0.04 |
| ML-DSA-65 signing, $s_2=0$ | 22,000 | −0.52 ± 0.12 | −0.05 ± 0.08 |
| ML-DSA-65 signing, $t_0=0$ | 22,000 | −2.34 ± 0.14 | −0.01 ± 0.08 |
| ML-DSA-65 signing, sparse $t_0$ | 22,000 | −1.39 ± 0.12 | −0.07 ± 0.07 |
| ML-DSA-87 signing, $t_0=0$ | 29,000 | −3.59 ± 0.20 | −0.25 ± 0.12 |

**A reloaded address on Zen 5.** In a build with `PLAIN_LOADS=1`, which leaves the compiler's loads as they are, random inputs of ML-DSA-65 signing with an encoded key differ by 1.2 cycles r.m.s. in 39,000, by both clocks (group `encoded`). The difference is gone under [SSBD](../../code/README.md#processor-modes) and in the default build, at limits of 0.3 cycle. Part of it follows the low seven bits of coefficient 156 of $ct_0$, in rows other than the last. The 15 of 256 inputs in which these bits have one particular value are between 2 and 4 cycles faster, and the nine such inputs of a second set are 3 cycles faster. Coefficient 252 also stands out in that set ([word.py](word.py), [word.txt](results/word.txt)). No instruction uses these words as addresses, yet both lie 48 bytes into a cache line, at the same offset as a spilled address that the C reloads right after the product is stored. We suppose that the reload briefly returns such a word, as [on Zen 3 and 4](../../code/README.md#loads-on-zen-3-and-4), although SSBD does not remove the effect on those cores.

**A prefetcher on Emerald Rapids.** In a build with `PLAIN_LOADS=1`, messages whose words have the form of addresses, or are all ones, are hashed more slowly, by 1.7 to 2.6 cycles out of 4,000 for SHAKE256, up to 0.6 for SHAKE256 with output in pieces and up to 0.3 for SHAKE128. The C absorbs part of the message through constant-stride eight-byte loads, which the [prefetcher described in note 000002](../../../000002-fast-p521-p384/writeup/13-constant-time.md#granite-and-emerald-rapids) follows. Under SSBD and in the default build the difference vanishes, at limits of 0.3 to 0.4 cycle.

**The cost of rewriting loads.** In short runs on Zen 5, Zen 3, Emerald Rapids and Ice Lake, the step costs between 1 and 3% in the hashes at the median, up to 1% in ML-DSA and nothing measurable in ML-KEM; single cells reach 8% (runs `cost` in cells.csv). The [code page](../../code/README.md#loads-in-compiled-code) gives the cost in back-to-back calls.

## Stack positions

A load on Zen 3 and 4 can briefly return a word from another cache line with the same set and tag; the tag is a hash of address bits 12 to 27 ([note 000004](../../../000004-fast-frodokem/tools/reload/README.md#timing-of-single-loads)). `./placed.sh CORE CPUS [SWEEPS]` therefore moves the stack across 256 pages, as many as there are tag values. At every position, [placed.c](placed.c) times an operation of the adapter, built by gcc and by clang, on 32 random inputs. ML-KEM-768 is timed at 16,384 positions spaced 64 bytes apart (key generation, encapsulation, and decapsulation with the encoded key, the precomputed key or a valid ciphertext varying), and ML-DSA-65 at 963 positions spaced 1,088 bytes apart (key generation, and signing with a precomputed key in the plain and the marked build). As a control, sixteen positions are timed a second time with a delay on every second input; 575 of these 576 controls were found.

Among 339,236 combinations of position, operation, compiler and core, two exceed six standard errors, and neither does so again in ten new processes ([placed.tsv](../results/placed.tsv)). The limits for a position are 3.2 to 6.0 cycles on Zen 4 and 5.9 to 7.8 on Zen 3 for ML-KEM, and 11 to 13 for ML-DSA. Keys with hints at different places, which signing reveals, differ at 52 to 463 of the 963 positions.

## Instruction forms

[forms.py](forms.py) times every register form of an instruction in the assembly of the targets that the core can run, with one immediate per form, in bursts of 16 between fences and in the [processor mode](../../code/README.md#processor-modes) that the library sets (MXCSR = 0x1fbf, or DIT). It skips loads, stores, branches, scalar comparisons and the code that sets and restores the mode; on x86-64 also `lea` and most moves, and on AArch64 `adr`, conditional selects and most moves of constants. Seven classes of operands (zero, all ones, below 3329, below $2^{23}$, small signed values, top bits, one bit) and a second random class are compared with random operands. A form differs if the difference exceeds both 0.3 cycles and 6 standard errors. The control is a square root or a division. For the Macs, `FOR='aarch64 sha3' forms.py 0` writes a program to cross-compile and `forms.py FILE..` judges its output.

| core | forms | limit: median, largest | core | forms | limit: median, largest |
|:--|--:|--:|:--|--:|--:|
| Granite Rapids | 272 | 0.1, 2.3 | Zen 3 | 112 | 0.2, 0.9 |
| Emerald Rapids | 272 | 0.1, 1.1 | Zen 2 | 112 | 0.4, 1.7 |
| Sapphire Rapids | 272 | 0.1, 1.6 | Neoverse V2 | 175 | 0.2, 0.4 |
| Ice Lake | 272 | 0.1, 2.8 | Neoverse V1 | 175 | 0.2, 0.3 |
| Cascade Lake | 158 | 0.1, 1.7 | Neoverse N1 | 171 | under 0.1 |
| Zen 5 | 272 | 0.4, 0.9 | Apple M4 | 175 | 1.0, 3.1 |
| Zen 4 | 272 | 0.3, 0.7 | Apple M2 | 175 | 1.4, 5.3 |

No form differs on any of the fourteen cores, while the control differs on each ([forms.tsv](../results/forms.tsv); limits are 6 standard errors, in cycles per burst). Under the default MXCSR (`DEFAULT_MXCSR=1`), each of the 19 vector multiplication forms (`vpmul*` other than `vpmultishiftqb`, `vpmadd*` and `vpdpwssd`) differs on Ice Lake, by 0.35 to 2.7 cycles per burst, and none on the other eight x86-64 cores ([forms-mxcsr.tsv](../results/forms-mxcsr.tsv)). [join.py](../results/join.py) merges the output of the cores, and [figures.py](../results/figures.py) prints these figures.

## Other programs

[reloads.py](reloads.py) counts the loads in the compiled C whose results are used as addresses ([reloads.tsv](../results/reloads.tsv)), and [modes.c](modes.c) times the code that sets and restores the processor mode ([modes.tsv](../results/modes.tsv)).
