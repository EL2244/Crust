# Results

This chapter reports our times for all six parameter sets and compares them with those of 25 other libraries on ten server cores. A *cell* is one operation, parameter set, form of key and core; its speedup is the time of the fastest other library divided by ours. With keys in their standard encoding, the median speedup in back-to-back calls is 1.56 for ML-KEM and 1.51 for ML-DSA. For precomputed keys, which in our library hold the expanded matrix, it is 2.44 and 2.26. The minimum over these 300 cells is 1.18. After code and data are evicted to memory, the four medians are 1.46, 1.37, 1.67 and 1.66. Our margin is narrowest on Neoverse N1, for ML-DSA on Cascade Lake, and on Ice Lake and Cascade Lake after a pause or on a shared core. [tables.py](../bench/results/tables.py) and [figures.py](../bench/results/figures.py) print the tables and the summary figures from the data.

## Method

The [harness](../bench/compare/README.md) loads every library as a shared object, checks it against AWS-LC and times one call per sample, on inputs common to all libraries. ML-DSA signing uses one set of messages and $rnd=0$, so that every build except aws-lc-rs, whose interface draws its own random bytes, goes through the same attempts. A timed call on an encoded key starts from the key as bytes. It includes parsing and any input checks the library makes during that call, which for ours are those the standards require. With precomputed keys, every library works from the fastest form that its interface lets a caller keep, and for several libraries that form is the encoded key itself.

Each library enters a cell with its fastest build, among builds that include some tuned for the core ([versions and flags](../bench/results/builds.tsv)). On Neoverse V1, mlkem-native, mldsa-native, wolfSSL, SymCrypt, hacl-pulse and libsodium had builds tuned for that core (all without SVE), whereas most other libraries ran in builds tuned for N1. A ratio compares times from a single run, and a cell gives the median across runs. The fastest other library of a cell has 8 to 22 runs, except in three cells with cold caches, where it has 2 or 4.

The hosts were shared with other work. Hence, on Granite, Emerald and Sapphire Rapids, Ice Lake, Cascade Lake and Zen 3, the builds close to the fastest were timed with a [probe](../bench/compare/README.md#reported-figures) that admits a sample only if it finds no other thread active on the core. The slower libraries on these cores, nearly all with two or three runs, were timed without it, and so were all libraries on Zen 5, Zen 4 and the Neoverse cores.

The comparison times a variant of our build. It is made with `make PLAIN_LOADS=1`, which leaves out [loads.awk](../code/README.md#loads-in-compiled-code), from the code with [timed.patch](../bench/compare/timed.patch), which clears less in signing. The ratio of the library's time to the variant's, measured with both in the same runs, lies on the x86-64 cores between 0.996 and 1.013 in back-to-back calls and between 1.000 and 1.019 [with cold caches or after a pause](#cold-caches) ([data](../bench/results/carried.tsv)). Our times and the speedups for these cores are [adjusted](../bench/compare/README.md#reported-figures) by it. The figures for AArch64, where loads.awk does not run, are not adjusted; on the Neoverse cores the ratio differs from 1 by at most 0.4% in back-to-back calls. The measurements of single techniques, vector width and profiles (the shares of time by kind of routine) are of the variant and are not adjusted.

## Back-to-back calls

The tables list [times](../bench/results/warm.tsv) in microseconds, each the minimum over five runs on an idle core (on the Apple cores, eight runs in virtual machines) and adjusted as above, followed in parentheses by the [speedup](../bench/results/speed.tsv). Times and speedups were measured in separate runs on different hosts, which is why multiplying a time by its speedup does not give the time of the other library. Compared with the times below, ours in the comparison differ by at most 2% on five cores, are up to 11% higher on Zen 4, 17 to 29% higher on Zen 5 and 37 to 55% higher on Zen 3, and are 15 to 26% lower on Sapphire Rapids. Neoverse V2 and the Apple cores have times but no speedups, because not every library was run on them. Emerald Rapids has only speedups, which with encoded keys range from 1.34 to 2.39 for ML-KEM and from 1.43 to 1.54 for ML-DSA.

| ML-KEM-512 | keygen | encaps | decaps | encaps, precomputed | decaps, precomputed |
|---|--:|--:|--:|--:|--:|
| Granite Rapids | 2.34 (1.46) | 2.27 (1.75) | 2.21 (2.49) | 0.99 (2.96) | 1.69 (2.12) |
| Sapphire Rapids | 2.99 (1.43) | 2.82 (1.67) | 2.86 (2.32) | 1.31 (2.76) | 2.15 (2.07) |
| Ice Lake | 3.28 (1.30) | 2.78 (1.76) | 2.99 (2.27) | 1.24 (2.93) | 2.17 (2.35) |
| Cascade Lake | 4.84 (1.35) | 4.07 (1.89) | 4.28 (2.46) | 1.81 (2.97) | 3.13 (2.07) |
| Zen 5 | 1.95 (1.55) | 1.83 (1.91) | 1.48 (3.27) | 0.77 (2.82) | 1.37 (2.18) |
| Zen 4 | 2.90 (1.28) | 2.42 (1.80) | 2.65 (2.26) | 1.10 (2.66) | 1.89 (2.25) |
| Zen 3 | 4.12 (1.26) | 3.73 (1.54) | 3.89 (1.96) | 1.56 (2.62) | 2.78 (1.72) |
| Neoverse V2 | 4.60 | 4.09 | 5.18 | 2.05 | 3.21 |
| Neoverse V1 | 5.04 (1.36) | 4.52 (1.73) | 5.72 (1.80) | 2.32 (2.47) | 3.59 (2.41) |
| Neoverse N1 | 9.47 (1.18) | 9.57 (1.34) | 11.7 (1.41) | 4.51 (2.60) | 6.89 (2.01) |
| Apple M4 | 2.01 | 1.78 | 2.17 | 0.96 | 1.41 |
| Apple M2 | 2.96 | 2.58 | 3.25 | 1.30 | 1.96 |

| ML-KEM-768 | keygen | encaps | decaps | encaps, precomputed | decaps, precomputed |
|---|--:|--:|--:|--:|--:|
| Granite Rapids | 3.24 (1.50) | 2.93 (1.36) | 3.27 (2.55) | 0.95 (3.65) | 2.25 (1.58) |
| Sapphire Rapids | 4.08 (1.45) | 3.62 (1.31) | 4.16 (2.41) | 1.26 (3.39) | 2.82 (1.54) |
| Ice Lake | 4.34 (1.56) | 3.83 (1.51) | 4.83 (2.18) | 1.41 (3.13) | 3.13 (1.61) |
| Cascade Lake | 6.43 (1.59) | 5.56 (1.53) | 6.94 (2.36) | 2.04 (3.59) | 4.45 (1.46) |
| Zen 5 | 2.57 (1.68) | 2.23 (1.51) | 2.13 (3.50) | 0.65 (3.77) | 1.92 (1.54) |
| Zen 4 | 3.98 (1.46) | 3.18 (1.47) | 3.94 (2.33) | 1.19 (2.93) | 2.66 (1.74) |
| Zen 3 | 5.79 (1.48) | 5.19 (1.46) | 6.35 (1.93) | 1.69 (2.68) | 3.67 (1.60) |
| Neoverse V2 | 6.80 | 6.48 | 8.11 | 2.47 | 4.20 |
| Neoverse V1 | 7.38 (1.56) | 7.09 (1.74) | 8.89 (1.80) | 2.80 (2.91) | 4.73 (1.90) |
| Neoverse N1 | 14.7 (1.28) | 14.6 (1.39) | 18.5 (1.37) | 5.02 (3.24) | 8.97 (1.82) |
| Apple M4 | 2.91 | 2.71 | 3.38 | 1.12 | 1.96 |
| Apple M2 | 4.32 | 4.13 | 5.13 | 1.54 | 2.63 |

| ML-KEM-1024 | keygen | encaps | decaps | encaps, precomputed | decaps, precomputed |
|---|--:|--:|--:|--:|--:|
| Granite Rapids | 4.58 (1.58) | 4.27 (1.38) | 4.59 (2.49) | 1.24 (3.92) | 2.96 (1.63) |
| Sapphire Rapids | 5.79 (1.51) | 5.35 (1.34) | 5.88 (2.34) | 1.64 (3.68) | 3.62 (1.61) |
| Ice Lake | 6.28 (1.56) | 5.68 (1.54) | 7.12 (2.01) | 1.88 (3.35) | 4.05 (1.68) |
| Cascade Lake | 9.13 (1.58) | 8.37 (1.55) | 10.2 (2.21) | 2.74 (3.58) | 5.93 (1.48) |
| Zen 5 | 3.39 (1.63) | 3.07 (1.54) | 2.88 (3.34) | 0.91 (3.51) | 2.55 (1.56) |
| Zen 4 | 5.63 (1.52) | 4.85 (1.46) | 5.79 (2.16) | 1.57 (2.89) | 3.46 (1.76) |
| Zen 3 | 8.37 (1.50) | 7.91 (1.45) | 9.40 (1.83) | 2.21 (2.93) | 4.78 (1.62) |
| Neoverse V2 | 10.2 | 9.90 | 12.1 | 3.19 | 5.52 |
| Neoverse V1 | 11.0 (1.50) | 10.8 (1.67) | 13.1 (1.74) | 3.49 (3.30) | 6.12 (1.96) |
| Neoverse N1 | 22.4 (1.23) | 22.8 (1.31) | 28.0 (1.30) | 6.83 (3.03) | 11.9 (1.87) |
| Apple M4 | 4.32 | 4.15 | 5.09 | 1.40 | 2.63 |
| Apple M2 | 6.55 | 6.37 | 7.73 | 1.96 | 3.53 |

| ML-DSA-44 | keygen | sign | verify | sign, precomputed | verify, precomputed |
|---|--:|--:|--:|--:|--:|
| Granite Rapids | 6.94 (1.49) | 21.3 (1.52) | 7.06 (1.54) | 17.6 (1.83) | 3.06 (2.32) |
| Sapphire Rapids | 8.71 (1.49) | 28.5 (1.54) | 9.64 (1.55) | 23.9 (1.83) | 4.15 (2.45) |
| Ice Lake | 9.65 (1.37) | 27.7 (1.68) | 9.87 (1.57) | 22.7 (2.04) | 4.35 (2.53) |
| Cascade Lake | 14.5 (1.30) | 41.6 (1.42) | 14.8 (1.34) | 34.0 (1.70) | 6.38 (2.17) |
| Zen 5 | 4.54 (1.57) | 13.7 (1.80) | 4.26 (1.91) | 11.8 (1.83) | 2.15 (2.58) |
| Zen 4 | 8.07 (1.54) | 22.0 (1.73) | 7.97 (1.72) | 17.6 (2.05) | 3.27 (2.48) |
| Zen 3 | 12.8 (1.38) | 33.6 (1.46) | 12.9 (1.44) | 26.1 (1.61) | 4.21 (2.21) |
| Neoverse V2 | 14.8 | 40.4 | 15.0 | 31.7 | 4.97 |
| Neoverse V1 | 16.1 (1.54) | 43.6 (1.83) | 16.4 (1.66) | 34.2 (2.34) | 5.59 (3.06) |
| Neoverse N1 | 34.5 (1.24) | 88.2 (1.63) | 35.3 (1.27) | 67.2 (2.14) | 10.8 (2.46) |
| Apple M4 | 6.37 | 17.0 | 6.42 | 13.6 | 2.29 |
| Apple M2 | 9.70 | 25.2 | 9.60 | 19.4 | 3.05 |

| ML-DSA-65 | keygen | sign | verify | sign, precomputed | verify, precomputed |
|---|--:|--:|--:|--:|--:|
| Granite Rapids | 11.0 (1.54) | 32.2 (1.46) | 11.2 (1.54) | 25.6 (1.69) | 3.93 (2.34) |
| Sapphire Rapids | 13.8 (1.55) | 42.4 (1.51) | 14.1 (1.52) | 33.3 (1.75) | 5.01 (2.65) |
| Ice Lake | 15.6 (1.45) | 41.7 (1.65) | 15.8 (1.56) | 32.5 (1.88) | 5.34 (2.64) |
| Cascade Lake | 23.5 (1.37) | 62.7 (1.38) | 23.6 (1.34) | 49.1 (1.48) | 7.92 (2.25) |
| Zen 5 | 6.69 (1.80) | 19.6 (1.79) | 6.44 (1.95) | 14.8 (1.76) | 2.54 (2.86) |
| Zen 4 | 13.0 (1.62) | 32.4 (1.70) | 12.9 (1.70) | 24.3 (1.82) | 3.88 (2.67) |
| Zen 3 | 21.2 (1.45) | 49.0 (1.47) | 20.9 (1.44) | 35.4 (1.69) | 4.95 (2.43) |
| Neoverse V2 | 24.7 | 61.2 | 24.4 | 44.9 | 6.12 |
| Neoverse V1 | 26.8 (1.62) | 66.6 (1.77) | 26.5 (1.66) | 49.3 (2.33) | 6.94 (3.21) |
| Neoverse N1 | 58.0 (1.28) | 131.3 (1.63) | 58.4 (1.26) | 93.1 (2.30) | 13.8 (2.51) |
| Apple M4 | 10.4 | 26.1 | 10.2 | 19.7 | 2.79 |
| Apple M2 | 16.1 | 38.2 | 15.6 | 27.6 | 3.75 |

| ML-DSA-87 | keygen | sign | verify | sign, precomputed | verify, precomputed |
|---|--:|--:|--:|--:|--:|
| Granite Rapids | 18.3 (1.46) | 44.1 (1.43) | 18.1 (1.51) | 31.3 (1.61) | 5.29 (2.43) |
| Sapphire Rapids | 22.5 (1.44) | 57.3 (1.46) | 22.8 (1.49) | 39.9 (1.65) | 6.78 (2.58) |
| Ice Lake | 25.8 (1.30) | 57.4 (1.55) | 25.8 (1.45) | 39.9 (1.74) | 7.25 (2.58) |
| Cascade Lake | 39.2 (1.24) | 86.0 (1.31) | 39.0 (1.26) | 60.0 (1.42) | 10.8 (2.22) |
| Zen 5 | 10.7 (1.72) | 25.3 (1.67) | 9.98 (1.96) | 18.6 (1.58) | 3.23 (2.81) |
| Zen 4 | 21.7 (1.53) | 45.7 (1.63) | 21.2 (1.59) | 30.3 (1.65) | 5.20 (2.64) |
| Zen 3 | 35.8 (1.34) | 69.4 (1.42) | 35.2 (1.34) | 43.0 (1.68) | 6.59 (2.42) |
| Neoverse V2 | 41.6 | 87.6 | 41.1 | 58.5 | 8.49 |
| Neoverse V1 | 44.9 (1.57) | 96.8 (1.66) | 44.5 (1.59) | 65.8 (2.44) | 9.99 (2.93) |
| Neoverse N1 | 98.2 (1.23) | 196.8 (1.49) | 98.3 (1.22) | 125.2 (2.15) | 19.2 (2.45) |
| Apple M4 | 17.4 | 36.6 | 17.1 | 24.5 | 3.88 |
| Apple M2 | 27.1 | 54.3 | 26.4 | 35.5 | 5.23 |

## The nearest libraries

On encoded keys, the fastest other library is liboqs 0.15 in 32 of the 90 ML-KEM cells, mlkem-native 2.1 in 25, and Verified Garbage 0.1.1 in 24. Among the ML-DSA cells it is Verified Garbage in 47, wolfSSL 5.9.4 in 19, and mldsa-native 2.1 in 17. Verified Garbage comes nearest overall in the cells it covers. The speedups over it have a geometric mean of 1.56 for key generation and encapsulation in ML-KEM-768 and 1024, and of 1.58 for ML-DSA. The harness has a command, `report.py summary`, that prints means of this kind for every library.

The large figures for decapsulation with an encoded key partly reflect the fact that Verified Garbage, Graviola, BoringSSL, and Go do not read an encoded decapsulation key and are missing from that column. They take part, in the parameter sets they offer, when key generation from the seed and one decapsulation are timed together (`keygen and decaps` in the [data](../bench/results/speed.tsv)), and there the speedups range from 1.48 to 1.97. A library that stores ML-DSA private keys only as seeds signs from the key it keeps. On precomputed keys the nearest libraries are mostly libcrux for encapsulation, Verified Garbage and wolfSSL for decapsulation, with keys that include the matrix, and wolfSSL for signing and verification.

## Cold caches

Each entry gives the median speedup and its range over all parameter sets, operations, and cores ([data](../bench/results/speed.tsv)).

| state before the call | ML-KEM, encoded | precomputed | ML-DSA, encoded | precomputed |
|---|---|---|---|---|
| back-to-back calls | 1.56 (1.18–3.50) | 2.44 (1.46–3.92) | 1.51 (1.22–1.96) | 2.26 (1.42–3.21) |
| evicted from L2 | 1.54 (1.03–3.29) | 1.99 (1.29–3.06) | 1.44 (1.18–1.88) | 1.98 (1.42–2.74) |
| evicted to memory | 1.46 (0.98–2.27) | 1.67 (1.13–2.62) | 1.37 (1.04–1.69) | 1.66 (1.32–2.28) |
| after 1 ms of scalar work | 1.43 (0.95–3.41) | 1.88 (0.90–3.59) | 1.44 (1.03–1.94) | 1.87 (1.04–2.74) |

In 8 of the 1,200 cells behind this table, 300 in each state, the speedup is below 1. After a pause, wolfSSL takes up to 10% less time in seven cells on Ice Lake and Cascade Lake, for key generation and for decapsulation with a precomputed key in ML-KEM-768 and 1024. From memory, mlkem-native is 1.5% faster at encapsulation in ML-KEM-512 on N1. An operation of ML-KEM-768 or ML-DSA-65 executes 12 to 36 KB of code ([data](../bench/results/shares.tsv)).

## Vector width

Back-to-back benchmarks hide two costs of wide instructions. On Skylake servers, 512-bit instructions lower the clock frequency for a while, as [Gottschlag and Bellosa](https://arxiv.org/abs/1901.04982) show, and [Downs](https://travisdowns.github.io/blog/2020/01/17/avxfreq1.html) finds that wide instructions, even 256-bit ones, run slowly after a pause. [Note 000002](../../000002-fast-p521-p384/writeup/11-machine.md#frequency-levels), this repository's note on P-384 and P-521, measures both effects core by core. We see both on Cascade Lake and Ice Lake. On these cores the library chooses avx512y, the [target](../code/README.md#targets) that uses AVX-512 instructions on 256-bit registers.

The 512-bit target includes VBMI instructions that Cascade Lake lacks, so on that processor we measured a [512-bit build of ML-DSA](../bench/ideas/README.md#vector-width) generated for the purpose ([data](../bench/results/wide.tsv)). For ML-DSA-65 the ratio of its time to that of the 256-bit code is 0.78 to 0.86 in back-to-back calls and 1.01 to 1.19 after a pause of 1 or 3 ms. Scalar work timed after the call is slowed by 164 to 177 µs, as opposed to 97 to 107. Verification with a precomputed key is the exception: after a pause its ratio is 0.74 to 0.75, but the work after it loses 107 µs, where with the 256-bit code it loses none.

Both targets run on Ice Lake, and there the outcome depends on the other thread of the core. Each entry of the table is the 512-bit target's time divided by the 256-bit target's, as the median and range across the 30 operations in the tables above ([data](../bench/results/forced512.tsv)). When busy, the other thread looped over key generation and verification of AWS-LC.

| other thread | back-to-back calls | evicted from L2 | evicted to memory | after 1 ms of scalar work |
|---|---|---|---|---|
| idle | 1.03 (0.92–1.16) | 1.02 (0.91–1.07) | 0.85 (0.76–0.97) | 0.82 (0.75–0.98) |
| busy | 0.80 (0.71–0.96) | | | 1.84 (1.39–2.75) |

In the runs that also time the work after the call, on an idle core after a pause, the 512-bit target saves between 1 and 13 µs on each ML-KEM-768 or ML-DSA-65 operation but adds 27 to 34 µs to that work, a cost the 256-bit target does not impose ([data](../bench/results/wide.tsv)). The 512-bit target is worth using for dense calls on a shared core, and `FASTPQ_AVX512` lets callers select it.

The narrower width does not protect the call itself on Ice Lake. After 1 ms of scalar work, the 256-bit code runs around four times slower than it does in back-to-back calls, and signing with ML-DSA-65 is slowed by a factor of three. Encapsulation in ML-KEM-768 rises from 3.9 µs to 15.5 µs, while an ML-DSA-65 signature goes from 43 µs to 129 µs (same data). According to [note 000002](../../000002-fast-p521-p384/writeup/11-machine.md#power-down-and-warm-up-of-wide-units), the core powers its 256-bit unit down once 0.65 to 0.7 ms have passed without a 256-bit instruction, and the 256-bit code that comes next runs at 0.22 times its normal rate for roughly 0.12 ms. A caller has two remedies, both measured there on loops of multiplications. The first, a 256-bit instruction every 0.6 ms, keeps the unit active in 94% of trials. The second, a 256-bit addition issued between 0.25 and 0.65 ms ahead of the call, lets the call avoid the warm-up nine times out of ten.

## Shared cores

On Ice Lake and Cascade Lake our lead shrinks when the core is shared. Across all back-to-back runs, with or without the probe, we count a run as busy when our time is at least 40% above the time in the tables and as idle when it is within 10% of it ([data](../bench/results/load.tsv), 7 to 36 runs per cell). With encoded keys, the median speedups for ML-KEM and ML-DSA on Ice Lake drop from 1.56 and 1.54 in idle runs to 1.29 and 1.07 in busy ones, and on Cascade Lake from 1.59 and 1.34 to 1.41 and 1.11. The loss comes in the cells led by Verified Garbage and wolfSSL. One cell drops below 1: on a busy Ice Lake core, Verified Garbage verifies an ML-DSA-87 signature in 0.93 of our time. Where the nearest library on a busy core is mlkem-native, which uses no registers wider than 256 bits, the speedup changes by less than 6%.

## Searched orders

The table lists the slowdown of an operation when the generator's list schedule is used in place of the instruction orders that [the search](../code/tools/search.py) finds by timing, in the manner of [CryptOpt](https://arxiv.org/abs/2211.10665). [Note 000002](../../000002-fast-p521-p384/writeup/12-search-measure.md) describes this method, the bias introduced by taking the best of many noisy timings, and the null experiment, in which a library is timed against a copy of itself. Each entry gives the range across ten operations of ML-KEM-768 and ML-DSA-65 ([data](../bench/results/ideas.tsv)). In the null experiment, a second copy of the library deviates from the first by at most 1.8% on x86-64 and 0.1% on AArch64. The searched AArch64 Keccak rounds are retained in both builds; on V1 and V2 their effect is [much larger](keccak.md#mixing-instructions).

| core | slowdown | core | slowdown |
|---|--:|---|--:|
| Granite Rapids | 1.2 to 6.8% | Zen 4 | 0.6 to 3.1% |
| Sapphire Rapids | 1.7 to 6.2% | Zen 3 | 3.9 to 8.2% |
| Ice Lake | 2.4 to 7.5% | Neoverse V2 | 0.0 to 4.5% |
| Cascade Lake | −1.1 to 3.0% | Neoverse V1 | 0.6 to 4.5% |
| Zen 5 | 2.3 to 4.3% | Neoverse N1 | 0.4 to 3.0% |
