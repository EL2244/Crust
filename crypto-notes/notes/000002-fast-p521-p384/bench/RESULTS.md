# Results

The main timings and the conditions of their measurement are in [the summary](results/SUMMARY.md).

## How to read the tables

Written by tables.py; README.md has the method, VERSIONS.md the libraries. This key is for the tables of each [machine](#machines), in thousand cycles unless stated.

- *Rows.* small is the [C implementation](../code/small/C.md) of the note with the [backend](../code/small/README.md#backends) and [routines](../code/small/MACHINE.md#routines) that it selects for the processor. small-no-routines runs bytecode programs only, small-narrow the backend ifma128, small-no-ifma the backend mulx (avx2 on AMD's cores) without routines, small-avx2 the backend avx2 without routines, and small-portable the portable C. The other names are [other libraries](VERSIONS.md).
- *Operations.* mul_base is [k]G, mul [k]P, mul2 [a]G + [b]P, mul2_vt the same in variable time, ecdhe a key generation followed by ECDH. verify_one verifies with tables computed once for the key, and ecdh_one is ECDH with tables stored for the peer.
- *Between calls.* Nothing (back to back); caches emptied (cold); or so many µs of dependent additions (scalar), of these with a short memory copy every 0.4 ms (copy), of dependent loads (walk) or of sleep ([scenarios](README.md#scenarios)). The total cost, or [server cost](README.md#server-cost), is the time of the loop with the call less the time without it.
- *Control.* A chain of 60,000 cycles that is timed like a library and tests the conversion from time to cycles.
- *Marks.* Brackets: this code lowers the clock, and the number in brackets is the same time in cycles of the clock at which scalar code runs. Star: a figure is the median over several processes of the benchmark program, and these differ by more than 5% (least to greatest) or are fewer than three; a starred total at 3 ms can be far off, even below the back-to-back time. Dash: not offered by the library, or not measured. Question mark: too few undisturbed samples.

The tables with other work between calls show AWS-LC as the only baseline; summary.csv in the machine's folder has the others. Rows without any entry are left out.

## Times of the C, Rust and Go implementations

Microseconds, calls back to back. A row gives library, compiler and backend: small is the C implementation with gcc or clang and the Rust implementation with rustc, small-go is the Go implementation, the other names that begin with small- or comb- are [builds](VERSIONS.md#builds-of-the-c-implementation) of small, and go is Go's standard library. The file results/small.csv has cold calls, pauses and the time to build tables. A row ends in the name of its [run](results/SUMMARY.md#the-c-and-rust-implementations), except in the runs beside and mac (Apple's cores) and for small-go in the run go. Two rows can be compared only within one run on one processor. The run alone gets scalar, seed and nonce as inputs, and the times of small-go exclude the cost of entering Go.

### P-384

| | | keygen | mul_base | ecdh | sign | verify | verify, per-key tables | ecdh, stored peer tables |
|---|---|--:|--:|--:|--:|--:|--:|--:|
| Cascade Lake | small, gcc, mulx, alone | – | 17.26 | 84.93 | 20.34 | 98.27 | 29.82 | 21.22 |
|  | small-portable, gcc, portable, alone | – | 35.46 | 181.6 | 38.99 | 200.9 | 45.03 | 35.25 |
|  | aws-lc | 65.01 | – | 178.4 | 109.1 | 245.2 | – | – |
|  | small, gcc, mulx | 17.91 | – | 85.02 | 25.71 | 97.38 | 29.67 | 21.09 |
|  | small, rustc, mulx | 17.87 | – | 84.92 | 25.71 | 97.27 | 29.61 | 21.02 |
|  | aws-lc, builds | 65.02 | 64.07 | 178.3 | 109.1 | 245.4 | – | – |
|  | small, gcc, mulx, builds | 17.92 | 17.13 | 85.01 | 25.71 | 97.42 | 29.69 | 21.09 |
|  | small-avx2, gcc, avx2, builds | 25.27 | 24.43 | 132.4 | 33.66 | 147.2 | 32.37 | 24.37 |
|  | small-no-routines, gcc, mulx, builds | 21.85 | 21.13 | 111.3 | 29.52 | 123.7 | 29.69 | 21.09 |
|  | small-portable, gcc, portable, builds | 35.97 | 35.14 | 181.1 | 44.48 | 199.7 | 44.29 | 35.03 |
|  | small-portable, clang, portable, builds | 34.72 | 33.99 | 179.9 | 42.78 | 198 | 42.97 | 33.79 |
|  | small-portable, rustc, portable, builds | 40.98 | 40.21 | 201.4 | 48.89 | 222.5 | 48.19 | 39.99 |
|  | aws-lc, combs | – | 64.07 | – | – | – | – | – |
|  | comb-eight, gcc, mulx, combs | – | 23.04 | – | – | – | – | 23.04 |
|  | comb-fours, gcc, mulx, combs | – | 26 | – | – | – | – | 25.82 |
|  | comb-start, gcc, mulx, combs | – | 22.74 | – | – | – | – | 22.74 |
|  | comb-sums, gcc, mulx, combs | – | 22.71 | – | – | – | – | 22.62 |
|  | comb-top, gcc, mulx, combs | – | 22.26 | – | – | – | – | 22.25 |
|  | small, gcc, mulx, combs | – | 17.13 | – | – | – | – | 21.08 |
|  | small-no-routines, gcc, mulx, combs | – | 21.13 | – | – | – | – | 21.11 |
|  | aws-lc, keys | – | – | – | – | 245.3 | – | – |
|  | small, gcc, mulx, keys | – | – | – | – | 97.44 | 29.69 | – |
|  | aws-lc, three | 65.02 | – | 178.4 | 109.1 | 245.4 | – | – |
|  | small, gcc, mulx, three | 17.95 | – | 85.16 | 25.72 | 97.51 | 29.72 | 21.06 |
|  | small-go, go, avx2, three | 29.54 | – | 134.8 | 38.83 | 157.2 | 34.69 | 28.01 |
|  | aws-lc, go | 65.1 | – | 179 | 110 | 247 | – | – |
|  | small-go, go, avx2 | 29.6 | – | 135 | 39 | 156 | 35.1 | 28.1 |
|  | aws-lc, go-std | 65.1 | – | 179 | 110 | 246 | – | – |
|  | go, go-std | 194 | – | 654 | 305 | 912 | – | – |
| Ice Lake | small, gcc, ifma, alone | – | 6.447 | 34.31 | 7.839 | 38.47 | 9.55 | 7.424 |
|  | small-portable, gcc, portable, alone | – | 28.09 | 146 | 31.11 | 161.7 | 35.59 | 27.93 |
|  | aws-lc | 54.92 | – | 151.5 | 91.19 | 208.1 | – | – |
|  | small, gcc, ifma | 7.023 | – | 34.53 | 12.76 | 38.19 | 9.479 | 7.347 |
|  | small, rustc, ifma | 7.096 | – | 34.89 | 12.83 | 38.82 | 9.93 | 7.302 |
|  | aws-lc, builds | 54.92 | 54.51 | 151.5 | 91.25 | 208.1 | – | – |
|  | small, gcc, ifma, builds | 7.032 | 6.411 | 34.53 | 12.76 | 38.17 | 9.481 | 7.338 |
|  | small-avx2, gcc, avx2, builds | 16.71 | 15.92 | 84.61 | 23.53 | 93.68 | 21.02 | 15.87 |
|  | small-mulx-routines, gcc, mulx, builds | 15.07 | 14.42 | 79.56 | 21.91 | 90.63 | 24.42 | 17.34 |
|  | small-narrow, gcc, ifma128, builds | 12.72 | 12.11 | 57.03 | 18.66 | 62.83 | 14.82 | 12.08 |
|  | small-no-avx2, gcc, mulx, builds | 17.92 | 17.34 | 94.42 | 24.67 | 104.8 | 24.43 | 17.36 |
|  | small-no-ifma, gcc, mulx, builds | 17.91 | 17.34 | 94.42 | 24.67 | 104.8 | 24.43 | 17.35 |
|  | small-no-routines, gcc, ifma, builds | 7.952 | 7.353 | 34.52 | 13.59 | 38.17 | 9.479 | 7.342 |
|  | small-portable, gcc, portable, builds | 28.3 | 27.71 | 144.8 | 35.72 | 159.8 | 35.18 | 27.59 |
|  | small-portable, clang, portable, builds | 27.04 | 26.44 | 143.2 | 34.2 | 157.2 | 33.49 | 26.31 |
|  | small-portable, rustc, portable, builds | 32.89 | 32.31 | 159.7 | 39.95 | 177.2 | 39.74 | 32.1 |
|  | aws-lc, combs | – | 54.53 | – | – | – | – | – |
|  | comb-eight, gcc, ifma, combs | – | 7.35 | – | – | – | – | 7.341 |
|  | comb-fours, gcc, ifma, combs | – | 16.56 | – | – | – | – | 16.53 |
|  | comb-start, gcc, ifma, combs | – | 7.467 | – | – | – | – | 7.443 |
|  | comb-sums, gcc, ifma, combs | – | 9.263 | – | – | – | – | 9.16 |
|  | comb-top, gcc, ifma, combs | – | 7.27 | – | – | – | – | 7.223 |
|  | small, gcc, ifma, combs | – | 6.413 | – | – | – | – | 7.34 |
|  | small-no-routines, gcc, ifma, combs | – | 7.356 | – | – | – | – | 7.345 |
|  | aws-lc, keys | – | – | – | – | 208 | – | – |
|  | small, gcc, ifma, keys | – | – | – | – | 38.18 | 9.484 | – |
|  | aws-lc, three | 54.92 | – | 151.5 | 91.24 | 208.2 | – | – |
|  | small, gcc, ifma, three | 7.057 | – | 34.52 | 12.74 | 38.16 | 9.484 | 7.34 |
|  | small-go, go, ifma, three | 10.94 | – | 40.52 | 17.23 | 46.48 | 12.2 | 10.2 |
|  | aws-lc, go | 55.1 | – | 152 | 91.6 | 209 | – | – |
|  | small-go, go, ifma | 10.9 | – | 40.4 | 17.3 | 46.4 | 12.2 | 10.2 |
|  | aws-lc, go-std | 55.1 | – | 152 | 91.5 | 208 | – | – |
|  | go, go-std | 155 | – | 534 | 243 | 740 | – | – |
|  | aws-lc, ssbd | 55.1 | – | 152 | 91.6 | 209 | – | – |
|  | small-go, go, ifma, ssbd | 10.9 | – | 40.5 | 17.3 | 46.5 | 12.2 | 10.2 |
| Sapphire Rapids | small, gcc, ifma, alone | – | 6.57 | 41.76 | 7.562 | 47.28 | 9.883 | 7.602 |
|  | small-portable, gcc, portable, alone | – | 26.19 | 142.5 | 29.07 | 156.9 | 33.02 | 26.04 |
|  | aws-lc | 52.76 | – | 147 | 80.15 | 195 | – | – |
|  | small, gcc, ifma | 7.216 | – | 41.6 | 12.48 | 46.53 | 9.819 | 7.54 |
|  | small, rustc, ifma | 7.213 | – | 41.52 | 12.48 | 46.4 | 10 | 7.505 |
|  | aws-lc, builds | 52.72 | 52.37 | 147.2 | 80.41 | 195.7 | – | – |
|  | small, gcc, ifma, builds | 7.228 | 6.601 | 41.62 | 12.47 | 46.58 | 9.823 | 7.548 |
|  | small-avx2, gcc, avx2, builds | 18.8 | 18.14 | 102.6 | 26.21 | 112.6 | 23.76 | 18.14 |
|  | small-mulx-routines, gcc, mulx, builds | 15.3 | 14.67 | 83.16 | 21.74 | 94.58 | 25.19 | 17.59 |
|  | small-narrow, gcc, ifma128, builds | 12.79 | 12.23 | 61.22 | 18.42 | 67.43 | 15.17 | 12.2 |
|  | small-no-avx2, gcc, mulx, builds | 18.14 | 17.58 | 99.48 | 24.48 | 110.2 | 25.18 | 17.59 |
|  | small-no-fences, gcc, ifma, builds | 8.154 | 7.577 | 37.48 | 13.36 | 41.27 | 9.823 | 7.544 |
|  | small-no-ifma, gcc, mulx, builds | 18.13 | 17.58 | 99.47 | 24.48 | 110.2 | 25.18 | 17.6 |
|  | small-no-routines, gcc, ifma, builds | 8.149 | 7.575 | 47.26 | 13.37 | 51.96 | 9.822 | 7.544 |
|  | small-portable, gcc, portable, builds | 26.63 | 25.99 | 141.9 | 33.51 | 155.3 | 32.63 | 25.88 |
|  | small-portable, clang, portable, builds | 25.48 | 24.72 | 137.4 | 32.28 | 151.2 | 30.71 | 24.59 |
|  | small-portable, rustc, portable, builds | 28.95 | 28.11 | 141.2 | 35.59 | 155.6 | 33.68 | 27.93 |
|  | aws-lc, combs | – | 52.38 | – | – | – | – | – |
|  | comb-eight, gcc, ifma, combs | – | 7.578 | – | – | – | – | 7.546 |
|  | comb-fours, gcc, ifma, combs | – | 17.54 | – | – | – | – | 17.46 |
|  | comb-start, gcc, ifma, combs | – | 7.69 | – | – | – | – | 7.672 |
|  | comb-sums, gcc, ifma, combs | – | 9.83 | – | – | – | – | 9.734 |
|  | comb-top, gcc, ifma, combs | – | 7.537 | – | – | – | – | 7.509 |
|  | small, gcc, ifma, combs | – | 6.611 | – | – | – | – | 7.548 |
|  | small-no-routines, gcc, ifma, combs | – | 7.575 | – | – | – | – | 7.541 |
|  | aws-lc, keys | – | – | – | – | 195.2 | – | – |
|  | small, gcc, ifma, keys | – | – | – | – | 46.62 | 9.822 | – |
|  | aws-lc, three | 52.75 | – | 147.2 | 80.35 | 195.3 | – | – |
|  | small, gcc, ifma, three | 7.242 | – | 41.55 | 12.48 | 46.59 | 9.825 | 7.548 |
|  | small-go, go, ifma, three | 11.02 | – | 47.01 | 17.06 | 52.67 | 11.94 | 10.36 |
|  | aws-lc, go | 56.5 | – | 157 | 86.1 | 209 | – | – |
|  | small-go, go, ifma | 11.5 | – | 50.1 | 18.2 | 56.2 | 12.3 | 10.7 |
|  | aws-lc, go-std | 56.5 | – | 157 | 86.1 | 209 | – | – |
|  | go, go-std | 130 | – | 453 | 206 | 630 | – | – |
| Emerald Rapids | small, gcc, ifma, alone | – | 7.056 | 38.79 | 7.817 | 43.15 | 9.374 | 7.015 |
|  | small-portable, gcc, portable, alone | – | 26.29 | 142.7 | 29.1 | 157.2 | 33.13 | 26.19 |
|  | aws-lc | 52.9 | – | 147.6 | 80.88 | 196 | – | – |
|  | small, gcc, ifma | 7.506 | – | 38.77 | 12.37 | 42.53 | 9.237 | 6.88 |
|  | small, rustc, ifma | 7.518 | – | 39.14 | 12.38 | 43.08 | 9.472 | 6.823 |
|  | aws-lc, builds | 52.83 | 52.52 | 147.7 | 80.67 | 195.8 | – | – |
|  | small, gcc, ifma, builds | 7.462 | 6.909 | 38.72 | 12.37 | 42.48 | 9.229 | 6.879 |
|  | small-avx2, gcc, avx2, builds | 16.87 | 16.29 | 92.31 | 23.53 | 101.4 | 21.36 | 16.27 |
|  | small-mulx-routines, gcc, mulx, builds | 15.27 | 14.66 | 83.47 | 21.71 | 95.03 | 25.19 | 17.61 |
|  | small-narrow, gcc, ifma128, builds | 12.74 | 12.22 | 61.16 | 18.39 | 67.4 | 15.18 | 12.2 |
|  | small-no-avx2, gcc, mulx, builds | 18.1 | 17.6 | 99.59 | 24.47 | 110.3 | 25.19 | 17.61 |
|  | small-no-fences, gcc, ifma, builds | 7.643 | 7.091 | 37.59 | 12.49 | 41.38 | 9.394 | 7.055 |
|  | small-no-ifma, gcc, mulx, builds | 18.11 | 17.6 | 99.61 | 24.48 | 110.3 | 25.2 | 17.61 |
|  | small-no-routines, gcc, ifma, builds | 7.46 | 6.909 | 38.71 | 12.36 | 42.52 | 9.234 | 6.877 |
|  | small-no-wide, gcc, ifma, builds | 8.035 | 7.509 | 38.73 | 12.99 | 42.5 | 9.795 | 7.474 |
|  | small-portable, gcc, portable, builds | 26.69 | 26.03 | 141.8 | 33.52 | 155.3 | 32.72 | 25.93 |
|  | small-portable, clang, portable, builds | 25.4 | 24.66 | 137.8 | 32.12 | 150.3 | 30.53 | 24.53 |
|  | small-portable, rustc, portable, builds | 28.96 | 28.13 | 141.4 | 35.53 | 155.7 | 33.52 | 27.94 |
|  | aws-lc, combs | – | 52.45 | – | – | – | – | – |
|  | comb-eight, gcc, ifma, combs | – | 6.903 | – | – | – | – | 6.883 |
|  | comb-fours, gcc, ifma, combs | – | 17.05 | – | – | – | – | 16.97 |
|  | comb-start, gcc, ifma, combs | – | 7.062 | – | – | – | – | 7.048 |
|  | comb-sums, gcc, ifma, combs | – | 9.373 | – | – | – | – | 9.261 |
|  | comb-top, gcc, ifma, combs | – | 7.342 | – | – | – | – | 7.323 |
|  | small, gcc, ifma, combs | – | 6.906 | – | – | – | – | 6.879 |
|  | small-no-routines, gcc, ifma, combs | – | 6.903 | – | – | – | – | 6.875 |
|  | aws-lc, keys | – | – | – | – | 195.4 | – | – |
|  | small, gcc, ifma, keys | – | – | – | – | 42.48 | 9.231 | – |
|  | aws-lc, three | 52.85 | – | 147.7 | 80.61 | 195.6 | – | – |
|  | small, gcc, ifma, three | 7.523 | – | 38.78 | 12.36 | 42.49 | 9.231 | 6.88 |
|  | small-go, go, ifma, three | 10.71 | – | 41.99 | 16.49 | 47.39 | 11.65 | 10.08 |
|  | aws-lc, go | 51 | – | 141 | 78 | 191 | – | – |
|  | small-go, go, ifma | 9.97 | – | 40.7 | 15.7 | 46.1 | 11.1 | 9.28 |
|  | aws-lc, go-std | 51.1 | – | 141 | 78.2 | 193 | – | – |
|  | go, go-std | 119 | – | 410 | 192 | 576 | – | – |
|  | aws-lc, ssbd | 51 | – | 141 | 77.9 | 192 | – | – |
|  | small-go, go, ifma, ssbd | 9.97 | – | 40.7 | 15.7 | 46.2 | 11.1 | 9.31 |
| Granite Rapids | small, gcc, ifma, alone | – | 5.177 | 31.35 | 5.973 | 34.8 | 7.713 | 6.017 |
|  | small-portable, gcc, portable, alone | – | 20.87 | 113 | 23.17 | 124.4 | 26.1 | 20.74 |
|  | aws-lc | 42.9 | – | 118.2 | 65.19 | 159.1 | – | – |
|  | small, gcc, ifma | 5.645 | – | 31.62 | 9.893 | 34.65 | 7.681 | 5.967 |
|  | small, rustc, ifma | 5.619 | – | 31.78 | 9.86 | 35.04 | 7.934 | 5.923 |
|  | aws-lc, builds | 43.66 | 42.61 | 119 | 65.65 | 161 | – | – |
|  | small, gcc, ifma, builds | 5.667 | 5.181 | 31.59 | 9.893 | 34.71 | 7.689 | 5.994 |
|  | small-avx2, gcc, avx2, builds | 14.55 | 14.07 | 80.56 | 19.81 | 88.48 | 18.47 | 14.04 |
|  | small-mulx-routines, gcc, mulx, builds | 12.04 | 11.44 | 65.1 | 17.2 | 74.37 | 19.84 | 13.95 |
|  | small-narrow, gcc, ifma128, builds | 10.55 | 9.996 | 50.11 | 15.05 | 55.4 | 12.36 | 9.973 |
|  | small-no-avx2, gcc, mulx, builds | 14.59 | 13.94 | 78.1 | 19.63 | 86.84 | 19.85 | 13.96 |
|  | small-no-fences, gcc, ifma, builds | 6.441 | 5.992 | 29.74 | 10.48 | 32.82 | 7.691 | 5.993 |
|  | small-no-ifma, gcc, mulx, builds | 14.47 | 13.96 | 78.08 | 19.63 | 86.92 | 19.86 | 13.95 |
|  | small-no-routines, gcc, ifma, builds | 6.503 | 5.997 | 31.61 | 10.49 | 34.81 | 7.689 | 5.993 |
|  | small-portable, gcc, portable, builds | 21.52 | 20.81 | 113 | 27.1 | 124.1 | 25.94 | 20.66 |
|  | small-portable, clang, portable, builds | 20.5 | 19.81 | 109.9 | 25.93 | 120.7 | 24.72 | 19.67 |
|  | small-portable, rustc, portable, builds | 23.94 | 23.31 | 115.8 | 29.32 | 127.9 | 27.83 | 23.14 |
|  | aws-lc, combs | – | 42.63 | – | – | – | – | – |
|  | comb-eight, gcc, ifma, combs | – | 6 | – | – | – | – | 6.001 |
|  | comb-fours, gcc, ifma, combs | – | 14.06 | – | – | – | – | 13.99 |
|  | comb-start, gcc, ifma, combs | – | 6.086 | – | – | – | – | 6.085 |
|  | comb-sums, gcc, ifma, combs | – | 7.683 | – | – | – | – | 7.613 |
|  | comb-top, gcc, ifma, combs | – | 5.973 | – | – | – | – | 5.961 |
|  | small, gcc, ifma, combs | – | 5.188 | – | – | – | – | 5.997 |
|  | small-no-routines, gcc, ifma, combs | – | 6.002 | – | – | – | – | 6.002 |
|  | aws-lc, keys | – | – | – | – | 159.7 | – | – |
|  | small, gcc, ifma, keys | – | – | – | – | 34.6 | 7.677 | – |
|  | aws-lc, three | 42.92 | – | 118.7 | 65.55 | 159.8 | – | – |
|  | small, gcc, ifma, three | 5.656 | – | 31.59 | 9.891 | 34.65 | 7.717 | 5.984 |
|  | small-go, go, ifma, three | 7.774 | – | 34.81 | 12.65 | 38.86 | 8.459 | 7.269 |
|  | aws-lc, go | 43 | – | 118 | 65.5 | 160 | – | – |
|  | small-go, go, ifma | 8.19 | – | 36.7 | 13.4 | 41 | 8.94 | 7.67 |
|  | aws-lc, go-std | 43 | – | 119 | 65.6 | 160 | – | – |
|  | go, go-std | 98.5 | – | 339 | 159 | 473 | – | – |
|  | aws-lc, ssbd | 43 | – | 118 | 65.5 | 160 | – | – |
|  | small-go, go, ifma, ssbd | 8.22 | – | 36.7 | 13.3 | 40.9 | 8.95 | 7.67 |
| Zen 2 | small, gcc, avx2, alone | – | 19.35 | 101.4 | 21.04 | 70.94 | 25.38 | 18.84 |
|  | small-portable, gcc, portable, alone | – | 33.04 | 175.1 | 36.35 | 193.3 | 42.16 | 32.88 |
|  | aws-lc | 58.75 | – | 166.3 | 95.04 | 225.2 | – | – |
|  | small, gcc, avx2 | 20.19 | – | 101.4 | 26.64 | 69.93 | 25.44 | 18.97 |
|  | small, rustc, avx2 | 20.28 | – | 101.2 | 26.78 | 69.8 | 25.58 | 18.94 |
|  | aws-lc, builds | 58.78 | 58.28 | 166.3 | 95.27 | 225.2 | – | – |
|  | small, gcc, avx2, builds | 20.24 | 19.17 | 101.4 | 26.73 | 70.22 | 25.43 | 19.06 |
|  | small-avx2, gcc, avx2, builds | 20.2 | 19.17 | 105.5 | 26.7 | 117.2 | 25.44 | 19.07 |
|  | small-mulx-routines, gcc, mulx, builds | 18.99 | 17.88 | 100.8 | 25.86 | 115.1 | 30.57 | 20.57 |
|  | small-no-avx2, gcc, mulx, builds | 21.66 | 20.63 | 122.4 | 28.41 | 135.6 | 30.61 | 20.62 |
|  | small-no-routines, gcc, avx2, builds | 20.22 | 19.16 | 105.9 | 26.77 | 117.1 | 25.42 | 19.04 |
|  | small-portable, gcc, portable, builds | 33.63 | 32.59 | 173.6 | 41.62 | 191.1 | 41.77 | 32.47 |
|  | small-portable, clang, portable, builds | 31.45 | 30.45 | 166.7 | 39.37 | 182.9 | 38.82 | 30.32 |
|  | small-portable, rustc, portable, builds | 38.44 | 37.37 | 193.3 | 46.18 | 212.8 | 45.23 | 37.21 |
|  | aws-lc, combs | – | 58.6 | – | – | – | – | – |
|  | comb-eight, gcc, avx2, combs | – | 19.23 | – | – | – | – | 19.19 |
|  | comb-fours, gcc, avx2, combs | – | 37.76 | – | – | – | – | 37.62 |
|  | comb-start, gcc, avx2, combs | – | 19.74 | – | – | – | – | 19.65 |
|  | comb-sums, gcc, avx2, combs | – | 21.53 | – | – | – | – | 21.34 |
|  | comb-top, gcc, avx2, combs | – | 17.94 | – | – | – | – | 17.88 |
|  | small, gcc, avx2, combs | – | 19.23 | – | – | – | – | 19.13 |
|  | small-no-routines, gcc, avx2, combs | – | 19.24 | – | – | – | – | 19.16 |
|  | aws-lc, keys | – | – | – | – | 225.8 | – | – |
|  | small, gcc, avx2, keys | – | – | – | – | 70.28 | 25.48 | – |
|  | aws-lc, three | 58.8 | – | 166.3 | 95.14 | 225.8 | – | – |
|  | small, gcc, avx2, three | 20.2 | – | 101.4 | 26.68 | 70.13 | 25.44 | 19.07 |
|  | small-go, go, avx2, three | 23.46 | – | 115.5 | 30.43 | 129.8 | 27.49 | 22.11 |
|  | aws-lc, go | 58.5 | – | 166 | 95.1 | 225 | – | – |
|  | small-go, go, avx2 | 23.3 | – | 115 | 30.2 | 129 | 27.3 | 22 |
|  | aws-lc, go-std | 58.6 | – | 166 | 95.2 | 225 | – | – |
|  | go, go-std | 179 | – | 604 | 267 | 842 | – | – |
| Zen 3 | small, gcc, avx2, alone | – | 13.3 | 74.76 | 14.85 | 56.85 | 17.57 | 13.15 |
|  | small-portable, gcc, portable, alone | – | 27.62 | 148.4 | 30.33 | 164.3 | 35.72 | 27.47 |
|  | aws-lc | 51.48 | – | 143.9 | 84.08 | 197.1 | – | – |
|  | small, gcc, avx2 | 14.2 | – | 74.87 | 19.42 | 56.25 | 17.39 | 13.1 |
|  | small, rustc, avx2 | 14.24 | – | 74.98 | 19.43 | 56.21 | 17.4 | 13.09 |
|  | aws-lc, builds | 51.49 | 51.01 | 143.7 | 84.18 | 197.4 | – | – |
|  | small, gcc, avx2, builds | 14.48 | 13.35 | 77.11 | 19.7 | 56.25 | 17.67 | 13.39 |
|  | small-avx2, gcc, avx2, builds | 14.5 | 13.36 | 77.17 | 19.7 | 82.1 | 17.66 | 13.39 |
|  | small-mulx-routines, gcc, mulx, builds | 15.86 | 14.75 | 83.79 | 21.39 | 95.27 | 25.15 | 16.95 |
|  | small-no-avx2, gcc, mulx, builds | 17.95 | 16.95 | 100.5 | 23.34 | 111 | 25.15 | 16.95 |
|  | small-no-routines, gcc, avx2, builds | 14.48 | 13.35 | 77.13 | 19.67 | 82.05 | 17.64 | 13.38 |
|  | small-portable, gcc, portable, builds | 28.29 | 27.33 | 147.6 | 34.71 | 162.3 | 35.4 | 27.19 |
|  | small-portable, clang, portable, builds | 29.26 | 28.29 | 163.6 | 35.47 | 179.4 | 37.44 | 28.15 |
|  | small-portable, rustc, portable, builds | 29.42 | 28.43 | 154.5 | 35.56 | 169 | 34.64 | 28.28 |
|  | aws-lc, combs | – | 50.99 | – | – | – | – | – |
|  | comb-eight, gcc, avx2, combs | – | 13.08 | – | – | – | – | 13.1 |
|  | comb-fours, gcc, avx2, combs | – | 26.53 | – | – | – | – | 26.37 |
|  | comb-start, gcc, avx2, combs | – | 13.48 | – | – | – | – | 13.4 |
|  | comb-sums, gcc, avx2, combs | – | 15.04 | – | – | – | – | 14.94 |
|  | comb-top, gcc, avx2, combs | – | 12.22 | – | – | – | – | 12.23 |
|  | small, gcc, avx2, combs | – | 13.06 | – | – | – | – | 13.1 |
|  | small-no-routines, gcc, avx2, combs | – | 13.08 | – | – | – | – | 13.1 |
|  | aws-lc, keys | – | – | – | – | 197.2 | – | – |
|  | small, gcc, avx2, keys | – | – | – | – | 56.23 | 17.4 | – |
|  | aws-lc, three | 51.49 | – | 143.9 | 84.12 | 197.5 | – | – |
|  | small, gcc, avx2, three | 14.19 | – | 74.87 | 19.41 | 56.24 | 17.4 | 13.09 |
|  | small-go, go, avx2, three | 16.11 | – | 77.42 | 21.32 | 86.84 | 18.71 | 15.01 |
|  | aws-lc, go | 57.4 | – | 159 | 93.7 | 219 | – | – |
|  | small-go, go, avx2 | 18 | – | 86.1 | 23.9 | 96.8 | 20.9 | 16.8 |
|  | aws-lc, go-std | 57.3 | – | 159 | 93.6 | 218 | – | – |
|  | go, go-std | 143 | – | 490 | 228 | 693 | – | – |
| Zen 4 | small, gcc, ifma, alone | – | 5.091 | 30.04 | 5.853 | 33.42 | 7.746 | 6.014 |
|  | small-portable, gcc, portable, alone | – | 26.23 | 145.9 | 28.83 | 159.8 | 34.46 | 26.01 |
|  | aws-lc | 48.24 | – | 135.6 | 79.09 | 186.9 | – | – |
|  | small, gcc, ifma | 6.259 | – | 30.77 | 10.24 | 33.01 | 7.663 | 5.976 |
|  | small, rustc, ifma | 6.255 | – | 31.11 | 10.25 | 33.57 | 8.008 | 5.973 |
|  | aws-lc, builds | 48.27 | 47.83 | 134.7 | 79.14 | 187 | – | – |
|  | small, gcc, ifma, builds | 6.284 | 5.126 | 30.89 | 10.27 | 33.12 | 7.674 | 5.99 |
|  | small-avx2, gcc, avx2, builds | 13.11 | 11.95 | 70.04 | 17.95 | 76.8 | 16.18 | 11.9 |
|  | small-mulx-routines, gcc, mulx, builds | 15.24 | 14.11 | 79.3 | 20.31 | 90.11 | 23.73 | 15.96 |
|  | small-narrow, gcc, ifma128, builds | 11.25 | 10.1 | 50.62 | 15.75 | 54.69 | 12.04 | 10.07 |
|  | small-no-avx2, gcc, mulx, builds | 17.03 | 15.96 | 95.5 | 22 | 105.3 | 23.73 | 15.97 |
|  | small-no-ifma, gcc, avx2, builds | 13.07 | 11.94 | 69.97 | 17.94 | 76.83 | 16.18 | 11.89 |
|  | small-no-routines, gcc, ifma, builds | 7.141 | 6.025 | 30.9 | 11.04 | 33.08 | 7.673 | 5.99 |
|  | small-portable, gcc, portable, builds | 26.96 | 25.88 | 143.9 | 32.85 | 158 | 34.07 | 25.76 |
|  | small-portable, clang, portable, builds | 27.82 | 26.74 | 154.9 | 33.5 | 169.8 | 35.64 | 26.62 |
|  | small-portable, rustc, portable, builds | 28.55 | 27.45 | 149.1 | 34.19 | 163 | 33.5 | 27.3 |
|  | aws-lc, combs | – | 47.83 | – | – | – | – | – |
|  | comb-eight, gcc, ifma, combs | – | 6.004 | – | – | – | – | 5.972 |
|  | comb-fours, gcc, ifma, combs | – | 14.46 | – | – | – | – | 14.4 |
|  | comb-start, gcc, ifma, combs | – | 6.109 | – | – | – | – | 6.072 |
|  | comb-sums, gcc, ifma, combs | – | 7.718 | – | – | – | – | 7.617 |
|  | comb-top, gcc, ifma, combs | – | 5.86 | – | – | – | – | 5.799 |
|  | small, gcc, ifma, combs | – | 5.095 | – | – | – | – | 5.972 |
|  | small-no-routines, gcc, ifma, combs | – | 6.003 | – | – | – | – | 5.977 |
|  | aws-lc, keys | – | – | – | – | 186.9 | – | – |
|  | small, gcc, ifma, keys | – | – | – | – | 33 | 7.666 | – |
|  | aws-lc, three | 48.27 | – | 135.6 | 79.15 | 187 | – | – |
|  | small, gcc, ifma, three | 6.261 | – | 30.74 | 10.25 | 33 | 7.664 | 5.975 |
|  | small-go, go, ifma, three | 8.498 | – | 34.73 | 13.14 | 39.16 | 9.378 | 7.85 |
|  | aws-lc, go | 51.8 | – | 146 | 85 | 202 | – | – |
|  | small-go, go, ifma | 9.1 | – | 37.2 | 14.1 | 42 | 9.99 | 8.41 |
|  | aws-lc, go-std | 51.7 | – | 146 | 85 | 202 | – | – |
|  | go, go-std | 134 | – | 459 | 209 | 642 | – | – |
| Zen 5 | small, gcc, ifma, alone | – | 3.54 | 19.14 | 4.01 | 21.2 | 4.553 | 3.453 |
|  | small-portable, gcc, portable, alone | – | 16.92 | 91.06 | 18.74 | 100.4 | 21.43 | 16.75 |
|  | aws-lc | 33.19 | – | 90.55 | 53.59 | 124.1 | – | – |
|  | small, gcc, ifma | 4.068 | – | 19.47 | 6.981 | 20.96 | 4.509 | 3.414 |
|  | small, rustc, ifma | 4.071 | – | 19.79 | 6.97 | 21.37 | 4.718 | 3.394 |
|  | aws-lc, builds | 33.21 | 32.87 | 90.82 | 53.84 | 124.7 | – | – |
|  | small, gcc, ifma, builds | 4.033 | 3.44 | 19.5 | 6.971 | 20.97 | 4.504 | 3.415 |
|  | small-avx2, gcc, avx2, builds | 10.19 | 9.564 | 59.25 | 13.5 | 64.86 | 13.13 | 9.535 |
|  | small-mulx-routines, gcc, mulx, builds | 9.478 | 8.881 | 49.82 | 13.03 | 57.04 | 15.9 | 10.59 |
|  | small-narrow, gcc, ifma128, builds | 8.399 | 7.817 | 41.29 | 11.57 | 45.19 | 9.633 | 7.801 |
|  | small-no-avx2, gcc, mulx, builds | 11.17 | 10.58 | 64.14 | 14.6 | 70.99 | 15.9 | 10.58 |
|  | small-no-ifma, gcc, avx2, builds | 10.2 | 9.565 | 59.25 | 13.51 | 64.92 | 13.12 | 9.547 |
|  | small-no-routines, gcc, ifma, builds | 4.028 | 3.436 | 19.46 | 6.955 | 20.96 | 4.509 | 3.413 |
|  | small-no-wide, gcc, ifma, builds | 5.066 | 4.474 | 24.76 | 8.004 | 26.95 | 6.004 | 4.45 |
|  | small-portable, gcc, portable, builds | 17.4 | 16.8 | 91.05 | 21.68 | 99.85 | 21.34 | 16.7 |
|  | small-portable, clang, portable, builds | 16.05 | 15.45 | 85.28 | 20.25 | 93.27 | 19.41 | 15.37 |
|  | small-portable, rustc, portable, builds | 19.2 | 18.58 | 95.25 | 23.38 | 105.3 | 22.85 | 18.51 |
|  | aws-lc, combs | – | 32.94 | – | – | – | – | – |
|  | comb-eight, gcc, ifma, combs | – | 3.442 | – | – | – | – | 3.423 |
|  | comb-fours, gcc, ifma, combs | – | 10.94 | – | – | – | – | 10.87 |
|  | comb-start, gcc, ifma, combs | – | 3.558 | – | – | – | – | 3.537 |
|  | comb-sums, gcc, ifma, combs | – | 5.413 | – | – | – | – | 5.351 |
|  | comb-top, gcc, ifma, combs | – | 3.999 | – | – | – | – | 3.962 |
|  | small, gcc, ifma, combs | – | 3.448 | – | – | – | – | 3.421 |
|  | small-no-routines, gcc, ifma, combs | – | 3.451 | – | – | – | – | 3.423 |
|  | aws-lc, keys | – | – | – | – | 124.6 | – | – |
|  | small, gcc, ifma, keys | – | – | – | – | 21.01 | 4.514 | – |
|  | aws-lc, three | 33.3 | – | 90.78 | 53.88 | 124 | – | – |
|  | small, gcc, ifma, three | 4.08 | – | 19.48 | 6.977 | 20.97 | 4.507 | 3.414 |
|  | small-go, go, ifma, three | 5.644 | – | 26.99 | 8.997 | 29.75 | 6.148 | 5.147 |
|  | aws-lc, go | 36 | – | 98.2 | 58.7 | 134 | – | – |
|  | small-go, go, ifma | 6.12 | – | 29.2 | 9.71 | 32.2 | 6.66 | 5.57 |
|  | aws-lc, go-std | 36 | – | 98.8 | 58.4 | 135 | – | – |
|  | go, go-std | 90.3 | – | 305 | 142 | 427 | – | – |
| Neoverse N1 | small, gcc, neon, alone | – | 30.76 | 168.2 | 33.49 | 187.6 | 40.73 | 30.61 |
|  | small-portable, gcc, portable, alone | – | 93.36 | 556.3 | 99.19 | 617.6 | 130.2 | 92.91 |
|  | aws-lc | 105.4 | – | 312.4 | 209.1 | 455 | – | – |
|  | small, gcc, neon | 31.61 | – | 168.3 | 39.72 | 186.8 | 40.56 | 30.55 |
|  | small, rustc, neon | 31.55 | – | 167.6 | 39.76 | 185.5 | 39.49 | 30.52 |
|  | aws-lc, builds | 105.4 | 104.9 | 312.6 | 209.2 | 455.4 | – | – |
|  | small, gcc, neon, builds | 31.54 | 30.68 | 168.4 | 39.76 | 187 | 40.58 | 30.55 |
|  | small-portable, gcc, portable, builds | 93.88 | 93.01 | 556.4 | 105.2 | 617.5 | 129.9 | 92.55 |
|  | small-portable, clang, portable, builds | 78.66 | 77.75 | 461.8 | 89.99 | 511.3 | 107.1 | 77.37 |
|  | small-portable, rustc, portable, builds | 89.99 | 89.11 | 490.3 | 101 | 541.9 | 112.5 | 88.7 |
|  | aws-lc, combs | – | 105 | – | – | – | – | – |
|  | comb-eight, gcc, neon, combs | – | 31.51 | – | – | – | – | 31.42 |
|  | comb-fours, gcc, neon, combs | – | 41.19 | – | – | – | – | 40.92 |
|  | comb-start, gcc, neon, combs | – | 31.48 | – | – | – | – | 31.38 |
|  | comb-sums, gcc, neon, combs | – | 32.59 | – | – | – | – | 32.33 |
|  | comb-top, gcc, neon, combs | – | 30.64 | – | – | – | – | 30.54 |
|  | small, gcc, neon, combs | – | 30.67 | – | – | – | – | 30.55 |
|  | aws-lc, keys | – | – | – | – | 455.1 | – | – |
|  | small, gcc, neon, keys | – | – | – | – | 186.9 | 40.55 | – |
|  | aws-lc, three | 105.4 | – | 312.6 | 209.3 | 455.4 | – | – |
|  | small, gcc, neon, three | 31.57 | – | 168.5 | 39.78 | 187.1 | 40.6 | 30.57 |
|  | small-go, go, neon, three | 46.32 | – | 267.7 | 58.86 | 298.7 | 65.46 | 44.5 |
|  | aws-lc, go | 105 | – | 313 | 209 | 455 | – | – |
|  | small-go, go, neon | 46.2 | – | 268 | 58.7 | 298 | 64.7 | 44.5 |
|  | aws-lc, go-std | 105 | – | 313 | 209 | 455 | – | – |
|  | go, go-std | 368 | – | 1290 | 550 | 1760 | – | – |
| Neoverse V1 | small, gcc, words, alone | – | 17.68 | 91.75 | 19.41 | 104.5 | 26.44 | 17.62 |
|  | small-portable, gcc, portable, alone | – | 52.41 | 316.4 | 55.5 | 349.7 | 71.82 | 52.14 |
|  | aws-lc | 65.44 | – | 193.6 | 105.6 | 260.5 | – | – |
|  | small, gcc, words | 18.63 | – | 91.74 | 22.32 | 103.6 | 26.29 | 17.64 |
|  | small, rustc, words | 18.56 | – | 91.83 | 22.34 | 103.6 | 26.21 | 17.56 |
|  | aws-lc, builds | 65.43 | 64.78 | 193.7 | 105.6 | 260.9 | – | – |
|  | small, gcc, words, builds | 18.51 | 17.74 | 91.55 | 22.31 | 103.6 | 26.31 | 17.68 |
|  | small-no-dit, gcc, words, builds | 18.51 | 17.72 | 91.55 | 22.3 | 103.6 | 26.3 | 17.66 |
|  | small-no-pairs, gcc, neon, builds | 22.94 | 22.15 | 127.9 | 26.61 | 141 | 29.1 | 22.08 |
|  | small-no-routines, gcc, words, builds | 18.51 | 17.72 | 91.5 | 22.3 | 103.6 | 26.3 | 17.66 |
|  | small-portable, gcc, portable, builds | 53.12 | 52.27 | 316.2 | 58.29 | 350.2 | 71.71 | 51.98 |
|  | small-portable, clang, portable, builds | 31.94 | 31.11 | 168.5 | 37.19 | 185.2 | 38.82 | 30.92 |
|  | small-portable, rustc, portable, builds | 45.81 | 45 | 214.5 | 50.97 | 236.4 | 49.27 | 44.79 |
|  | aws-lc, combs | – | 64.78 | – | – | – | – | – |
|  | comb-eight, gcc, words, combs | – | 19.4 | – | – | – | – | 19.36 |
|  | comb-fours, gcc, words, combs | – | 24.8 | – | – | – | – | 24.66 |
|  | comb-start, gcc, words, combs | – | 19.07 | – | – | – | – | 19.05 |
|  | comb-sums, gcc, words, combs | – | 19.54 | – | – | – | – | 19.39 |
|  | comb-top, gcc, words, combs | – | 18.57 | – | – | – | – | 18.57 |
|  | small, gcc, words, combs | – | 17.74 | – | – | – | – | 17.68 |
|  | small-no-routines, gcc, words, combs | – | 17.72 | – | – | – | – | 17.69 |
|  | aws-lc, keys | – | – | – | – | 260.6 | – | – |
|  | small, gcc, words, keys | – | – | – | – | 103.5 | 26.28 | – |
|  | aws-lc, three | 65.37 | – | 193.7 | 105.5 | 260.7 | – | – |
|  | small, gcc, words, three | 18.58 | – | 91.5 | 22.34 | 103.5 | 26.38 | 17.6 |
|  | small-go, go, neon, three | 22.95 | – | 112.4 | 27.24 | 124 | 28.04 | 21.1 |
|  | aws-lc, go | 65.4 | – | 194 | 106 | 260 | – | – |
|  | small-go, go, neon | 22.9 | – | 112 | 27.2 | 124 | 28 | 21.2 |
|  | aws-lc, go-std | 65.4 | – | 194 | 105 | 261 | – | – |
|  | go, go-std | 162 | – | 522 | 249 | 738 | – | – |
| Neoverse V2 | small, gcc, sve, alone | – | 11.03 | 61.73 | 12.58 | 71.05 | 16.41 | 12.59 |
|  | small-portable, gcc, portable, alone | – | 44.79 | 267.9 | 47.35 | 295.8 | 60.71 | 44.54 |
|  | aws-lc | 58.47 | – | 167.6 | 87.05 | 220.7 | – | – |
|  | small, gcc, sve | 11.66 | – | 62.21 | 15.14 | 70.9 | 16.34 | 12.6 |
|  | small, rustc, sve | 11.65 | – | 62.05 | 15.16 | 70.87 | 15.67 | 12.58 |
|  | aws-lc, builds | 58.48 | 57.75 | 167.7 | 87.14 | 220.9 | – | – |
|  | small, gcc, sve, builds | 11.62 | 11.11 | 62.23 | 15.2 | 70.89 | 16.3 | 12.62 |
|  | small-no-dit, gcc, sve, builds | 11.64 | 11.12 | 62.24 | 15.19 | 70.96 | 16.36 | 12.63 |
|  | small-no-pairs, gcc, neon, builds | 19.39 | 18.89 | 116.2 | 22.75 | 128 | 25.49 | 18.86 |
|  | small-no-routines, gcc, sve, builds | 13.12 | 12.67 | 71.85 | 16.75 | 78.94 | 16.29 | 12.62 |
|  | small-no-sve2, gcc, words, builds | 14.71 | 14.25 | 84.74 | 18.2 | 94.4 | 21.55 | 14.21 |
|  | small-portable, gcc, portable, builds | 45.06 | 44.42 | 267.3 | 49.71 | 295.7 | 60.51 | 44.22 |
|  | small-portable, clang, portable, builds | 27.46 | 27.35 | 146.5 | 32.14 | 160.4 | 33.36 | 27.02 |
|  | small-portable, rustc, portable, builds | 38.85 | 38.33 | 183.6 | 43.5 | 202.1 | 41.66 | 38.16 |
|  | aws-lc, combs | – | 57.76 | – | – | – | – | – |
|  | comb-eight, gcc, sve, combs | – | 13 | – | – | – | – | 12.97 |
|  | comb-fours, gcc, sve, combs | – | 17.62 | – | – | – | – | 17.52 |
|  | comb-start, gcc, sve, combs | – | 12.9 | – | – | – | – | 12.86 |
|  | comb-sums, gcc, sve, combs | – | 13.51 | – | – | – | – | 13.4 |
|  | comb-top, gcc, sve, combs | – | 12.6 | – | – | – | – | 12.56 |
|  | small, gcc, sve, combs | – | 11 | – | – | – | – | 12.57 |
|  | small-no-routines, gcc, sve, combs | – | 12.6 | – | – | – | – | 12.56 |
|  | aws-lc, keys | – | – | – | – | 220.7 | – | – |
|  | small, gcc, sve, keys | – | – | – | – | 70.85 | 16.33 | – |
|  | aws-lc, three | 58.48 | – | 167.7 | 87.12 | 220.8 | – | – |
|  | small, gcc, sve, three | 11.73 | – | 62.14 | 15.11 | 70.91 | 16.31 | 12.56 |
|  | small-go, go, sve2, three | 17.15 | – | 85.25 | 20.93 | 94.35 | 21.77 | 16.24 |
|  | aws-lc, go | 54.6 | – | 157 | 81.3 | 206 | – | – |
|  | small-go, go, sve2 | 16 | – | 79.2 | 19.5 | 88 | 20.3 | 15.2 |
|  | aws-lc, go-std | 54.6 | – | 157 | 81.4 | 206 | – | – |
|  | go, go-std | 127 | – | 414 | 193 | 582 | – | – |
| Neoverse N3 | small, gcc, sve, alone | – | 13.39 | 78.83 | 14.81 | 88.74 | 20.68 | 15.48 |
|  | small-portable, gcc, portable, alone | – | 42.65 | 249.8 | 45.05 | 276.5 | 56.94 | 42.44 |
|  | aws-lc | 58.5 | – | 167.2 | 88.61 | 222.1 | – | – |
|  | small, gcc, sve | 13.92 | – | 79.17 | 16.99 | 88.56 | 20.57 | 15.51 |
|  | small, rustc, sve | 13.93 | – | 78.91 | 16.97 | 87.99 | 19.94 | 15.44 |
|  | aws-lc, builds | 58.51 | 57.96 | 167.2 | 88.72 | 222.3 | – | – |
|  | small, gcc, sve, builds | 13.86 | 13.46 | 79.11 | 16.99 | 88.55 | 20.55 | 15.51 |
|  | small-no-dit, gcc, sve, builds | 13.88 | 13.47 | 79.16 | 17.02 | 88.65 | 20.63 | 15.53 |
|  | small-no-pairs, gcc, neon, builds | 20.32 | 19.88 | 119.7 | 23.17 | 132.3 | 27.01 | 19.86 |
|  | small-no-routines, gcc, sve, builds | 15.99 | 15.53 | 79.12 | 18.88 | 88.56 | 20.56 | 15.51 |
|  | small-no-sve2, gcc, words, builds | 16.45 | 16 | 97.95 | 19.42 | 109.1 | 24.6 | 15.96 |
|  | small-portable, gcc, portable, builds | 43.07 | 42.58 | 249.7 | 47.14 | 276 | 56.83 | 42.39 |
|  | small-portable, clang, portable, builds | 26.76 | 26.25 | 137.6 | 30.88 | 151.5 | 31.9 | 26.12 |
|  | small-portable, rustc, portable, builds | 34.87 | 34.38 | 173.1 | 38.87 | 190.7 | 39.17 | 34.19 |
|  | aws-lc, combs | – | 57.95 | – | – | – | – | – |
|  | comb-eight, gcc, sve, combs | – | 16.03 | – | – | – | – | 16.02 |
|  | comb-fours, gcc, sve, combs | – | 21.65 | – | – | – | – | 21.53 |
|  | comb-start, gcc, sve, combs | – | 15.95 | – | – | – | – | 15.92 |
|  | comb-sums, gcc, sve, combs | – | 16.68 | – | – | – | – | 16.58 |
|  | comb-top, gcc, sve, combs | – | 15.54 | – | – | – | – | 15.52 |
|  | small, gcc, sve, combs | – | 13.46 | – | – | – | – | 15.51 |
|  | small-no-routines, gcc, sve, combs | – | 15.54 | – | – | – | – | 15.52 |
|  | aws-lc, keys | – | – | – | – | 222 | – | – |
|  | small, gcc, sve, keys | – | – | – | – | 88.54 | 20.55 | – |
|  | aws-lc, three | 58.52 | – | 167.2 | 88.69 | 222.3 | – | – |
|  | small, gcc, sve, three | 13.86 | – | 79.13 | 17 | 88.54 | 20.55 | 15.51 |
|  | small-go, go, sve2, three | 18.63 | – | 90.76 | 22.02 | 100.3 | 23.06 | 17.76 |
|  | aws-lc, go | 58.5 | – | 167 | 88.7 | 223 | – | – |
|  | small-go, go, sve2 | 18.9 | – | 90.8 | 22 | 100 | 23.1 | 17.8 |
|  | aws-lc, go-std | 58.5 | – | 167 | 88.8 | 223 | – | – |
|  | go, go-std | 128 | – | 424 | 197 | 588 | – | – |
| Apple M2 | aws-lc | 39.62 | – | 117 | 66.48 | 161.7 | – | – |
|  | small, clang, words | 7.65 | – | 55.49 | 9.53 | 62.44 | 14.17 | – |
|  | small-no-pairs, clang, neon | 15.7 | – | 97.71 | 17.12 | 110 | 20.14 | – |
|  | small-no-routines, clang, words | 9.98 | – | 54.89 | 12.24 | 62.15 | 14.18 | – |
|  | small-portable, clang, portable | 17.36 | – | 93.17 | 19.84 | 104.5 | 21.29 | – |
| Apple M2 efficiency cores | aws-lc | 88.21 | – | 286 | 153.6 | 378.6 | – | – |
|  | small, clang, words | 19.56 | – | 141.4 | 22.86 | 163.2 | 38.09 | – |
|  | small-no-pairs, clang, neon | 30.67 | – | 182.4 | 33.92 | 210.8 | 40.26 | – |
|  | small-no-routines, clang, words | 25.91 | – | 142.5 | 28.83 | 162.4 | 38.1 | – |
|  | small-portable, clang, portable | 43.69 | – | 228.4 | 48.94 | 261.5 | 54.79 | – |
| Apple M4 | aws-lc | 27.84 | – | 70.39 | 46.34 | 103.8 | – | – |
|  | small, clang, words | 5.72 | – | 36.54 | 6.915 | 40.47 | 10.11 | – |
|  | small-no-pairs, clang, neon | 9.73 | – | 53.8 | 10.82 | 59.06 | 11.97 | – |
|  | small-no-routines, clang, words | 7.48 | – | 42.41 | 8.785 | 46.67 | 10.11 | – |
|  | small-portable, clang, portable | 12.04 | – | 63.65 | 13.91 | 70.03 | 14.48 | – |
| Apple M4 efficiency cores | aws-lc | 69.3 | – | 217.3 | 112.2 | 288.9 | – | – |
|  | small, clang, words | 14.07 | – | 123.8 | 16.66 | 134.8 | 27.79 | – |
|  | small-no-pairs, clang, neon | 23.62 | – | 140.1 | 26.09 | 154.6 | 30.55 | – |
|  | small-no-routines, clang, words | 19.05 | – | 106.1 | 21.53 | 118.8 | 27.82 | – |
|  | small-portable, clang, portable | 33.36 | – | 183.8 | 37.58 | 202.8 | 43.27 | – |

### P-521

| | | keygen | mul_base | ecdh | sign | verify | verify, per-key tables | ecdh, stored peer tables |
|---|---|--:|--:|--:|--:|--:|--:|--:|
| Cascade Lake | small, gcc, mulx, alone | – | 33.05 | 146.3 | 36.98 | 170.1 | 48.97 | 33.08 |
|  | small-portable, gcc, portable, alone | – | 59.3 | 281.3 | 64.42 | 311.1 | 66.91 | 59.13 |
|  | aws-lc | 96.25 | – | 247.4 | 215.9 | 406.8 | – | – |
|  | small, gcc, mulx | 33.89 | – | 146 | 43.1 | 169.2 | 48.74 | 32.87 |
|  | small, rustc, mulx | 33.87 | – | 145.8 | 43.14 | 166.8 | 44.17 | 32.81 |
|  | aws-lc, builds | 96.25 | 95.28 | 247.5 | 216 | 406.9 | – | – |
|  | small, gcc, mulx, builds | 33.88 | 32.9 | 146 | 43.12 | 169.2 | 48.76 | 32.87 |
|  | small-avx2, gcc, avx2, builds | 30.6 | 29.44 | 171.6 | 41.08 | 186.7 | 38.15 | 29.39 |
|  | small-no-routines, gcc, mulx, builds | 33.88 | 32.91 | 171.8 | 43.12 | 192.2 | 48.76 | 32.87 |
|  | small-portable, gcc, portable, builds | 60.07 | 59.1 | 280.6 | 70.56 | 309.7 | 66.57 | 58.81 |
|  | small-portable, clang, portable, builds | 59.82 | 58.84 | 294.6 | 69.83 | 325.2 | 68.6 | 58.59 |
|  | small-portable, rustc, portable, builds | 73.66 | 72.65 | 348.2 | 83.57 | 382.3 | 78.22 | 72.33 |
|  | aws-lc, combs | – | 95.29 | – | – | – | – | – |
|  | comb-eight, gcc, mulx, combs | – | 34.35 | – | – | – | – | 34.31 |
|  | comb-fours, gcc, mulx, combs | – | 38.01 | – | – | – | – | 37.96 |
|  | comb-start, gcc, mulx, combs | – | 36.04 | – | – | – | – | 35.99 |
|  | comb-sums, gcc, mulx, combs | – | 35.33 | – | – | – | – | 35.23 |
|  | comb-top, gcc, mulx, combs | – | 32.71 | – | – | – | – | 32.67 |
|  | small, gcc, mulx, combs | – | 32.88 | – | – | – | – | 32.87 |
|  | small-no-routines, gcc, mulx, combs | – | 32.88 | – | – | – | – | 32.86 |
|  | aws-lc, keys | – | – | – | – | 406.9 | – | – |
|  | small, gcc, mulx, keys | – | – | – | – | 169.2 | 48.73 | – |
|  | aws-lc, three | 96.25 | – | 247.6 | 216 | 406.8 | – | – |
|  | small, gcc, mulx, three | 33.89 | – | 146.1 | 43.12 | 169.3 | 48.8 | 32.88 |
|  | small-go, go, avx2, three | 43.75 | – | 210.4 | 54.74 | 244.1 | 52.09 | 41.78 |
|  | aws-lc, go | 96.4 | – | 248 | 217 | 409 | – | – |
|  | small-go, go, avx2 | 43.8 | – | 211 | 54.9 | 243 | 53.5 | 41.9 |
|  | aws-lc, go-std | 96.3 | – | 248 | 216 | 409 | – | – |
|  | go, go-std | 568 | – | 2050 | 848 | 2820 | – | – |
| Ice Lake | small, gcc, ifma, alone | – | 12.15 | 56.89 | 14.12 | 63.08 | 14.81 | 12.18 |
|  | small-portable, gcc, portable, alone | – | 44.91 | 214.4 | 49.37 | 237.4 | 51.5 | 44.79 |
|  | aws-lc | 81.86 | – | 221.2 | 173.6 | 345.8 | – | – |
|  | small, gcc, ifma | 12.83 | – | 57.25 | 19.61 | 63.1 | 14.56 | 12.03 |
|  | small, rustc, ifma | 12.84 | – | 57.87 | 19.64 | 64.14 | 15.3 | 11.98 |
|  | aws-lc, builds | 81.86 | 81.5 | 221.1 | 173.7 | 345.7 | – | – |
|  | small, gcc, ifma, builds | 12.83 | 12.03 | 57.28 | 19.6 | 63.05 | 14.56 | 12.02 |
|  | small-avx2, gcc, avx2, builds | 20.9 | 20.11 | 117.7 | 28.8 | 128.7 | 25.87 | 20.1 |
|  | small-mulx-routines, gcc, mulx, builds | 27.64 | 26.91 | 120.8 | 35.7 | 139.5 | 39.05 | 26.89 |
|  | small-narrow, gcc, ifma128, builds | 20.78 | 19.98 | 92.73 | 27.66 | 102.1 | 22.6 | 19.97 |
|  | small-no-avx2, gcc, mulx, builds | 27.67 | 26.92 | 139.3 | 35.7 | 155.9 | 39.05 | 26.91 |
|  | small-no-ifma, gcc, mulx, builds | 27.66 | 26.9 | 139.3 | 35.7 | 155.9 | 39.05 | 26.9 |
|  | small-no-routines, gcc, ifma, builds | 12.82 | 12.02 | 57.28 | 19.59 | 63 | 14.57 | 12.02 |
|  | small-portable, gcc, portable, builds | 45.19 | 44.36 | 212.5 | 54.28 | 234.7 | 50.83 | 44.19 |
|  | small-portable, clang, portable, builds | 44.44 | 43.69 | 218.4 | 53.33 | 240.6 | 50.12 | 43.48 |
|  | small-portable, rustc, portable, builds | 51.09 | 50.28 | 245.6 | 59.84 | 269.5 | 53.8 | 50.07 |
|  | aws-lc, combs | – | 81.47 | – | – | – | – | – |
|  | comb-eight, gcc, ifma, combs | – | 12.04 | – | – | – | – | 12.01 |
|  | comb-fours, gcc, ifma, combs | – | 28.58 | – | – | – | – | 28.57 |
|  | comb-start, gcc, ifma, combs | – | 12.26 | – | – | – | – | 12.26 |
|  | comb-sums, gcc, ifma, combs | – | 17.3 | – | – | – | – | 17.21 |
|  | comb-top, gcc, ifma, combs | – | 13.33 | – | – | – | – | 13.28 |
|  | small, gcc, ifma, combs | – | 12.04 | – | – | – | – | 12.03 |
|  | small-no-routines, gcc, ifma, combs | – | 12.03 | – | – | – | – | 12.03 |
|  | aws-lc, keys | – | – | – | – | 345.5 | – | – |
|  | small, gcc, ifma, keys | – | – | – | – | 63.06 | 14.55 | – |
|  | aws-lc, three | 81.85 | – | 221.2 | 173.6 | 345.7 | – | – |
|  | small, gcc, ifma, three | 12.84 | – | 57.4 | 19.61 | 63.05 | 14.55 | 12.02 |
|  | small-go, go, ifma, three | 18.52 | – | 65.26 | 25.98 | 74.75 | 21.57 | 17.5 |
|  | aws-lc, go | 82.1 | – | 221 | 174 | 346 | – | – |
|  | small-go, go, ifma | 18.5 | – | 65 | 26 | 75 | 21.6 | 17.5 |
|  | aws-lc, go-std | 82 | – | 220 | 174 | 345 | – | – |
|  | go, go-std | 469 | – | 1760 | 673 | 2340 | – | – |
|  | aws-lc, ssbd | 82.1 | – | 221 | 174 | 346 | – | – |
|  | small-go, go, ifma, ssbd | 18.5 | – | 64.6 | 26 | 74.9 | 21.7 | 17.5 |
| Sapphire Rapids | small, gcc, ifma, alone | – | 13.1 | 64.76 | 14.45 | 74.07 | 17.86 | 14.38 |
|  | small-portable, gcc, portable, alone | – | 40.74 | 195.2 | 45.93 | 219.4 | 47.37 | 40.68 |
|  | aws-lc | 82.05 | – | 218.7 | 156.1 | 315.3 | – | – |
|  | small, gcc, ifma | 13.67 | – | 64.4 | 19.57 | 73.17 | 17.62 | 14.26 |
|  | small, rustc, ifma | 13.71 | – | 64.35 | 19.58 | 73.37 | 18.02 | 14.22 |
|  | aws-lc, builds | 82.01 | 81.41 | 218.9 | 156.3 | 315.8 | – | – |
|  | small, gcc, ifma, builds | 13.64 | 12.94 | 64.44 | 19.57 | 73.23 | 17.61 | 14.26 |
|  | small-avx2, gcc, avx2, builds | 24.34 | 23.66 | 145.7 | 30.31 | 158.5 | 30.24 | 23.68 |
|  | small-mulx-routines, gcc, mulx, builds | 27.29 | 26.59 | 131.3 | 35.06 | 149.2 | 38.2 | 26.56 |
|  | small-narrow, gcc, ifma128, builds | 20.7 | 19.99 | 97.41 | 27.21 | 107.3 | 22.9 | 19.97 |
|  | small-no-avx2, gcc, mulx, builds | 27.3 | 26.59 | 147.2 | 35.07 | 164.4 | 38.22 | 26.57 |
|  | small-no-fences, gcc, ifma, builds | 14.44 | 13.62 | 68.06 | 19.4 | 74.83 | 16.49 | 13.61 |
|  | small-no-ifma, gcc, mulx, builds | 27.29 | 26.57 | 147.2 | 35.05 | 164.3 | 38.23 | 26.56 |
|  | small-no-routines, gcc, ifma, builds | 14.97 | 14.28 | 77.33 | 20.62 | 84.97 | 17.62 | 14.26 |
|  | small-portable, gcc, portable, builds | 41.79 | 40.57 | 195.2 | 51.68 | 218.3 | 46.43 | 40.41 |
|  | small-portable, clang, portable, builds | 41.92 | 40.65 | 198.5 | 50.95 | 219.5 | 45.85 | 40.5 |
|  | small-portable, rustc, portable, builds | 45.42 | 44.61 | 217.7 | 54.87 | 239.7 | 48.27 | 44.75 |
|  | aws-lc, combs | – | 81.36 | – | – | – | – | – |
|  | comb-eight, gcc, ifma, combs | – | 14.3 | – | – | – | – | 14.26 |
|  | comb-fours, gcc, ifma, combs | – | 33.41 | – | – | – | – | 33.26 |
|  | comb-start, gcc, ifma, combs | – | 14.61 | – | – | – | – | 14.59 |
|  | comb-sums, gcc, ifma, combs | – | 20.91 | – | – | – | – | 20.77 |
|  | comb-top, gcc, ifma, combs | – | 15.94 | – | – | – | – | 15.93 |
|  | small, gcc, ifma, combs | – | 12.97 | – | – | – | – | 14.26 |
|  | small-no-routines, gcc, ifma, combs | – | 14.3 | – | – | – | – | 14.26 |
|  | aws-lc, keys | – | – | – | – | 315.3 | – | – |
|  | small, gcc, ifma, keys | – | – | – | – | 73.17 | 17.61 | – |
|  | aws-lc, three | 82.06 | – | 218.8 | 156.3 | 315.6 | – | – |
|  | small, gcc, ifma, three | 13.7 | – | 64.45 | 19.57 | 73.13 | 17.63 | 14.26 |
|  | small-go, go, ifma, three | 18.83 | – | 82.2 | 25.53 | 92.64 | 21.49 | 17.97 |
|  | aws-lc, go | 88 | – | 234 | 168 | 338 | – | – |
|  | small-go, go, ifma | 20.1 | – | 87.7 | 27.2 | 98.9 | 22.9 | 19.2 |
|  | aws-lc, go-std | 88.5 | – | 234 | 168 | 338 | – | – |
|  | go, go-std | 341 | – | 1220 | 506 | 1660 | – | – |
| Emerald Rapids | small, gcc, ifma, alone | – | 12.63 | 58.15 | 14.02 | 67.32 | 17.48 | 13.98 |
|  | small-portable, gcc, portable, alone | – | 39.7 | 188.9 | 43.95 | 208.9 | 44.94 | 39.57 |
|  | aws-lc | 82.11 | – | 218.3 | 156.3 | 315.8 | – | – |
|  | small, gcc, ifma | 13.18 | – | 57.8 | 19.02 | 66.31 | 17.05 | 13.85 |
|  | small, rustc, ifma | 13.22 | – | 57.68 | 19.06 | 66.47 | 17.46 | 13.81 |
|  | aws-lc, builds | 82.14 | 81.61 | 218.5 | 156.8 | 316.3 | – | – |
|  | small, gcc, ifma, builds | 13.14 | 12.45 | 57.77 | 19.03 | 66.33 | 17.05 | 13.84 |
|  | small-avx2, gcc, avx2, builds | 22.17 | 21.43 | 131.2 | 30.31 | 142.7 | 27.24 | 21.46 |
|  | small-mulx-routines, gcc, mulx, builds | 27.59 | 26.95 | 126.4 | 35.1 | 145.8 | 38.21 | 26.91 |
|  | small-narrow, gcc, ifma128, builds | 20.66 | 19.97 | 97.36 | 27.18 | 107.2 | 22.85 | 19.95 |
|  | small-no-avx2, gcc, mulx, builds | 27.59 | 26.95 | 147.4 | 35.11 | 164.6 | 38.21 | 26.91 |
|  | small-no-fences, gcc, ifma, builds | 12.97 | 12.26 | 61.23 | 19.34 | 67.33 | 14.82 | 12.25 |
|  | small-no-ifma, gcc, mulx, builds | 27.6 | 26.94 | 147.4 | 35.11 | 164.6 | 38.22 | 26.92 |
|  | small-no-routines, gcc, ifma, builds | 14.52 | 13.86 | 63.41 | 20.16 | 69.51 | 17.06 | 13.85 |
|  | small-portable, gcc, portable, builds | 40.12 | 39.19 | 186.4 | 48.91 | 206.1 | 44.05 | 39.05 |
|  | small-portable, clang, portable, builds | 39.66 | 38.9 | 188.7 | 48.74 | 208.2 | 43.89 | 38.75 |
|  | small-portable, rustc, portable, builds | 44.57 | 43.79 | 213.3 | 53.48 | 234.6 | 46.54 | 43.59 |
|  | aws-lc, combs | – | 81.61 | – | – | – | – | – |
|  | comb-eight, gcc, ifma, combs | – | 13.86 | – | – | – | – | 13.86 |
|  | comb-fours, gcc, ifma, combs | – | 32.58 | – | – | – | – | 32.48 |
|  | comb-start, gcc, ifma, combs | – | 14.17 | – | – | – | – | 14.16 |
|  | comb-sums, gcc, ifma, combs | – | 20.3 | – | – | – | – | 20.21 |
|  | comb-top, gcc, ifma, combs | – | 15.36 | – | – | – | – | 15.36 |
|  | small, gcc, ifma, combs | – | 12.45 | – | – | – | – | 13.85 |
|  | small-no-routines, gcc, ifma, combs | – | 13.87 | – | – | – | – | 13.86 |
|  | aws-lc, keys | – | – | – | – | 316 | – | – |
|  | small, gcc, ifma, keys | – | – | – | – | 66.3 | 17.05 | – |
|  | aws-lc, three | 82.2 | – | 218.9 | 157 | 316.1 | – | – |
|  | small, gcc, ifma, three | 13.18 | – | 57.81 | 19.02 | 66.29 | 17.08 | 13.84 |
|  | small-go, go, ifma, three | 18.34 | – | 69.28 | 25.01 | 78.05 | 20.93 | 17.49 |
|  | aws-lc, go | 79.9 | – | 213 | 152 | 310 | – | – |
|  | small-go, go, ifma | 17.3 | – | 69.3 | 23.9 | 78.7 | 20.3 | 16.5 |
|  | aws-lc, go-std | 79.9 | – | 213 | 152 | 310 | – | – |
|  | go, go-std | 332 | – | 1200 | 508 | 1650 | – | – |
|  | aws-lc, ssbd | 80 | – | 213 | 152 | 312 | – | – |
|  | small-go, go, ifma, ssbd | 17.4 | – | 69.3 | 24 | 78.8 | 20.4 | 16.5 |
| Granite Rapids | small, gcc, ifma, alone | – | 8.784 | 46.34 | 9.728 | 53.16 | 11.24 | 8.682 |
|  | small-portable, gcc, portable, alone | – | 32.31 | 152.8 | 35.68 | 168.6 | 36.54 | 32.19 |
|  | aws-lc | 67.1 | – | 177.8 | 125.7 | 257.2 | – | – |
|  | small, gcc, ifma | 9.168 | – | 46.46 | 14.01 | 52.57 | 11.1 | 8.629 |
|  | small, rustc, ifma | 9.153 | – | 46.35 | 14 | 52.71 | 11.42 | 8.574 |
|  | aws-lc, builds | 67.31 | 67 | 178.2 | 126.2 | 259 | – | – |
|  | small, gcc, ifma, builds | 9.2 | 8.666 | 46.48 | 14.03 | 52.63 | 11.14 | 8.648 |
|  | small-avx2, gcc, avx2, builds | 17.46 | 16.92 | 103.7 | 24.21 | 113 | 21.6 | 16.92 |
|  | small-mulx-routines, gcc, mulx, builds | 22.31 | 21.72 | 107.9 | 29.34 | 123.5 | 30.83 | 21.68 |
|  | small-narrow, gcc, ifma128, builds | 16.81 | 16.28 | 79.82 | 22.15 | 87.95 | 18.74 | 16.24 |
|  | small-no-avx2, gcc, mulx, builds | 22.33 | 21.75 | 121.5 | 29.35 | 135.3 | 30.83 | 21.71 |
|  | small-no-fences, gcc, ifma, builds | 9.353 | 8.807 | 49.73 | 14.14 | 54.55 | 11.52 | 8.795 |
|  | small-no-ifma, gcc, mulx, builds | 22.33 | 21.77 | 121.5 | 29.36 | 135.3 | 30.81 | 21.73 |
|  | small-no-routines, gcc, ifma, builds | 9.196 | 8.668 | 49.8 | 14.02 | 54.61 | 11.13 | 8.63 |
|  | small-no-wide, gcc, ifma, builds | 10.18 | 9.654 | 49.79 | 15.05 | 54.64 | 11.75 | 9.64 |
|  | small-portable, gcc, portable, builds | 32.94 | 32.2 | 152 | 40 | 167.7 | 36.27 | 32.01 |
|  | small-portable, clang, portable, builds | 32.56 | 31.86 | 151.6 | 39.67 | 166.8 | 35.82 | 31.46 |
|  | small-portable, rustc, portable, builds | 35.79 | 35.21 | 170.3 | 43.08 | 188.2 | 37.81 | 34.89 |
|  | aws-lc, combs | – | 66.83 | – | – | – | – | – |
|  | comb-eight, gcc, ifma, combs | – | 8.671 | – | – | – | – | 8.636 |
|  | comb-fours, gcc, ifma, combs | – | 24.45 | – | – | – | – | 24.4 |
|  | comb-start, gcc, ifma, combs | – | 8.914 | – | – | – | – | 8.878 |
|  | comb-sums, gcc, ifma, combs | – | 14.33 | – | – | – | – | 14.23 |
|  | comb-top, gcc, ifma, combs | – | 10.65 | – | – | – | – | 10.62 |
|  | small, gcc, ifma, combs | – | 8.672 | – | – | – | – | 8.645 |
|  | small-no-routines, gcc, ifma, combs | – | 8.678 | – | – | – | – | 8.64 |
|  | aws-lc, keys | – | – | – | – | 257.8 | – | – |
|  | small, gcc, ifma, keys | – | – | – | – | 52.61 | 11.13 | – |
|  | aws-lc, three | 67.23 | – | 178.4 | 126.3 | 259.2 | – | – |
|  | small, gcc, ifma, three | 9.196 | – | 46.56 | 14.03 | 52.64 | 11.14 | 8.635 |
|  | small-go, go, ifma, three | 12.25 | – | 54.5 | 17.86 | 61.25 | 14.21 | 11.57 |
|  | aws-lc, go | 67.3 | – | 178 | 126 | 258 | – | – |
|  | small-go, go, ifma | 12.9 | – | 57.4 | 18.8 | 64.4 | 15 | 12.2 |
|  | aws-lc, go-std | 67.3 | – | 178 | 127 | 258 | – | – |
|  | go, go-std | 270 | – | 979 | 412 | 1350 | – | – |
|  | aws-lc, ssbd | 67.3 | – | 178 | 126 | 258 | – | – |
|  | small-go, go, ifma, ssbd | 12.9 | – | 57.3 | 18.8 | 64.4 | 15 | 12.2 |
| Zen 2 | small, gcc, avx2, alone | – | 23.62 | 110.6 | 26.36 | 127.2 | 30.52 | 23.66 |
|  | small-portable, gcc, portable, alone | – | 53.23 | 257.9 | 58.17 | 285.2 | 60.77 | 53.1 |
|  | aws-lc | 98.4 | – | 283.7 | 199.2 | 422.3 | – | – |
|  | small, gcc, avx2 | 24.52 | – | 111.1 | 32.61 | 126.3 | 30.81 | 23.73 |
|  | small, rustc, avx2 | 24.49 | – | 111 | 32.53 | 126.5 | 30.62 | 24.01 |
|  | aws-lc, builds | 98.69 | 98.98 | 282.7 | 200.5 | 426.3 | – | – |
|  | small, gcc, avx2, builds | 24.54 | 23.74 | 111.3 | 32.54 | 127.3 | 30.22 | 23.64 |
|  | small-avx2, gcc, avx2, builds | 24.47 | 23.77 | 135.5 | 32.63 | 149 | 30.35 | 23.77 |
|  | small-mulx-routines, gcc, mulx, builds | 32.86 | 31.65 | 131.8 | 41.27 | 154.5 | 44.27 | 31.5 |
|  | small-no-avx2, gcc, mulx, builds | 32.71 | 31.53 | 162.6 | 41.04 | 184 | 44.22 | 31.54 |
|  | small-no-routines, gcc, avx2, builds | 24.51 | 23.81 | 135.5 | 32.58 | 149.2 | 30.2 | 23.7 |
|  | small-portable, gcc, portable, builds | 53.88 | 52.82 | 262.9 | 64.69 | 290.7 | 60.25 | 52.57 |
|  | small-portable, clang, portable, builds | 53.76 | 52.92 | 270.5 | 64.64 | 298.9 | 61.94 | 52.42 |
|  | small-portable, rustc, portable, builds | 65.07 | 64 | 319 | 75.73 | 352.6 | 68.86 | 63.68 |
|  | aws-lc, combs | – | 98.75 | – | – | – | – | – |
|  | comb-eight, gcc, avx2, combs | – | 24.55 | – | – | – | – | 24.66 |
|  | comb-fours, gcc, avx2, combs | – | 49.92 | – | – | – | – | 50.14 |
|  | comb-start, gcc, avx2, combs | – | 25.39 | – | – | – | – | 25.45 |
|  | comb-sums, gcc, avx2, combs | – | 32.17 | – | – | – | – | 32.13 |
|  | comb-top, gcc, avx2, combs | – | 24.84 | – | – | – | – | 24.86 |
|  | small, gcc, avx2, combs | – | 23.99 | – | – | – | – | 24.01 |
|  | small-no-routines, gcc, avx2, combs | – | 23.88 | – | – | – | – | 23.91 |
|  | aws-lc, keys | – | – | – | – | 424.8 | – | – |
|  | small, gcc, avx2, keys | – | – | – | – | 127.4 | 30.65 | – |
|  | aws-lc, three | 99.07 | – | 282.8 | 199.1 | 425.6 | – | – |
|  | small, gcc, avx2, three | 24.78 | – | 110.7 | 32.47 | 128.7 | 30.39 | 24.17 |
|  | small-go, go, avx2, three | 35.05 | – | 187.9 | 43.22 | 213.1 | 41.81 | 33.27 |
|  | aws-lc, go | 98 | – | 280 | 198 | 418 | – | – |
|  | small-go, go, avx2 | 34.6 | – | 186 | 42.7 | 206 | 41.2 | 32.8 |
|  | aws-lc, go-std | 98.4 | – | 280 | 198 | 419 | – | – |
|  | go, go-std | 531 | – | 1940 | 749 | 2600 | – | – |
| Zen 3 | small, gcc, avx2, alone | – | 16.41 | 76.04 | 18.66 | 87.23 | 21.41 | 16.45 |
|  | small-portable, gcc, portable, alone | – | 43.07 | 212.2 | 47.14 | 234.8 | 50.45 | 42.9 |
|  | aws-lc | 81.59 | – | 236.6 | 168.2 | 342.3 | – | – |
|  | small, gcc, avx2 | 17.55 | – | 75.91 | 23.84 | 86.32 | 21.26 | 16.33 |
|  | small, rustc, avx2 | 17.55 | – | 75.9 | 23.88 | 86.4 | 21.23 | 16.24 |
|  | aws-lc, builds | 81.59 | 81.09 | 236.8 | 168.3 | 342.2 | – | – |
|  | small, gcc, avx2, builds | 17.69 | 16.44 | 76.97 | 23.99 | 86.37 | 21.47 | 16.48 |
|  | small-avx2, gcc, avx2, builds | 17.7 | 16.45 | 100.9 | 23.99 | 108.1 | 21.49 | 16.48 |
|  | small-mulx-routines, gcc, mulx, builds | 28.56 | 27.37 | 127.3 | 34.89 | 146.3 | 39.37 | 27.35 |
|  | small-no-avx2, gcc, mulx, builds | 28.55 | 27.38 | 145 | 34.92 | 162.4 | 39.37 | 27.37 |
|  | small-no-routines, gcc, avx2, builds | 17.72 | 16.47 | 101 | 24 | 108.1 | 21.49 | 16.49 |
|  | small-portable, gcc, portable, builds | 43.79 | 42.66 | 210.9 | 51.98 | 232.4 | 49.97 | 42.5 |
|  | small-portable, clang, portable, builds | 43.03 | 41.9 | 215.7 | 51.02 | 237.4 | 50.29 | 41.76 |
|  | small-portable, rustc, portable, builds | 49.26 | 48.13 | 242.7 | 56.96 | 265.8 | 52.82 | 47.92 |
|  | aws-lc, combs | – | 81.04 | – | – | – | – | – |
|  | comb-eight, gcc, avx2, combs | – | 16.91 | – | – | – | – | 16.91 |
|  | comb-fours, gcc, avx2, combs | – | 34.05 | – | – | – | – | 33.82 |
|  | comb-start, gcc, avx2, combs | – | 17.37 | – | – | – | – | 17.37 |
|  | comb-sums, gcc, avx2, combs | – | 21.98 | – | – | – | – | 21.89 |
|  | comb-top, gcc, avx2, combs | – | 17.66 | – | – | – | – | 17.66 |
|  | small, gcc, avx2, combs | – | 16.28 | – | – | – | – | 16.27 |
|  | small-no-routines, gcc, avx2, combs | – | 16.27 | – | – | – | – | 16.29 |
|  | aws-lc, keys | – | – | – | – | 341.9 | – | – |
|  | small, gcc, avx2, keys | – | – | – | – | 86.38 | 21.26 | – |
|  | aws-lc, three | 81.55 | – | 236.7 | 168.2 | 342.1 | – | – |
|  | small, gcc, avx2, three | 17.53 | – | 76.01 | 23.84 | 86.37 | 21.25 | 16.3 |
|  | small-go, go, avx2, three | 23.56 | – | 119 | 29.66 | 131.7 | 27.49 | 22.1 |
|  | aws-lc, go | 90.3 | – | 263 | 187 | 379 | – | – |
|  | small-go, go, avx2 | 26.3 | – | 132 | 33.2 | 147 | 30.6 | 24.7 |
|  | aws-lc, go-std | 90.3 | – | 263 | 187 | 380 | – | – |
|  | go, go-std | 586 | – | 2260 | 788 | 2990 | – | – |
| Zen 4 | small, gcc, ifma, alone | – | 9.641 | 50.03 | 10.46 | 55.07 | 11.87 | 9.62 |
|  | small-portable, gcc, portable, alone | – | 40.81 | 203.8 | 44.64 | 225.4 | 48.11 | 40.65 |
|  | aws-lc | 77.16 | – | 228.2 | 160.1 | 325.8 | – | – |
|  | small, gcc, ifma | 10.9 | – | 50.52 | 15.35 | 54.48 | 11.73 | 9.545 |
|  | small, rustc, ifma | 10.9 | – | 51.05 | 15.39 | 55.23 | 12.34 | 9.521 |
|  | aws-lc, builds | 77.14 | 76.75 | 227.9 | 160.1 | 325.9 | – | – |
|  | small, gcc, ifma, builds | 10.99 | 9.665 | 50.9 | 15.45 | 54.55 | 11.76 | 9.637 |
|  | small-avx2, gcc, avx2, builds | 16.53 | 15.23 | 94.61 | 22.38 | 102.8 | 20.21 | 15.2 |
|  | small-mulx-routines, gcc, mulx, builds | 26.09 | 24.86 | 120.7 | 31.96 | 138.8 | 37.49 | 24.83 |
|  | small-narrow, gcc, ifma128, builds | 18.15 | 16.81 | 82.6 | 23.43 | 89.21 | 18.79 | 16.78 |
|  | small-no-avx2, gcc, mulx, builds | 26.09 | 24.87 | 138.6 | 31.96 | 155.4 | 37.47 | 24.85 |
|  | small-no-ifma, gcc, avx2, builds | 16.52 | 15.22 | 94.61 | 22.39 | 102.7 | 20.2 | 15.2 |
|  | small-no-routines, gcc, ifma, builds | 10.99 | 9.662 | 50.91 | 15.44 | 54.51 | 11.74 | 9.638 |
|  | small-portable, gcc, portable, builds | 41.65 | 40.41 | 202.9 | 49.17 | 223.5 | 47.75 | 40.28 |
|  | small-portable, clang, portable, builds | 41.34 | 40.05 | 208.9 | 48.69 | 229.8 | 48.3 | 39.92 |
|  | small-portable, rustc, portable, builds | 47 | 45.7 | 229.8 | 54.19 | 251.9 | 50.15 | 45.56 |
|  | aws-lc, combs | – | 76.77 | – | – | – | – | – |
|  | comb-eight, gcc, ifma, combs | – | 9.577 | – | – | – | – | 9.545 |
|  | comb-fours, gcc, ifma, combs | – | 24.69 | – | – | – | – | 24.57 |
|  | comb-start, gcc, ifma, combs | – | 9.777 | – | – | – | – | 9.743 |
|  | comb-sums, gcc, ifma, combs | – | 14.62 | – | – | – | – | 14.51 |
|  | comb-top, gcc, ifma, combs | – | 10.72 | – | – | – | – | 10.67 |
|  | small, gcc, ifma, combs | – | 9.577 | – | – | – | – | 9.548 |
|  | small-no-routines, gcc, ifma, combs | – | 9.581 | – | – | – | – | 9.553 |
|  | aws-lc, keys | – | – | – | – | 325.6 | – | – |
|  | small, gcc, ifma, keys | – | – | – | – | 54.48 | 11.73 | – |
|  | aws-lc, three | 77.18 | – | 228 | 160.2 | 325.9 | – | – |
|  | small, gcc, ifma, three | 10.89 | – | 50.56 | 15.35 | 54.52 | 11.74 | 9.549 |
|  | small-go, go, ifma, three | 13.64 | – | 56.45 | 19.04 | 64.79 | 15.32 | 12.79 |
|  | aws-lc, go | 82.9 | – | 244 | 172 | 351 | – | – |
|  | small-go, go, ifma | 14.6 | – | 60.7 | 20.4 | 69.9 | 16.6 | 13.8 |
|  | aws-lc, go-std | 82.9 | – | 244 | 172 | 351 | – | – |
|  | go, go-std | 549 | – | 2130 | 720 | 2790 | – | – |
| Zen 5 | small, gcc, ifma, alone | – | 4.591 | 28.29 | 5.265 | 31.3 | 6.498 | 5.234 |
|  | small-portable, gcc, portable, alone | – | 27.8 | 132.6 | 30.59 | 146.6 | 31.3 | 27.57 |
|  | aws-lc | 54.78 | – | 149.6 | 109.7 | 220.8 | – | – |
|  | small, gcc, ifma | 5.111 | – | 28.14 | 8.677 | 30.61 | 6.382 | 5.141 |
|  | small, rustc, ifma | 5.123 | – | 28.48 | 8.766 | 31.21 | 6.796 | 5.11 |
|  | aws-lc, builds | 54.73 | 54.42 | 149.5 | 107.9 | 220.5 | – | – |
|  | small, gcc, ifma, builds | 5.077 | 4.399 | 28.07 | 8.508 | 30.63 | 6.389 | 5.154 |
|  | small-avx2, gcc, avx2, builds | 12.77 | 12.09 | 80.51 | 16.83 | 87.15 | 16.07 | 12.07 |
|  | small-mulx-routines, gcc, mulx, builds | 16.83 | 16.16 | 83.41 | 20.92 | 95.5 | 24.15 | 16.16 |
|  | small-narrow, gcc, ifma128, builds | 13.4 | 12.77 | 64.94 | 17.15 | 71.08 | 14.54 | 12.75 |
|  | small-no-avx2, gcc, mulx, builds | 16.85 | 16.18 | 94.04 | 20.94 | 104.9 | 24.13 | 16.17 |
|  | small-no-ifma, gcc, avx2, builds | 12.79 | 12.09 | 80.58 | 16.85 | 87.23 | 16.08 | 12.07 |
|  | small-no-routines, gcc, ifma, builds | 5.862 | 5.163 | 28.07 | 9.203 | 30.61 | 6.382 | 5.146 |
|  | small-no-wide, gcc, ifma, builds | 7.682 | 6.997 | 39.72 | 11.05 | 43.23 | 8.78 | 6.979 |
|  | small-portable, gcc, portable, builds | 28.17 | 27.5 | 131.8 | 33.71 | 145.3 | 31.08 | 27.4 |
|  | small-portable, clang, portable, builds | 27.26 | 26.63 | 132.4 | 32.67 | 145.7 | 30.84 | 26.5 |
|  | small-portable, rustc, portable, builds | 30.32 | 29.66 | 147.4 | 35.71 | 161.7 | 32.83 | 29.54 |
|  | aws-lc, combs | – | 54.31 | – | – | – | – | – |
|  | comb-eight, gcc, ifma, combs | – | 5.166 | – | – | – | – | 5.142 |
|  | comb-fours, gcc, ifma, combs | – | 18.04 | – | – | – | – | 17.98 |
|  | comb-start, gcc, ifma, combs | – | 5.356 | – | – | – | – | 5.331 |
|  | comb-sums, gcc, ifma, combs | – | 9.758 | – | – | – | – | 9.694 |
|  | comb-top, gcc, ifma, combs | – | 6.393 | – | – | – | – | 6.357 |
|  | small, gcc, ifma, combs | – | 4.398 | – | – | – | – | 5.139 |
|  | small-no-routines, gcc, ifma, combs | – | 5.17 | – | – | – | – | 5.14 |
|  | aws-lc, keys | – | – | – | – | 219.9 | – | – |
|  | small, gcc, ifma, keys | – | – | – | – | 30.54 | 6.38 | – |
|  | aws-lc, three | 54.65 | – | 149 | 107.3 | 220.2 | – | – |
|  | small, gcc, ifma, three | 5.12 | – | 28.09 | 8.508 | 30.59 | 6.37 | 5.136 |
|  | small-go, go, ifma, three | 8.204 | – | 41.31 | 12.03 | 45.68 | 9.342 | 7.523 |
|  | aws-lc, go | 59.3 | – | 162 | 117 | 238 | – | – |
|  | small-go, go, ifma | 8.79 | – | 44.6 | 13 | 49.3 | 10.1 | 8.15 |
|  | aws-lc, go-std | 59.4 | – | 162 | 117 | 239 | – | – |
|  | go, go-std | 235 | – | 1060 | 356 | 1370 | – | – |
| Neoverse N1 | small, gcc, neon, alone | – | 43.72 | 203.6 | 48.09 | 231.9 | 59.01 | 43.6 |
|  | small-portable, gcc, portable, alone | – | 145.7 | 830.3 | 155.4 | 916.4 | 181.3 | 145.3 |
|  | aws-lc | 209 | – | 677.5 | 510 | 1037 | – | – |
|  | small, gcc, neon | 44.71 | – | 203.8 | 55.1 | 231 | 58.79 | 43.46 |
|  | small, rustc, neon | 44.76 | – | 202.9 | 55.22 | 230.1 | 58.44 | 43.48 |
|  | aws-lc, builds | 209.2 | 208.6 | 675.9 | 510.5 | 1037 | – | – |
|  | small, gcc, neon, builds | 44.72 | 43.57 | 204.5 | 55.19 | 232.1 | 58.98 | 43.47 |
|  | small-portable, gcc, portable, builds | 146.2 | 145.2 | 831.6 | 162 | 918.2 | 181.3 | 144.7 |
|  | small-portable, clang, portable, builds | 150.8 | 149.8 | 865 | 166.5 | 955.9 | 190.3 | 149.3 |
|  | small-portable, rustc, portable, builds | 155.9 | 154.9 | 859.5 | 171.1 | 946.7 | 182.6 | 154.4 |
|  | aws-lc, combs | – | 208.9 | – | – | – | – | – |
|  | comb-eight, gcc, neon, combs | – | 46.89 | – | – | – | – | 46.8 |
|  | comb-fours, gcc, neon, combs | – | 55.02 | – | – | – | – | 54.75 |
|  | comb-start, gcc, neon, combs | – | 47.49 | – | – | – | – | 47.41 |
|  | comb-sums, gcc, neon, combs | – | 48.21 | – | – | – | – | 47.96 |
|  | comb-top, gcc, neon, combs | – | 43.6 | – | – | – | – | 43.51 |
|  | small, gcc, neon, combs | – | 43.59 | – | – | – | – | 43.48 |
|  | aws-lc, keys | – | – | – | – | 1036 | – | – |
|  | small, gcc, neon, keys | – | – | – | – | 231.6 | 58.84 | – |
|  | aws-lc, three | 209 | – | 675.5 | 510.3 | 1037 | – | – |
|  | small, gcc, neon, three | 44.71 | – | 204 | 55.19 | 231.6 | 58.97 | 43.49 |
|  | small-go, go, neon, three | 67.79 | – | 428.6 | 82.6 | 469.4 | 85.8 | 65.55 |
|  | aws-lc, go | 209 | – | 677 | 510 | 1040 | – | – |
|  | small-go, go, neon | 67.7 | – | 428 | 82.4 | 469 | 84.7 | 65.5 |
|  | aws-lc, go-std | 209 | – | 676 | 510 | 1040 | – | – |
|  | go, go-std | 916 | – | 3290 | 1360 | 4500 | – | – |
| Neoverse V1 | small, gcc, neon, alone | – | 22.07 | 132.6 | 24.82 | 151.1 | 38.45 | 29.5 |
|  | small-portable, gcc, portable, alone | – | 51.9 | 242.9 | 57 | 268.7 | 57.91 | 51.7 |
|  | aws-lc | 108.8 | – | 304.2 | 222.4 | 457 | – | – |
|  | small, gcc, neon | 23.25 | – | 132.4 | 28.12 | 150.1 | 38.19 | 29.21 |
|  | small, rustc, neon | 23.2 | – | 131.9 | 28.17 | 149.6 | 37.81 | 29.21 |
|  | aws-lc, builds | 108.9 | 108.2 | 304.3 | 222.4 | 457.1 | – | – |
|  | small, gcc, neon, builds | 23.27 | 22.13 | 132.1 | 28.07 | 149.8 | 38.24 | 29.19 |
|  | small-no-dit, gcc, neon, builds | 23.27 | 22.14 | 132.1 | 28.06 | 149.8 | 38.23 | 29.19 |
|  | small-no-pairs, gcc, neon, builds | 33.43 | 32.45 | 161 | 38.02 | 180.9 | 43.12 | 32.35 |
|  | small-no-routines, gcc, neon, builds | 30.11 | 29.25 | 132.1 | 34.79 | 149.8 | 38.24 | 29.19 |
|  | small-portable, gcc, portable, builds | 52.44 | 51.52 | 242.6 | 59.9 | 268 | 57.8 | 51.34 |
|  | small-portable, clang, portable, builds | 54.62 | 54.11 | 265.4 | 61.96 | 293.3 | 62.35 | 53.92 |
|  | small-portable, rustc, portable, builds | 64.62 | 64 | 285.5 | 71.97 | 313.6 | 61.96 | 63.52 |
|  | aws-lc, combs | – | 108.3 | – | – | – | – | – |
|  | comb-eight, gcc, neon, combs | – | 31.16 | – | – | – | – | 31.11 |
|  | comb-fours, gcc, neon, combs | – | 35.51 | – | – | – | – | 35.33 |
|  | comb-start, gcc, neon, combs | – | 31.58 | – | – | – | – | 31.53 |
|  | comb-sums, gcc, neon, combs | – | 31.27 | – | – | – | – | 30.95 |
|  | comb-top, gcc, neon, combs | – | 29.29 | – | – | – | – | 29.22 |
|  | small, gcc, neon, combs | – | 22.35 | – | – | – | – | 29.23 |
|  | small-no-routines, gcc, neon, combs | – | 29.29 | – | – | – | – | 29.23 |
|  | aws-lc, keys | – | – | – | – | 456.6 | – | – |
|  | small, gcc, neon, keys | – | – | – | – | 149.7 | 38.17 | – |
|  | aws-lc, three | 108.7 | – | 304.3 | 222.1 | 457.5 | – | – |
|  | small, gcc, neon, three | 23.11 | – | 132.2 | 28.22 | 149.8 | 38.24 | 29.26 |
|  | small-go, go, neon, three | 34.45 | – | 154.7 | 40.46 | 171.6 | 40.57 | 33.01 |
|  | aws-lc, go | 109 | – | 304 | 222 | 457 | – | – |
|  | small-go, go, neon | 34.4 | – | 154 | 40.4 | 172 | 40.1 | 33 |
|  | aws-lc, go-std | 109 | – | 304 | 222 | 457 | – | – |
|  | go, go-std | 384 | – | 1300 | 593 | 1830 | – | – |
| Neoverse V2 | small, gcc, sve, alone | – | 18 | 100.6 | 20.06 | 112.8 | 25.52 | 19.89 |
|  | small-portable, gcc, portable, alone | – | 43.95 | 204 | 47.97 | 225.8 | 49.19 | 43.72 |
|  | aws-lc | 97.38 | – | 264.3 | 179.8 | 380.4 | – | – |
|  | small, gcc, sve | 18.62 | – | 100.5 | 22.92 | 112.1 | 25.44 | 19.89 |
|  | small, rustc, sve | 18.55 | – | 100.4 | 22.9 | 111.6 | 24.35 | 19.81 |
|  | aws-lc, builds | 97.41 | 96.74 | 264.4 | 179.9 | 380.4 | – | – |
|  | small, gcc, sve, builds | 18.67 | 17.99 | 100.6 | 22.86 | 112.3 | 25.42 | 19.85 |
|  | small-no-dit, gcc, sve, builds | 18.67 | 17.99 | 100.7 | 22.88 | 112.3 | 25.48 | 19.87 |
|  | small-no-pairs, gcc, neon, builds | 27.94 | 27.27 | 145.5 | 32.12 | 164 | 37.61 | 27.22 |
|  | small-no-routines, gcc, sve, builds | 20.58 | 19.9 | 100.6 | 24.7 | 112.3 | 25.42 | 19.86 |
|  | small-no-sve2, gcc, neon, builds | 24.79 | 24.11 | 119.2 | 29.07 | 134 | 32.27 | 24.06 |
|  | small-portable, gcc, portable, builds | 44.3 | 43.56 | 203.5 | 50.71 | 225 | 49.07 | 43.45 |
|  | small-portable, clang, portable, builds | 48.68 | 47.95 | 232.5 | 55.2 | 257.9 | 56.9 | 47.82 |
|  | small-portable, rustc, portable, builds | 57.52 | 56.84 | 245.4 | 63.72 | 270.3 | 54.91 | 56.68 |
|  | aws-lc, combs | – | 96.75 | – | – | – | – | – |
|  | comb-eight, gcc, sve, combs | – | 20.82 | – | – | – | – | 20.77 |
|  | comb-fours, gcc, sve, combs | – | 27.7 | – | – | – | – | 27.56 |
|  | comb-start, gcc, sve, combs | – | 21.08 | – | – | – | – | 21.02 |
|  | comb-sums, gcc, sve, combs | – | 22.31 | – | – | – | – | 22.19 |
|  | comb-top, gcc, sve, combs | – | 19.93 | – | – | – | – | 19.88 |
|  | small, gcc, sve, combs | – | 18.03 | – | – | – | – | 19.88 |
|  | small-no-routines, gcc, sve, combs | – | 19.94 | – | – | – | – | 19.88 |
|  | aws-lc, keys | – | – | – | – | 380.3 | – | – |
|  | small, gcc, sve, keys | – | – | – | – | 112.2 | 25.4 | – |
|  | aws-lc, three | 97.42 | – | 264.4 | 179.9 | 380.2 | – | – |
|  | small, gcc, sve, three | 18.69 | – | 100.7 | 22.87 | 112.3 | 25.42 | 19.85 |
|  | small-go, go, sve2, three | 23.9 | – | 110 | 28.51 | 121.9 | 27.07 | 22.82 |
|  | aws-lc, go | 91 | – | 247 | 168 | 356 | – | – |
|  | small-go, go, sve2 | 22.3 | – | 103 | 26.5 | 114 | 25.2 | 21.3 |
|  | aws-lc, go-std | 91 | – | 247 | 168 | 356 | – | – |
|  | go, go-std | 307 | – | 1060 | 465 | 1470 | – | – |
| Neoverse N3 | small, gcc, sve, alone | – | 18.46 | 101.2 | 20.7 | 117.5 | 35.2 | 26.59 |
|  | small-portable, gcc, portable, alone | – | 42.81 | 189 | 46.79 | 209.3 | 45.06 | 42.67 |
|  | aws-lc | 110.1 | – | 340.7 | 197 | 463.1 | – | – |
|  | small, gcc, sve | 19.27 | – | 101.3 | 23.05 | 117 | 35.1 | 26.52 |
|  | small, rustc, sve | 19.25 | – | 101.2 | 23.04 | 117 | 34.11 | 26.55 |
|  | aws-lc, builds | 110.1 | 109.6 | 340.7 | 197.1 | 463.1 | – | – |
|  | small, gcc, sve, builds | 19.05 | 18.55 | 101.3 | 23.19 | 117 | 35.09 | 26.59 |
|  | small-no-dit, gcc, sve, builds | 19.06 | 18.55 | 101.3 | 23.21 | 117.1 | 35.16 | 26.61 |
|  | small-no-pairs, gcc, neon, builds | 29.58 | 29 | 152.3 | 33.45 | 171 | 39.49 | 28.97 |
|  | small-no-routines, gcc, sve, builds | 27.22 | 26.63 | 121.4 | 30.98 | 138.2 | 35.09 | 26.59 |
|  | small-no-sve2, gcc, neon, builds | 28.16 | 27.58 | 144 | 32.09 | 160.8 | 36.62 | 27.56 |
|  | small-portable, gcc, portable, builds | 43.31 | 42.71 | 189 | 49.09 | 208.9 | 44.94 | 42.57 |
|  | small-portable, clang, portable, builds | 47.39 | 46.77 | 221.6 | 52.94 | 245.2 | 51.91 | 46.63 |
|  | small-portable, rustc, portable, builds | 45.48 | 44.86 | 212.9 | 51.02 | 234 | 46.72 | 44.67 |
|  | aws-lc, combs | – | 109.6 | – | – | – | – | – |
|  | comb-eight, gcc, sve, combs | – | 28.11 | – | – | – | – | 28.08 |
|  | comb-fours, gcc, sve, combs | – | 36.58 | – | – | – | – | 36.44 |
|  | comb-start, gcc, sve, combs | – | 28.53 | – | – | – | – | 28.5 |
|  | comb-sums, gcc, sve, combs | – | 29.86 | – | – | – | – | 29.72 |
|  | comb-top, gcc, sve, combs | – | 26.56 | – | – | – | – | 26.53 |
|  | small, gcc, sve, combs | – | 18.39 | – | – | – | – | 26.53 |
|  | small-no-routines, gcc, sve, combs | – | 26.57 | – | – | – | – | 26.53 |
|  | aws-lc, keys | – | – | – | – | 463.4 | – | – |
|  | small, gcc, sve, keys | – | – | – | – | 117 | 35.06 | – |
|  | aws-lc, three | 110.1 | – | 340.7 | 197.1 | 463.3 | – | – |
|  | small, gcc, sve, three | 19.05 | – | 101.3 | 23.2 | 117 | 35.08 | 26.58 |
|  | small-go, go, sve2, three | 32.3 | – | 134.9 | 36.36 | 151.5 | 37.77 | 31.15 |
|  | aws-lc, go | 110 | – | 342 | 197 | 465 | – | – |
|  | small-go, go, sve2 | 32.5 | – | 135 | 36.4 | 152 | 37.8 | 31.2 |
|  | aws-lc, go-std | 110 | – | 341 | 197 | 465 | – | – |
|  | go, go-std | 312 | – | 1070 | 461 | 1480 | – | – |
| Apple M2 | aws-lc | 57.26 | – | 167.4 | 129.8 | 260.9 | – | – |
|  | small, clang, neon | 16.46 | – | 76.27 | 19.02 | 85.32 | 20.46 | – |
|  | small-no-pairs, clang, neon | 21.08 | – | 108.8 | 23.66 | 124.9 | 28.2 | – |
|  | small-no-routines, clang, neon | 16.82 | – | 76.24 | 19.13 | 85.53 | 20.52 | – |
|  | small-portable, clang, portable | 28 | – | 134.4 | 31.78 | 152.1 | 31.63 | – |
| Apple M2 efficiency cores | aws-lc | 137.1 | – | 475.5 | 297.2 | 677.7 | – | – |
|  | small, clang, neon | 40.72 | – | 191.9 | 46.09 | 224.2 | 54.41 | – |
|  | small-no-pairs, clang, neon | 42.55 | – | 208 | 47.15 | 243.3 | 58.08 | – |
|  | small-no-routines, clang, neon | 40.73 | – | 192.1 | 45.97 | 228.8 | 54.59 | – |
|  | small-portable, clang, portable | 74.67 | – | 375.8 | 84.23 | 416.3 | 87.18 | – |
| Apple M4 | aws-lc | 39.11 | – | 97.34 | 81.22 | 163.4 | – | – |
|  | small, clang, neon | 9.75 | – | 57.32 | 11.46 | 62.96 | 14.85 | – |
|  | small-no-pairs, clang, neon | 13.11 | – | 61.95 | 14.82 | 69.27 | 16.47 | – |
|  | small-no-routines, clang, neon | 12.27 | – | 57.06 | 14.02 | 62.97 | 14.9 | – |
|  | small-portable, clang, portable | 19.28 | – | 85.77 | 22.07 | 94.45 | 21.2 | – |
| Apple M4 efficiency cores | aws-lc | 108.2 | – | 373.7 | 227.6 | 525.3 | – | – |
|  | small, clang, neon | 30.02 | – | 136.4 | 34 | 154.8 | 38.88 | – |
|  | small-no-pairs, clang, neon | 32.11 | – | 155.6 | 35.67 | 175.9 | 43.04 | – |
|  | small-no-routines, clang, neon | 29.39 | – | 136.5 | 33.16 | 154.9 | 38.94 | – |
|  | small-portable, clang, portable | 57.55 | – | 295.4 | 64.12 | 325.4 | 68.38 | – |

## Machines

Each name links to the tables for that machine. On some cores the runs go, go-std and ssbd used [hosts](results/SUMMARY.md#rows-of-the-go-implementation) of another model or clock, and the run mac used Apple M2 and M4 in virtual machines.

**[Ice Lake](results/ice-lake/README.md).** Intel Xeon Platinum 8375C (Ice Lake) in a cloud virtual machine. Scalar code ran at 3.5 GHz, dense 256-bit code at 3.4.

**[Cascade Lake](results/cascade-lake/README.md).** Intel Xeon Platinum 8259CL (Cascade Lake), a bare-metal cloud host. Scalar code ran at 3.1 GHz, and the backend avx2 at 2.7.

**[Granite Rapids](results/granite-rapids/README.md).** Intel Xeon 6975P-C (Granite Rapids), a busy bare-metal cloud host. Scalar code ran at 3.9 GHz, wide vector code mostly at 3.8 or 3.5. At busy times the host lowered the scalar clock, which hides these frequency levels; such measurements are left out, and a lowered clock in back-to-back and cold calls is detected from their time, not from the [clock probe](README.md#core-cycles-without-counters) (the file TIMED in the machine's folder tells aggregate.py so).

**[Sapphire Rapids](results/sapphire-rapids/README.md).** Intel Xeon Platinum 8488C (Sapphire Rapids) in a cloud virtual machine. Scalar code ran at 3.2 GHz, the C implementation at 3.1 to 3.2, and the backend avx2 at 2.7 to 3.1.

**[Emerald Rapids](results/emerald-rapids/README.md).** Intel Xeon Platinum 8559C (Emerald Rapids) in a cloud virtual machine. Scalar code ran at 3.2 GHz, dense 256-bit and 512-bit code at 3.0.

**[Zen 2](results/zen-2/README.md).** AMD EPYC 7R32 (Zen 2, two threads per core) in a cloud virtual machine. All code ran at 3.15 to 3.3 GHz. With pauses of 0.3 ms and more, calls were [slowed](../writeup/11-machine.md#zen), those in vector code most.

**[Zen 3](results/zen-3/README.md).** AMD EPYC 7R13 (Zen 3, two threads per core) in a cloud virtual machine. All code ran at 3.6 GHz, except after sleeps of 0.1 ms and more: there the control takes 25% longer, and the sleep columns include this. With pauses of 0.3 ms and more, calls were [slowed](../writeup/11-machine.md#zen), those in vector code most.

**[Zen 4](results/zen-4/README.md).** AMD EPYC 9R14 (Zen 4, one thread per core) in a cloud virtual machine. All code ran at 3.6 to 3.7 GHz.

**[Zen 5](results/zen-5/README.md).** AMD EPYC 9R45 (Zen 5, one thread per core) in a cloud virtual machine. All code ran at about 4.5 GHz. A read of twice the L2 cache does not displace all of it on this core, so the [sets of scenarios](README.md#running-it) with other libraries read four times its size (`-L 2048`).

**[Neoverse N1](results/neoverse-n1/README.md).** Neoverse N1 (AWS Graviton2, one thread per core) on a cloud host, at 2.5 GHz.

**[Neoverse V1](results/neoverse-v1/README.md).** Neoverse V1 (AWS Graviton3, one thread per core) on a cloud host, at 2.6 GHz.

**[Neoverse V2](results/neoverse-v2/README.md).** Neoverse V2 (AWS Graviton4, one thread per core) on cloud hosts, at 2.8 GHz (2.7 in the sets go and landmarks).

**[Neoverse N3](results/neoverse-n3/README.md).** Neoverse N3 (one thread per core), a bare-metal cloud host, at 3.4 GHz.
