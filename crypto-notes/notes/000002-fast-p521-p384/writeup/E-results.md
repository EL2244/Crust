# E. Results

This appendix gives P-384 and P-521 timings for our [C, Rust and Go implementations](../code/small/README.md). It compares them with AWS-LC 5.12 and with [Verified Garbage](https://github.com/pyca/verified-garbage) at commit f1d1d33, the Python Cryptographic Authority's Rust crate whose assembly is formally verified. It also breaks down the speedup over AWS-LC by source. The main comparison spans 96 cases, namely key generation, ECDH, signing and verification, each called back to back, on both curves and on twelve server cores. All sides run their assembly, ours through the C, Rust or Go interface with the backend that detection selects; the portable code is not compared with Verified Garbage.

- *AWS-LC.* ECDH in the C implementation is 3.4 to 5.3 times as fast as in AWS-LC on five recent cores with IFMA, and 1.7 to 3.4 times as fast on six cores without IFMA. The gains for key generation and signing are larger ([table](#comparison-with-other-libraries)).
- *Verified Garbage.* The C implementation is faster in [all 96 cases](#comparison-with-verified-garbage), by factors between 1.28 and 3.69 (median 1.74). The Go implementation, timed without the overhead of calling into Go from the benchmark and [with cgo linked](../go/README.md#speed), where it does not clear the signal stack, has a median factor of 1.33. It is faster in [all 96 cases](#the-go-implementation), and in one case its margin is smaller than the spread between processes. On Apple's M2 and M4 it is behind in key generation and signing on P-384.
- *Sources of the speedup.* On the six cores with IFMA (those five and Ice Lake), the portable [backend](../code/small/MACHINE.md#backends) roughly matches AWS-LC's assembly in ECDH and is 1.8 to 2.1 times as fast in $[k]G$. Scalar assembly adds a factor of 1.25 to 1.7, IFMA adds another factor of 1.9 to 3.35, and [routines](#routines-against-programs) add a factor of up to 1.2 ([breakdown](#sources-of-the-speedup)).
- *Calls spaced apart.* For calls from main memory, calls after a sleep and calls among other work while the sibling thread is idle, the C implementation is faster than AWS-LC on every server core except in two cases of ECDH, in which the two are level. The first is P-521 on [Ice Lake](../bench/results/ice-lake/summary.csv) after a sleep of 0.7 ms, and the second is P-384 on [Zen 3](../bench/results/zen-3/summary.csv) with 3 ms of scalar work or loads between calls (a lead of 2 to 4%, which is within two standard errors). The lead shrinks most on [Ice Lake](#ice-lake), on which pauses of 0.7 ms power down the wide units: with the default backend ifma, ECDH then needs 0.6 to 1.0 times AWS-LC's time, and with ifma128, which is restricted to 128-bit registers, it needs 0.4 times AWS-LC's time. On Emerald Rapids, with 4 ms between calls [among TLS records](../bench/clock/README.md#calls-among-other-loads), the lead in ECDH on P-521 shrinks to 6%, and it is lost when the time that the sibling thread loses is counted. On one busy Granite Rapids host, the same happened on P-384 (for both threads, 214 ± 32 µs compared with 151 ± 10 µs). On a busy Sapphire Rapids host, ECDH on P-521 was level with AWS-LC under one load. The Go implementation has such timings beside Verified Garbage on six of the twelve cores. When Verified Garbage is timed in the Go implementation's processes, the Go implementation is faster in 20 of the 48 cases from main memory and in 38 of the 48 cases after a sleep. Compared with times from [processes without Go](#the-go-implementation), it is faster in 17 and 38 cases.

Baselines, units and sources are described in [the last section](#baselines-and-conditions).

## Comparison with other libraries

The C and Go implementations are faster than AWS-LC in each of the four operations on each of the twelve cores. Key generation and signing see the largest speedups, because they multiply the fixed base point $G$ using precomputed tables, whereas ECDH and verification multiply a point supplied with the call.

IFMA, the 52-bit vector multiply-add in AVX-512, is available on six of the twelve cores: Sapphire, Emerald and Granite Rapids, Zen 4, Zen 5, and Ice Lake. Ice Lake is listed separately because it powers down its wide units during pauses. The other six, Cascade Lake, Zen 3 and the Neoverse N1, V1, V2 and N3, lack IFMA. Zen 2 appears in later tables but was timed without Verified Garbage and is not one of the twelve. The table gives ranges over the cores and both curves. The data for the C implementation come from [small.csv](../bench/results/small.csv), and the data for the other two come from [verified-garbage-cores.csv](../bench/results/verified-garbage-cores.csv).

| speedup over AWS-LC | key generation | ECDH | signing | verification |
|---|---|---|---|---|
| **five cores with IFMA** |  |  |  |  |
| Verified Garbage | 3.3 to 5.3 | 2.1 to 2.9 | 4.2 to 6.6 | 2.8 to 3.8 |
| Go implementation | 4.4 to 6.8 | 2.7 to 4.0 | 4.7 to 9.0 | 3.4 to 5.0 |
| C implementation | 6.0 to 10.7 | 3.4 to 5.3 | 6.4 to 12.6 | 4.2 to 7.2 |
| **Ice Lake** |  |  |  |  |
| Verified Garbage | 3.2 to 3.8 | 2.2 to 2.5 | 3.9 to 4.7 | 3.2 |
| Go implementation | 4.4 to 5.0 | 3.4 to 3.8 | 5.3 to 6.7 | 4.5 to 4.6 |
| C implementation | 6.4 to 7.8 | 3.9 to 4.4 | 7.1 to 8.9 | 5.4 to 5.5 |
| **six cores without IFMA** |  |  |  |  |
| Verified Garbage | 1.4 to 2.9 | 0.8 to 1.7 | 2.4 to 4.4 | 1.1 to 2.3 |
| Go implementation | 2.2 to 4.1 | 1.2 to 2.5 | 2.8 to 6.3 | 1.5 to 3.1 |
| C implementation | 2.8 to 5.7 | 1.7 to 3.4 | 4.2 to 9.3 | 2.4 to 4.5 |

The C implementation and Verified Garbage each run alternately with AWS-LC inside shared processes, and the Go implementation runs in separate processes. The C and Rust implementations [select their backend](A-lifting.md#choice-of-backend-in-c-and-rust) and routines for each curve based only on the processor. Nonces follow RFC 6979 and are derived within the timed call: for the C implementation the benchmark derives them with AWS-LC's HMAC, and Verified Garbage derives them itself. AWS-LC uses its own method.

### Comparison with Verified Garbage

Here the C implementation and Verified Garbage take turns in the same processes. For calls made back to back, margins are narrowest for P-384 on Zen 3, Neoverse V1 and Sapphire Rapids, and widest on Neoverse N1, where the C implementation does most of its multiplication in NEON. The entries are Verified Garbage's time divided by the C implementation's. Over the eight calls of each core, the geometric mean ranges from 1.5 on Sapphire Rapids to 2.7 on N1.

| C implementation over Verified Garbage | P-384 keygen | ECDH | sign | verify | P-521 keygen | ECDH | sign | verify |
|---|---|---|---|---|---|---|---|---|
| Sapphire Rapids | 1.83 | 1.40 | 1.52 | 1.35 | 1.56 | 1.58 | 1.56 | 1.55 |
| Emerald Rapids | 1.67 | 1.51 | 1.47 | 1.49 | 1.71 | 1.79 | 1.63 | 1.68 |
| Granite Rapids | 1.72 | 1.51 | 1.48 | 1.48 | 1.83 | 1.79 | 1.68 | 1.67 |
| Zen 4 | 2.09 | 1.52 | 1.70 | 1.50 | 2.19 | 1.65 | 1.98 | 1.63 |
| Zen 5 | 1.70 | 1.98 | 1.41 | 1.94 | 2.40 | 2.34 | 1.92 | 2.28 |
| Ice Lake | 2.12 | 1.74 | 1.83 | 1.69 | 1.99 | 1.79 | 1.90 | 1.72 |
| Cascade Lake | 1.75 | 1.83 | 1.57 | 1.77 | 1.48 | 1.54 | 1.46 | 1.46 |
| Zen 3 | 1.39 | 1.32 | 1.28 | 1.84 | 1.78 | 1.84 | 1.62 | 1.74 |
| Neoverse N1 | 2.32 | 2.43 | 2.17 | 2.31 | 2.69 | 3.69 | 2.54 | 3.48 |
| Neoverse V1 | 1.38 | 1.47 | 1.39 | 1.39 | 1.99 | 1.81 | 1.93 | 1.72 |
| Neoverse V2 | 1.89 | 1.95 | 1.77 | 1.81 | 1.98 | 1.96 | 1.93 | 1.89 |
| Neoverse N3 | 1.53 | 1.52 | 1.52 | 1.45 | 1.98 | 2.02 | 1.92 | 1.87 |

The lead holds in all 96 cases, both when code, tables and heap come from main memory and when 1 ms of scalar work runs between calls. When that work runs between calls, the ranges over the processes overlap in three cases. One of them is the case with the smallest lead, 3% in ECDH on P-384 on Zen 3. The last row of the next table compares [server costs](01-problem.md#timing-settings), which add the slowdown of the surrounding work to the time of a call. Its largest entries, in key generation and signing, are for Cascade Lake, where most of Verified Garbage's cost comes from that slowdown. Both settings are [noisier](../bench/results/SUMMARY.md#comparison-with-verified-garbage) than calls back to back.

| C implementation over Verified Garbage, calls | key generation | ECDH | signing | verification |
|---|---|---|---|---|
| back to back | 1.38 to 2.69 | 1.32 to 3.69 | 1.28 to 2.54 | 1.35 to 3.48 |
| from main memory | 1.38 to 2.50 | 1.30 to 3.55 | 1.36 to 2.27 | 1.34 to 3.30 |
| 1 ms of work between calls | 1.20 to 8.55 | 1.03 to 3.69 | 1.13 to 5.68 | 1.22 to 3.43 |

If a verifier encounters the same public key repeatedly, it can [precompute tables for that key](08-verification.md#per-key-tables) a single time. Using these per-key tables, which the interface calls a prepared key, the C implementation verifies 5 to 14 times as fast as Verified Garbage does for a key supplied with the call.

### The Go implementation

The Go implementation follows the shared method and has its own assembly for the same kinds of multiplier, except mulx. It has no routines for whole scalar multiplications. Timed back to back in one process with the C implementation, it is slower in every call, by as little as a few percent for P-384 ECDH on Zen 3 and by as much as a factor of two for P-521 ECDH on Neoverse N1. The table below gives its speed relative to the C implementation and to Verified Garbage on the twelve cores.

| Go implementation relative to | C implementation | Verified Garbage |
|---|---|---|
| five cores with IFMA | 0.62 to 0.92 | 1.07 to 1.70 |
| Ice Lake | 0.65 to 0.88 | 1.33 to 1.57 |
| six cores without IFMA | 0.48 to 0.97 | 1.01 to 1.78 |

Back to back, the Go implementation is faster than Verified Garbage in all 96 cases. The smallest lead, 1.2% for verification on P-521 on Cascade Lake, is less than the spread between processes. The per-core geometric mean is lowest on Cascade Lake, at 1.09, and highest on Neoverse N1, at 1.62. With per-key tables, the Go implementation verifies at 4.6 to 9.5 times the speed of Verified Garbage. On Apple's M2 and M4, beside release 0.1.1, the Go implementation leads on P-521 (1.2 to 1.3), is about level in ECDH and verification on P-384 and is behind there in key generation and signing (0.87 to 0.95), while C and Rust lead by 1.35 to 1.76 ([rows](../bench/results/verified-garbage-macs.csv), timed by [speed.c](../bench/mac/speed.c)).

| Go implementation over Verified Garbage | P-384 keygen | ECDH | sign | verify | P-521 keygen | ECDH | sign | verify |
|---|---|---|---|---|---|---|---|---|
| Sapphire Rapids | 1.17 | 1.24 | 1.07 | 1.19 | 1.13 | 1.24 | 1.19 | 1.22 |
| Emerald Rapids | 1.21 | 1.38 | 1.19 | 1.33 | 1.22 | 1.42 | 1.25 | 1.33 |
| Granite Rapids | 1.22 | 1.30 | 1.16 | 1.25 | 1.36 | 1.45 | 1.32 | 1.37 |
| Zen 4 | 1.46 | 1.34 | 1.33 | 1.27 | 1.70 | 1.47 | 1.61 | 1.36 |
| Zen 5 | 1.11 | 1.41 | 1.10 | 1.37 | 1.39 | 1.57 | 1.36 | 1.53 |
| Ice Lake | 1.33 | 1.48 | 1.35 | 1.39 | 1.36 | 1.57 | 1.43 | 1.44 |
| Cascade Lake | 1.04 | 1.16 | 1.04 | 1.11 | 1.14 | 1.07 | 1.14 | 1.01 |
| Zen 3 | 1.20 | 1.27 | 1.15 | 1.19 | 1.30 | 1.17 | 1.29 | 1.14 |
| Neoverse N1 | 1.57 | 1.52 | 1.47 | 1.45 | 1.76 | 1.77 | 1.70 | 1.72 |
| Neoverse V1 | 1.10 | 1.22 | 1.14 | 1.18 | 1.33 | 1.57 | 1.35 | 1.52 |
| Neoverse V2 | 1.28 | 1.42 | 1.28 | 1.36 | 1.55 | 1.78 | 1.55 | 1.75 |
| Neoverse N3 | 1.12 | 1.33 | 1.18 | 1.28 | 1.16 | 1.51 | 1.22 | 1.44 |

For the comparison with Verified Garbage the Go implementation is timed in dedicated processes on machines of the same types as those used for Verified Garbage, and derives its nonces by RFC 6979 with 32 extra random bytes. [Its times](../bench/results/verified-garbage-cores.csv) are in the rows small-go. For back-to-back calls these times exclude the overhead of calling into Go from the benchmark, which is roughly 0.1 µs; for the other calls they include this overhead, which is then 1.4 to 8.7 µs ([conditions](../bench/results/SUMMARY.md#rows-of-the-go-implementation)). The linking and the host have a small effect. Back to back, the times of the four operations vary by up to 1.1% between two separately linked builds, except on Cascade Lake and Ice Lake (2%) and Zen 2 (2.5%), and by up to 0.4% between two Neoverse V1 hosts ([go-links.csv](../bench/results/go-links.csv)). [Its README](../go/README.md#speed) lists times in microseconds alongside those of Go's standard library.

For calls that are not back to back, the lead shrinks, and the number of cases in which it holds depends on the processes in which Verified Garbage is timed. These calls were timed on six cores (Cascade Lake, Ice Lake, Emerald Rapids, Granite Rapids, Neoverse N1 and V1), which gives 48 cases; the other six cores have no such rows for the Go implementation. When Verified Garbage is timed inside the Go implementation's processes (rows with the suffix +go), it is slower than the Go implementation in 38 of the 48 cases after a 1 ms sleep (ratios of 0.81 to 1.7) and in 20 cases for calls from main memory (ratios of 0.70 to 1.7). These processes have more memory to flush, so calls from memory come after a longer pause, and the Go implementation's calls come after the longest pause. Compared with Verified Garbage's times in processes without Go, the Go implementation is slower in 10 cases after a sleep (ratios as low as 0.77, on Emerald Rapids) and in 31 cases for calls from memory (ratios as low as 0.46, on Ice Lake). Next to the Go implementation, Verified Garbage's own calls from memory are slower by a factor of up to 1.9 on Ice Lake, 1.5 on Cascade Lake and 1.1 on the other cores, which suggests that on the first two the [wide units were powered down](11-machine.md#power-down-and-warm-up-of-wide-units).

#### Cost of disabling speculative store bypass

[Disabling speculative store bypass](../go/README.md#disabling-speculative-store-bypass) was timed on three of these cores (run *ssbd* of [small.csv](../bench/results/small.csv)). On these cores, keeping the bypass disabled throughout adds less than 2% to every call of the Go implementation, including verification, which the table omits. Toggling it around the work on secrets with the hook `AroundSecrets` while [the goroutine is pinned](../go/README.md#pinning-the-goroutine) adds 0.9 to 3.2 µs to the calls in the table. The table lists P-384 / P-521 times for back-to-back calls, and its last column uses [stored peer tables](04-variable-base.md#stored-peer-tables), which are comb tables for an ECDH peer's point, computed once and kept private.

| Go implementation, µs | store bypass | generate a key | sign | ECDH | ECDH, stored peer tables |
|---|---|---|---|---|---|
| Ice Lake | enabled | 10.9 / 18.5 | 17.3 / 26.0 | 40.5 / 64.6 | 10.2 / 17.5 |
|  | disabled by AroundSecrets | 12.0 / 19.6 | 18.2 / 27.1 | 41.5 / 66.4 | 11.2 / 18.6 |
|  | disabled throughout | 11.1 / 18.7 | 17.3 / 26.1 | 40.3 / 65.0 | 10.2 / 17.6 |
| Emerald Rapids | enabled | 10.0 / 17.4 | 15.7 / 24.0 | 40.7 / 69.3 | 9.3 / 16.5 |
|  | disabled by AroundSecrets | 12.2 / 19.6 | 17.9 / 26.3 | 43.6 / 72.5 | 11.1 / 18.4 |
|  | disabled throughout | 10.1 / 17.4 | 15.9 / 24.1 | 40.9 / 69.6 | 9.4 / 16.6 |
| Granite Rapids | enabled | 8.2 / 12.9 | 13.3 / 18.8 | 36.7 / 57.3 | 7.7 / 12.2 |
|  | disabled by AroundSecrets | 10.2 / 14.8 | 15.5 / 20.9 | 39.4 / 60.0 | 9.3 / 13.8 |
|  | disabled throughout | 8.3 / 12.8 | 13.5 / 19.0 | 36.9 / 57.6 | 7.6 / 12.0 |

The ratios to Verified Garbage above were measured without `AroundSecrets`, whose overhead is comparable to the Go implementation's lead in P-384 key generation and signing. The overhead equals or exceeds that lead on Granite Rapids, and in key generation on Emerald Rapids. The overhead was benchmarked only on the three cores of the table. On three other cores the lead in these two calls is 0.7 and 1.0 µs (Zen 5), 1.2 and 1.6 µs (Cascade Lake), and 2.0 and 1.3 µs (Sapphire Rapids). For the C implementation, disabling the bypass costs at most 3.4% on eight x86-64 cores when detection chooses the backend ([ssbd.csv](../bench/results/tuning/ssbd.csv)).

### Ice Lake

The rate of calls matters on Ice Lake, the [default core](01-problem.md#timing-settings) of the timings in the chapters. Detection selects ifma, which uses 256-bit registers there. With [`FASTP_NARROW`](../code/small/C.md#choosing-the-backend), a caller whose calls are infrequent can choose ifma128, which has no instruction wider than 128 bits. Back to back, ifma128 takes 1.4 to 1.8 times as long as ifma. After a pause of 1 ms it takes 0.46 to 0.74 times as long, since its calls cost nearly what they cost back to back, while calls of ifma wait for the [wide units](11-machine.md#power-down-and-warm-up-of-wide-units). The table does not include calls that use stored tables, for which the ratios are lowest. Keeping the units on with a `memcpy` of 1 KiB every 0.4 ms restores the speed of ifma on P-384. On P-521 the calls of ifma then lower the clock for the work that follows, and ifma128 still costs only 0.5 to 0.6 times as much.

The table lists P-384 / P-521 ([loaded.csv](../bench/results/loaded.csv)). In the rows with work between calls, the entries are server costs.

| Ice Lake, µs |  | key generation | ECDH | signing | verification |
|---|---|---|---|---|---|
| back to back | AWS-LC | 54.9 / 81.8 | 152 / 221 | 91.2 / 174 | 208 / 346 |
|  | ifma | 7.0 / 12.8 | 34.5 / 57.3 | 12.8 / 19.6 | 38.1 / 63.1 |
|  | ifma128 | 12.7 / 20.8 | 57.0 / 92.7 | 18.7 / 27.7 | 62.7 / 102 |
| after 1 ms of sleep | AWS-LC | 58.8 / 86.5 | 152 / 222 | 96.0 / 179 | 210 / 347 |
|  | ifma | 22.8 / 43.3 | 101 / 132 | 33.2 / 55.5 | 105 / 139 |
|  | ifma128 | 13.0 / 21.2 | 57.5 / 93.3 | 22.2 / 31.0 | 63.4 / 103 |
| 1 ms of scalar work | AWS-LC | 58.4 / 86.9 | 152 / 222 | 96.1 / 179 | 210 / 347 |
|  | ifma | 22.8 / 43.3 | 114 / 179 | 33.8 / 56.2 | 119 / 183 |
|  | ifma128 | 12.9 / 20.9 | 57.0 / 93.4 | 22.2 / 31.3 | 63.6 / 102 |
| the same with a copy | AWS-LC | 55.2 / 82.6 | 152 / 222 | 91.7 / 174 | 209 / 346 |
|  | ifma | 7.1 / 42.6 | 34.9 / 157 | 13.1 / 51.8 | 38.5 / 172 |
|  | ifma128 | 12.9 / 21.2 | 57.5 / 93.7 | 18.8 / 27.9 | 63.5 / 103 |

Figure E.1 shows the backends next to each other on this core.

<img src="../figures/00-speed.png" width="540" alt="Bar chart of thousand cycles per call at the scalar clock, warm, on Ice Lake, for P-384 and P-521, colored by register width, all panels on the same scale. ECDH: AWS-LC 530 and 772, portable 506 and 746, mulx 329 and 487, ifma128 200 and 324, avx2 296 and 412, ifma 121 and 201, X25519 in AWS-LC 85. Signing: AWS-LC 319 and 607, portable 125 and 191, mulx 86 and 125, ifma128 65 and 97, avx2 83 and 101, ifma 45 and 68, Ed25519 in AWS-LC 30. Verification: AWS-LC 728 and 1,208, portable 558 and 824, mulx 366 and 545, ifma128 220 and 357, avx2 328 and 450, ifma 133 and 221, Ed25519 in AWS-LC 133.">

*Figure E.1. AWS-LC and the C implementation by backend on Ice Lake, back to back, in cycles at the scalar clock ([data](../bench/results/headline.csv)). Only one bar uses a routine: signing on P-384 with ifma, the default, uses the routine for $[k]G$.*

## Sources of the speedup

### By backend

Without routines, the C implementation runs the [shared method](A-lifting.md#design-of-the-c-and-rust-implementations) on every backend. Benchmark builds that [change the CPU feature word](#backends-and-options), the bits passed to `fastp_init`, therefore split its speedup over AWS-LC into four factors: one from AWS-LC to portable C, two between backends (the backends keep the method, though not the [layout of the stored comb](#other-methods)), and one for the routines. Figure E.2 gives the timings on Zen 4. The tables list the factors for P-384 / P-521 on the six IFMA cores, taken from the run *builds* in [small.csv](../bench/results/small.csv), where AWS-LC and these builds execute in the same processes.

<img src="../figures/E-builds.png" width="540" alt="Bar chart of microseconds per call, back to back, on Zen 4, for P-384 and P-521, all panels on the same scale. [k]G: AWS-LC 47.8 and 76.8, portable 25.9 and 40.4, mulx 16.0 and 24.9, avx2 11.9 and 15.2, ifma 6.0 and 9.7, with routine 5.1 and 9.7. ECDH: AWS-LC 135 and 228, portable 144 and 203, mulx 95.5 and 139, avx2 70.0 and 94.6, ifma 30.9 and 50.9. Signing: AWS-LC 79.1 and 160, portable 32.9 and 49.2, mulx 22.0 and 32.0, avx2 17.9 and 22.4, ifma 11.0 and 15.4, with routine 10.3 and 15.4. Verification: AWS-LC 187 and 326, portable 158 and 224, mulx 105 and 155, avx2 76.8 and 103, ifma 33.1 and 54.5.">

*Figure E.2. AWS-LC and the C implementation on Zen 4: four backends without routines, and the default, with this core's only routine, $[k]G$ on P-384.*

| ECDH | AWS-LC to portable C | to mulx | to ifma | to routines | all four |
|---|---|---|---|---|---|
| Ice Lake | 1.05 / 1.04 | 1.53 / 1.53 | 2.74 / 2.43 | 1.00 / 1.00 | 4.39 / 3.86 |
| Sapphire Rapids | 1.04 / 1.12 | 1.43 / 1.33 | 2.10 / 1.90 | 1.14 / 1.20 | 3.54 / 3.40 |
| Emerald Rapids | 1.04 / 1.17 | 1.42 / 1.26 | 2.57 / 2.32 | 1.00 / 1.10 | 3.81 / 3.78 |
| Granite Rapids | 1.05 / 1.17 | 1.45 / 1.25 | 2.47 / 2.44 | 1.00 / 1.07 | 3.77 / 3.83 |
| Zen 4 | 0.94 / 1.12 | 1.51 / 1.46 | 3.09 / 2.72 | 1.00 / 1.00 | 4.36 / 4.48 |
| Zen 5 | 1.00 / 1.13 | 1.42 / 1.40 | 3.30 / 3.35 | 1.00 / 1.00 | 4.66 / 5.33 |

| [k]G | AWS-LC to portable C | to mulx | to ifma | to routines | all four |
|---|---|---|---|---|---|
| Ice Lake | 1.97 / 1.84 | 1.60 / 1.65 | 2.36 / 2.24 | 1.15 / 1.00 | 8.50 / 6.77 |
| Sapphire Rapids | 2.02 / 2.01 | 1.48 / 1.53 | 2.32 / 1.86 | 1.15 / 1.10 | 7.93 / 6.29 |
| Emerald Rapids | 2.02 / 2.08 | 1.48 / 1.45 | 2.55 / 1.94 | 1.00 / 1.11 | 7.60 / 6.56 |
| Granite Rapids | 2.05 / 2.08 | 1.49 / 1.48 | 2.32 / 2.51 | 1.16 / 1.00 | 8.22 / 7.73 |
| Zen 4 | 1.85 / 1.90 | 1.62 / 1.62 | 2.65 / 2.57 | 1.18 / 1.00 | 9.33 / 7.94 |
| Zen 5 | 1.96 / 1.98 | 1.59 / 1.70 | 3.08 / 3.13 | 1.00 / 1.17 | 9.56 / 12.37 |

- *AWS-LC to portable C.* This step compares the portable backend, a bytecode interpreter in compiled C, with AWS-LC's code backed by s2n-bignum's assembly, and it also switches the method. For $[k]G$ the C code uses a [comb](05-fixed-base.md) with columns [summed as trees over common denominators](03-addition.md#levels-and-trees) and is faster by a factor of 1.8 to 2.1. In ECDH, which consists largely of doublings, the two differ by no more than 18%.
- *To mulx.* Moving the interpreter into assembly, together with its field arithmetic ([chapter 9](09-field-scalar.md)) and [table scans](05-fixed-base.md#batched-table-scans), makes the code faster by a factor of 1.25 to 1.7. Here both sides multiply in general-purpose registers. The programs on mulx are faster than AWS-LC by factors of 1.4 to 1.6 in ECDH and 3.0 to 3.4 in $[k]G$; with mulx's routines the factors are 1.7 to 1.9 in ECDH and 3.0 to 3.8 in $[k]G$ ([ratios](../bench/results/ratios-more.txt)).
- *To ifma.* Multiplications execute four at a time in lanes, or eight at a time on some cores when eight are independent ([chapter 10](10-field-vector.md)), and the $[k]G$ comb on P-384 grows from four columns to eight. This step gives the biggest gain in ECDH on every core, a factor of 1.9 to 3.35. The gain depends on formulas that expose four independent multiplications per round, for example the doubling in the [slope plane](02-doubling.md#the-slope-plane). It is smallest on Sapphire Rapids, where the [fences](#backends-and-options) cost most, and largest on Zen 5, where the long loops run in 512 bits.
- *To routines.* The factor is 1.00 for a call that has no routine on the core.

### By step

AWS-LC spends 527 thousand core cycles on a P-384 ECDH on Ice Lake; the C implementation spends 119 thousand. The ratio of 4.4 is the product of two factors. Like AWS-LC, the backend mulx multiplies 64-bit words in general registers. With [its routines](../code/small/MACHINE.md#routines) it spends 274 thousand cycles, a factor of 1.92. The second factor, 2.3, comes from switching to ifma and is smaller than in the table above, because here mulx has its routines.

The second factor hardly moves. It is 2.2 to 2.3 on either curve, in ECDH and in the fixed-base multiplication $[k]G$. The first factor ranges from 1.83 for ECDH on P-521 to 3.65 for $[k]G$ on P-384, and it combines many changes. To separate them, we turn AWS-LC's computation on paper into that of mulx, making one change in each step. After each step we count the operations that remain and multiply the counts by the measured times of s2n-bignum's routines, which AWS-LC builds on. Figure E.3 plots [the outcome](../figures/src/experiments/waterfall/results/steps.txt), with its labels explained in the table below the figure.

<img src="../figures/E-waterfall.png" width="540" alt="Two staircase charts of the speedup over AWS-LC by step, from AWS-LC to the C implementation, on one logarithmic axis from 10 to 1,000 thousand core cycles per call, with warm calls on Ice Lake. P-384 and P-521 are in each row. ECDH starts from AWS-LC at 527 and 767. I/O and inversion divide its time by 1.01 and 1.00, lookups and other by 1.05 and 1.02, and windows and table by 1.12 and 1.14. Formulas multiply the time by 1.01 and divide it by 1.05. Field additions divide it by 1.13 and 1.22 and multiplications by 1.46 and 1.24, down to mulx at 274 and 418; ifma divides by 2.31 and 2.16, to 119 and 193. [k]G starts from AWS-LC at 183 and 285. I/O and inversion divide its time by 1.01 and 1.00, lookups and other by 1.57 and 1.61, fewer points by 1.39 and 1.35, formulas by 1.25 and 1.18, field additions by 1.08 and 1.14 and multiplications by 1.23 and 1.04, down to mulx at 50 and 94; ifma divides by 2.23 and 2.29, to 22 and 41.">

*Figure E.3. The speedup from AWS-LC to the C implementation, broken into steps. Dots are timed calls. The steps down to mulx are operation counts, costed with s2n-bignum's routines, which are timed in the same process. A step marked × is a loss.*

| step | change |
|---|---|
| I/O, inversion | for what AWS-LC does around its scalar multiplication we substitute our checks, conversions, [inversion](07-inversion.md) and clearing, and in ECDH the [random scale](04-variable-base.md#random-scale) |
| lookups, other | all work in AWS-LC's scalar multiplication that is not one of its point operations is dropped; for $[k]G$, which AWS-LC adds up in C, calling a function for every field operation, s2n-bignum's mixed addition in assembly is also substituted for that addition |
| windows, table (ECDH) | [six-bit windows](04-variable-base.md#single-table-windowed-method) with mixed additions, from a [table over a common denominator](03-addition.md#tables-of-odd-multiples), replace five-bit windows with full additions |
| fewer points ($[k]G$) | [combs](05-fixed-base.md) cut the number of additions and doublings, and their tables are about as large as AWS-LC's |
| formulas | AWS-LC's counts of multiplications and squarings are swapped for ours |
| field additions | whatever the point operations cost beyond their multiplications is taken out |
| multiplications | what is left of the gap to the timed call, with our additions, subtractions and table lookups included |

For ECDH the largest gains on the way to mulx come in the steps for field additions and multiplications, which together cover the field arithmetic. For $[k]G$ the earlier steps contribute more: the work other than the point operations, fewer points to add, and formulas that add them with fewer multiplications. Replacing AWS-LC's additions in C makes up 43% of the step for lookups and other work on P-384 and 30% of it on P-521. The time of our own lookups is part of the step for multiplications.

The formulas step counts only multiplications. For $[k]G$ that captures the gain: [doubling as two sums](03-addition.md#doubling-as-two-sums) removes multiplications on P-384 for a factor of 1.25, and [trees over a common denominator](03-addition.md#levels-and-trees) with [steps through a parabola](03-addition.md#addition-through-a-parabola) remove them on P-521 for a factor of 1.18. For ECDH, which is mostly doublings, the factors are 0.99 and 1.05. On P-521 a [doubling in seven multiplications](02-doubling.md#seven-multiplications) cuts a window from 59 multiplications to 54. The [doubling in tangent coordinates](02-doubling.md#tangent-coordinates) on P-384 has eight multiplications, as many as the standard one, but fewer of them are squarings (in a window, 33M + 26S with it and 26M + 33S with the standard doubling), and its savings in reductions and linear operations appear in the next two steps.

How the gain is divided between the steps for field additions and for multiplications depends on the assumed cost of a multiplication, so the two are best read together. Together they speed up ECDH by a factor of 1.65 on P-384 and 1.50 on P-521. To estimate how much comes from the multiplications and squarings themselves, we [timed them separately](09-field-scalar.md#comparison-with-s2n-bignum) in two chains and timed those of s2n-bignum in the same way. This is an estimate, because inside the routines the same methods mostly run inlined and fused with the sums around them. On P-384 the time saved over s2n-bignum is about as large as the whole step for multiplications. Our products do not use Montgomery's method but reduce with [two folds](09-field-scalar.md#reduction-for-p-384) that add the high words back in. On P-521 the saving is two thirds of that step, and all of it comes from the multiplication, which works on [unsaturated limbs and forms its sums in vector registers](09-field-scalar.md#vector-assisted-multiplication-for-p-521). Additions that skip carry propagation gain as well, though they are not timed separately.

The factors change with the order of the steps: the later a step comes, the larger it appears. Timings that compare the techniques with each other on comparable test kernels are in [chapter 15](15-worth.md#measured-gains).

<details><summary>Details of the decomposition</summary>

[One program](../figures/src/experiments/waterfall/) times in core cycles both the calls and the routines from which the step costs of figure E.3 are derived. Although detection picks ifma on Ice Lake, the program requests mulx there, with the routines that Cascade Lake runs. [counts.csv](../figures/src/experiments/waterfall/results/counts.csv) gives every operation count together with its source. AWS-LC's counts come from its source files. For mulx, the count covers the multiplications and squarings that a call executes. The ECDH starting point for AWS-LC is 388 doublings and 83 additions on P-384, and 528 doublings and 111 additions on P-521. A table over a common denominator needs a doubling in which the curve coefficient $a$ does not appear, and that doubling is counted in the formulas step. For $[k]G$, the step to fewer points uses the following counts and table sizes, taken before the formulas step replaces our doublings and additions. On P-521 mulx has no routine for $[k]G$ and runs the comb as a bytecode program.

| | P-384 additions | doublings | table | P-521 additions | doublings | table |
|---|---|---|---|---|---|---|
| AWS-LC | 78 | 15 | 30 KiB | 106 | 15 | 61 KiB |
| mulx | 52 | 13 | 30 KiB | 79 | 7 | 72 KiB |

The step to ifma also changes the method. ECDH runs [the shared method](../code/small/README.md#method), a [run-time comb](04-variable-base.md#run-time-comb) whose bases come from doublings in the [slope plane](02-doubling.md#the-slope-plane), two rounds of four multiplications each. $[k]G$ runs [a comb in four lanes](../code/small/gen/comb384.go) on P-384, and on P-521 it runs the program with eleven tables instead of ten.

On Cascade Lake the first five steps match those on Ice Lake to within 0.07. The step for multiplications gives factors of 1.62 and 1.13 for ECDH, and factors of 1.25 and 0.94 for $[k]G$.

</details>

## The C and Rust implementations

With IFMA, the [C implementation](../code/small/README.md) completes a P-384 ECDH in 19 to 42 µs, while AWS-LC needs 91 to 152 µs. Without IFMA, including on Zen 2 and on two Macs (Apple M2 and M4), its ECDH is faster than that of AWS-LC by a factor of 1.6 to 3.4. Back to back, the times of the Rust implementation on the server cores are 0.91 to 1.06 times those of the C implementation. Every other time given for our code in this section is a time of the C implementation.

The first three tables are in microseconds per call. Each core's row follows the AWS-LC row measured in the same processes and names the [backend](../code/small/README.md#backends) that the C implementation chooses for the processor; of two names, the first is for P-384 and the second for P-521. The column "per-key tables" is a verification with tables computed once for the public key, which is the same in every call. Because the hosts run at different clock frequencies, times can be compared within a core but not across cores; [the summary](../bench/results/SUMMARY.md#by-backend) has them in cycles.

| µs | P-384 keygen | ECDH | sign | verify | per-key tables | P-521 keygen | ECDH | sign | verify | per-key tables |
|---|---|---|---|---|---|---|---|---|---|---|
| Cascade Lake, AWS-LC | 65.0 | 178 | 109 | 245 |  | 96.2 | 247 | 216 | 407 |  |
| C implementation (mulx) | 17.9 | 85.0 | 25.7 | 97.4 | 29.7 | 33.9 | 146 | 43.1 | 169 | 48.7 |
| Ice Lake, AWS-LC | 54.9 | 152 | 91.2 | 208 |  | 81.9 | 221 | 174 | 346 |  |
| C implementation (ifma) | 7.0 | 34.5 | 12.8 | 38.2 | 9.5 | 12.8 | 57.2 | 19.6 | 63.1 | 14.6 |
| Sapphire Rapids, AWS-LC | 52.8 | 147 | 80.2 | 195 |  | 82.0 | 219 | 156 | 315 |  |
| C implementation (ifma) | 7.2 | 41.6 | 12.5 | 46.5 | 9.8 | 13.7 | 64.4 | 19.6 | 73.2 | 17.6 |
| Emerald Rapids, AWS-LC | 52.9 | 148 | 80.9 | 196 |  | 82.1 | 218 | 156 | 316 |  |
| C implementation (ifma) | 7.5 | 38.8 | 12.4 | 42.5 | 9.2 | 13.2 | 57.8 | 19.0 | 66.3 | 17.1 |
| Granite Rapids, AWS-LC | 42.9 | 118 | 65.2 | 159 |  | 67.1 | 178 | 126 | 257 |  |
| C implementation (ifma) | 5.6 | 31.6 | 9.9 | 34.6 | 7.7 | 9.2 | 46.5 | 14.0 | 52.6 | 11.1 |

| µs | P-384 keygen | ECDH | sign | verify | per-key tables | P-521 keygen | ECDH | sign | verify | per-key tables |
|---|---|---|---|---|---|---|---|---|---|---|
| Zen 2, AWS-LC | 58.8 | 166 | 95.0 | 225 |  | 98.4 | 284 | 199 | 422 |  |
| C implementation (avx2) | 20.2 | 101 | 26.6 | 69.9 | 25.4 | 24.5 | 111 | 32.6 | 126 | 30.8 |
| Zen 3, AWS-LC | 51.5 | 144 | 84.1 | 197 |  | 81.6 | 237 | 168 | 342 |  |
| C implementation (avx2) | 14.2 | 74.9 | 19.4 | 56.2 | 17.4 | 17.6 | 75.9 | 23.8 | 86.3 | 21.3 |
| Zen 4, AWS-LC | 48.2 | 136 | 79.1 | 187 |  | 77.2 | 228 | 160 | 326 |  |
| C implementation (ifma) | 6.3 | 30.8 | 10.2 | 33.0 | 7.7 | 10.9 | 50.5 | 15.3 | 54.5 | 11.7 |
| Zen 5, AWS-LC | 33.2 | 90.5 | 53.6 | 124 |  | 54.8 | 150 | 110 | 221 |  |
| C implementation (ifma) | 4.1 | 19.5 | 7.0 | 21.0 | 4.5 | 5.1 | 28.1 | 8.7 | 30.6 | 6.4 |

| µs | P-384 keygen | ECDH | sign | verify | per-key tables | P-521 keygen | ECDH | sign | verify | per-key tables |
|---|---|---|---|---|---|---|---|---|---|---|
| Neoverse N1, AWS-LC | 105 | 312 | 209 | 455 |  | 209 | 678 | 510 | 1,037 |  |
| C implementation (neon) | 31.6 | 168 | 39.7 | 187 | 40.6 | 44.7 | 204 | 55.1 | 231 | 58.8 |
| Neoverse V1, AWS-LC | 65.4 | 194 | 106 | 260 |  | 109 | 304 | 222 | 457 |  |
| C implementation (words, neon) | 18.6 | 91.7 | 22.3 | 104 | 26.3 | 23.2 | 132 | 28.1 | 150 | 38.2 |
| Neoverse V2, AWS-LC | 58.5 | 168 | 87.0 | 221 |  | 97.4 | 264 | 180 | 380 |  |
| C implementation (sve) | 11.7 | 62.2 | 15.1 | 70.9 | 16.3 | 18.6 | 100 | 22.9 | 112 | 25.4 |
| Neoverse N3, AWS-LC | 58.5 | 167 | 88.6 | 222 |  | 110 | 341 | 197 | 463 |  |
| C implementation (sve) | 13.9 | 79.2 | 17.0 | 88.6 | 20.6 | 19.3 | 101 | 23.1 | 117 | 35.1 |
| Apple M2, AWS-LC | 39.6 | 117 | 66.5 | 162 |  | 57.3 | 167 | 130 | 261 |  |
| C implementation (words, neon) | 7.7 | 55.5 | 9.5 | 62.4 | 14.2 | 16.5 | 76.3 | 19.0 | 85.3 | 20.5 |
| Apple M4, AWS-LC | 27.8 | 70.4 | 46.3 | 104 |  | 39.1 | 97.3 | 81.2 | 163 |  |
| C implementation (words, neon) | 5.7 | 36.5 | 6.9 | 40.5 | 10.1 | 9.8 | 57.3 | 11.5 | 63.0 | 14.8 |

On Zen 2 and Zen 3 a P-384 verification costs less than an ECDH. As its inputs are public, it multiplies [in floating point](../code/small/MACHINE.md#verification-in-floating-point), and the code does not multiply secrets in that way.

Each timed call of the C implementation includes decoding and validating the point and the generation of its randomness. Key generation draws its scalar, and ECDH draws the seed of the [random scale](04-variable-base.md#random-scale) that blinds the peer's point. Signing derives its nonce by RFC 6979 on the server cores, and on the Macs by one hash of the key, the digest and random bytes. Relative to AWS-LC, signing gains more than key generation on P-521 and on the cores without IFMA. For P-384, signing in AWS-LC needs 82 to 139 thousand cycles beyond its $[k]G$ (260 thousand on Neoverse N1), and for P-521 it needs 231 to 373 thousand (754 thousand on Neoverse N1). Presumably most of this time is spent on the inversion modulo $n$.

The tables come from [small.csv](../bench/results/small.csv), written by [small_rows.py](../bench/small_rows.py). On the server cores the code is compiled with gcc 13, and each figure is a median over eight to twelve processes. The Macs are virtual machines, timed on their performance cores by [a simpler program](../bench/mac/speed.c) compiled with clang 22 ([columns and hosts](../bench/results/SUMMARY.md#the-c-and-rust-implementations), [versions](../bench/VERSIONS.md)).

### Backends and options

In every call that does not build tables, the portable C takes 1.3 to 6.3 times as long as the default. In the tables below, each entry gives, for P-384 / P-521, the time of a call under [another CPU feature word](../bench/VERSIONS.md#builds-of-the-c-implementation) divided by its time with the detected backend, which each row names. Both sides run bytecode programs without routines; the one exception is the column that names routines. A blank cell or a dash means that the core lacks the feature, or that the build equals the default.

| ECDH, x86-64 | portable | mulx | mulx, routines | avx2 | ifma128 | no 512 bits | no fences |
|---|---|---|---|---|---|---|---|
| Cascade Lake (mulx) | 1.63 / 1.63 |  |  | 1.19 / 1.00 |  |  |  |
| Ice Lake (ifma) | 4.19 / 3.71 | 2.74 / 2.43 | 2.30 / 2.11 | 2.45 / 2.05 | 1.65 / 1.62 |  |  |
| Sapphire Rapids (ifma) | 3.00 / 2.52 | 2.10 / 1.90 | 1.76 / 1.70 | 2.17 / 1.88 | 1.30 / 1.26 |  | 0.79 / 0.88 |
| Emerald Rapids (ifma) | 3.66 / 2.94 | 2.57 / 2.32 | 2.16 / 1.99 | 2.38 / 2.07 | 1.58 / 1.54 | 1.00 / – | 0.97 / 0.97 |
| Granite Rapids (ifma) | 3.57 / 3.05 | 2.47 / 2.44 | 2.06 / 2.17 | 2.55 / 2.08 | 1.59 / 1.60 | – / 1.00 | 0.94 / 1.00 |
| Zen 2 (avx2) | 1.64 / 1.94 | 1.16 / 1.20 | 0.95 / 0.97 | 1.00 / 1.00 |  |  |  |
| Zen 3 (avx2) | 1.91 / 2.09 | 1.30 / 1.44 | 1.09 / 1.26 | 1.00 / 1.00 |  |  |  |
| Zen 4 (ifma) | 4.66 / 3.99 | 3.09 / 2.72 | 2.57 / 2.37 | 2.27 / 1.86 | 1.64 / 1.62 |  |  |
| Zen 5 (ifma) | 4.68 / 4.70 | 3.30 / 3.35 | 2.56 / 2.97 | 3.04 / 2.87 | 2.12 / 2.31 | 1.27 / 1.42 |  |

| key generation, x86-64 | portable | mulx | mulx, routines | avx2 | ifma128 | no 512 bits | no fences |
|---|---|---|---|---|---|---|---|
| Cascade Lake (mulx) | 1.65 / 1.77 |  |  | 1.16 / 0.90 |  |  |  |
| Ice Lake (ifma) | 3.56 / 3.52 | 2.25 / 2.16 | 1.90 / 2.16 | 2.10 / 1.63 | 1.60 / 1.62 |  |  |
| Sapphire Rapids (ifma) | 3.27 / 2.79 | 2.23 / 1.82 | 1.88 / 1.82 | 2.31 / 1.63 | 1.57 / 1.38 |  | 1.00 / 0.96 |
| Emerald Rapids (ifma) | 3.58 / 2.76 | 2.43 / 1.90 | 2.05 / 1.90 | 2.26 / 1.53 | 1.71 / 1.42 | 1.08 / – | 1.02 / 0.89 |
| Granite Rapids (ifma) | 3.31 / 3.58 | 2.24 / 2.43 | 1.85 / 2.43 | 2.24 / 1.90 | 1.62 / 1.83 | – / 1.11 | 0.99 / 1.02 |
| Zen 2 (avx2) | 1.66 / 2.20 | 1.07 / 1.33 | 0.94 / 1.34 | 1.00 / 1.00 |  |  |  |
| Zen 3 (avx2) | 1.95 / 2.47 | 1.24 / 1.61 | 1.10 / 1.61 | 1.00 / 1.00 |  |  |  |
| Zen 4 (ifma) | 3.78 / 3.79 | 2.38 / 2.37 | 2.13 / 2.37 | 1.84 / 1.50 | 1.58 / 1.65 |  |  |
| Zen 5 (ifma) | 4.32 / 4.81 | 2.77 / 2.87 | 2.35 / 2.87 | 2.53 / 2.18 | 2.09 / 2.29 | 1.26 / 1.31 |  |

| AArch64 | ECDH: portable | neon | no SVE2 | key generation: portable | neon | no SVE2 |
|---|---|---|---|---|---|---|
| Neoverse N1 (neon) | 3.30 / 4.07 |  |  | 2.98 / 3.27 |  |  |
| Neoverse V1 (words, neon) | 3.46 / 1.84 | 1.40 / 1.22 |  | 2.87 / 1.74 | 1.24 / 1.11 |  |
| Neoverse V2 (sve) | 3.72 / 2.02 | 1.62 / 1.45 | 1.18 / 1.18 | 3.43 / 2.15 | 1.48 / 1.36 | 1.12 / 1.20 |
| Neoverse N3 (sve) | 3.16 / 1.56 | 1.51 / 1.25 | 1.24 / 1.19 | 2.69 / 1.59 | 1.27 / 1.09 | 1.03 / 1.03 |
| Apple M2 (words, neon) | 1.70 / 1.76 | 1.78 / 1.43 |  | 1.74 / 1.66 | 1.57 / 1.25 |  |
| Apple M4 (words, neon) | 1.50 / 1.50 | 1.27 / 1.09 |  | 1.61 / 1.57 | 1.30 / 1.07 |  |

In the column "no 512 bits", ifma is limited to 256 bits in the places where the default goes beyond 256 bits. On Zen 5 these places are long loops and runs of eight products. On Emerald Rapids for P-384 and on Granite Rapids for P-521 they are key generation, signing and calls on stored tables. The fences meant here are those that [pace IFMA multiplications](11-machine.md#implementation). On AArch64, clearing SVE2 yields the backend words on P-384, and on P-521 it yields neon with a second multiplication in general registers. The column neon also clears `FASTP_PAIRS`, the bit that moves products into the general registers ([chapter 10](10-field-vector.md#neon-and-sve2)). On Neoverse V1, V2 and N3, setting [DIT](13-constant-time.md#dit-and-landing-pads-on-arm) changes every call by less than 1%.

Back to back, another feature word beats the default, routines included, by about 3% or more in four cases.

- Without fences, the programs are faster in ECDH and verification on P-384, by 3% on Emerald Rapids, 5 to 6% on Granite Rapids and 10 to 11% on Sapphire Rapids. On Sapphire Rapids and Emerald Rapids they are faster by 5 to 13% in calls on the stored tables of P-521 as well. [Spaced calls](#cold-and-spaced-calls) show what the fences gain.
- On Cascade Lake, avx2 is faster on P-521 in key generation, signing and calls on stored tables (0.78 to 0.95 of the time), but it [lowers the clock](11-machine.md#frequency-levels) for the work around the call.
- On Zen 2, mulx with its routine is faster in P-384 key generation (by 6%) and signing (by 3%). When the sibling thread is busy, it slows avx2 more than mulx, and mulx is then 1.2 to 1.7 times as fast as the default for P-384 on Zen 2 and Zen 3. The exceptions are verification without tables, in which the default is faster, and ECDH on Zen 2, in which both run the same routine ([loaded.csv](../bench/results/loaded.csv)).
- On the efficiency cores of Apple's M4, P-384 ECDH and verification are faster without the routine for $[k]P$ (in ECDH, 106 µs without it and 124 with it).

The speed of the portable backend depends on the compiler. The next table divides its time from clang and its time in Rust by its time from gcc. On x86-64 the times from the two C compilers are within 11% of each other. On Neoverse V1, V2 and N3, gcc's code for P-384 takes nearly twice as long as clang's in ECDH and verification, and in those two operations it is slower than AWS-LC, which clang's code is not.

| portable code over gcc 13 | ECDH: clang 18 | Rust | key generation: clang 18 | Rust |
|---|---|---|---|---|
| Cascade Lake | 0.99 / 1.05 | 1.11 / 1.24 | 0.97 / 1.00 | 1.14 / 1.23 |
| Ice Lake | 0.99 / 1.03 | 1.10 / 1.16 | 0.96 / 0.98 | 1.16 / 1.13 |
| Sapphire Rapids | 0.97 / 1.02 | 1.00 / 1.12 | 0.96 / 1.00 | 1.09 / 1.09 |
| Emerald Rapids | 0.97 / 1.01 | 1.00 / 1.14 | 0.95 / 0.99 | 1.09 / 1.11 |
| Granite Rapids | 0.97 / 1.00 | 1.02 / 1.12 | 0.95 / 0.99 | 1.11 / 1.09 |
| Zen 2 | 0.96 / 1.03 | 1.11 / 1.21 | 0.94 / 1.00 | 1.14 / 1.21 |
| Zen 3 | 1.11 / 1.02 | 1.05 / 1.15 | 1.03 / 0.98 | 1.04 / 1.12 |
| Zen 4 | 1.08 / 1.03 | 1.04 / 1.13 | 1.03 / 0.99 | 1.06 / 1.13 |
| Zen 5 | 0.94 / 1.00 | 1.05 / 1.12 | 0.92 / 0.97 | 1.10 / 1.08 |
| Neoverse N1 | 0.83 / 1.04 | 0.88 / 1.03 | 0.84 / 1.03 | 0.96 / 1.07 |
| Neoverse V1 | 0.53 / 1.09 | 0.68 / 1.18 | 0.60 / 1.04 | 0.86 / 1.23 |
| Neoverse V2 | 0.55 / 1.14 | 0.69 / 1.21 | 0.61 / 1.10 | 0.86 / 1.30 |
| Neoverse N3 | 0.55 / 1.17 | 0.69 / 1.13 | 0.62 / 1.09 | 0.81 / 1.05 |

### Routines against programs

On most cores some scalar multiplications run as [routines](../code/small/MACHINE.md#routines), each of which computes a whole $[k]G$ or $[k]P$ in assembly and has its own representation, tables and formulas. The table gives the ratio of the time of a call with `FASTP_TUNED`, the bit that lets routines run, cleared to its time with the bit set, back to back, for P-384 / P-521. Calls that run a routine are 1.1 to 1.4 times as fast in key generation and 1.07 to 1.3 times as fast in ECDH; on Zen 2 the routine for $[k]P$ on P-384 gains 4% on an idle core. Verification in floating point has the largest gains, 1.5 and 1.7. Neoverse N1 has no routine.

| programs over routines | key generation | ECDH | signing | verification |
|---|---|---|---|---|
| Cascade Lake | 1.22 / 1.00 | 1.31 / 1.18 | 1.15 / 1.00 | 1.27 / 1.14 |
| Ice Lake | 1.13 / 1.00 | 1.00 / 1.00 | 1.07 / 1.00 | 1.00 / 1.00 |
| Sapphire Rapids | 1.13 / 1.10 | 1.14 / 1.20 | 1.07 / 1.05 | 1.12 / 1.16 |
| Emerald Rapids | 1.00 / 1.11 | 1.00 / 1.10 | 1.00 / 1.06 | 1.00 / 1.05 |
| Granite Rapids | 1.15 / 1.00 | 1.00 / 1.07 | 1.06 / 1.00 | 1.00 / 1.04 |
| Zen 2 | 1.00 / 1.00 | 1.04 / 1.22 | 1.00 / 1.00 | 1.67 / 1.17 |
| Zen 3 | 1.00 / 1.00 | 1.00 / 1.31 | 1.00 / 1.00 | 1.46 / 1.25 |
| Zen 4 | 1.14 / 1.00 | 1.00 / 1.00 | 1.07 / 1.00 | 1.00 / 1.00 |
| Zen 5 | 1.00 / 1.15 | 1.00 / 1.00 | 1.00 / 1.08 | 1.00 / 1.00 |
| Neoverse V1 | 1.00 / 1.29 | 1.00 / 1.00 | 1.00 / 1.24 | 1.00 / 1.00 |
| Neoverse V2 | 1.13 / 1.10 | 1.15 / 1.00 | 1.10 / 1.08 | 1.11 / 1.00 |
| Neoverse N3 | 1.15 / 1.43 | 1.00 / 1.20 | 1.11 / 1.34 | 1.00 / 1.18 |
| Apple M2 | 1.30 / 1.02 | 0.99 / 1.00 | 1.28 / 1.01 | 1.00 / 1.00 |
| Apple M4 | 1.31 / 1.26 | 1.16 / 1.00 | 1.27 / 1.22 | 1.15 / 1.00 |

The tables of a routine are placed in its code, and when they come from main memory, the lead of the routines shrinks on most cores: the programs then take 0.97 to 1.40 times as long ([by core](../bench/results/SUMMARY.md#cold-caches)). Calls on stored tables use no routine. Without routines, ECDH with stored peer tables matches the time of $[k]G$ to within 1%; with routines, it takes up to 1.4 times as long as $[k]G$.

### Cold and spaced calls

A call on the server cores takes 5 to 32 µs longer when its code, tables and heap have to be fetched from main memory, although the code [requests much of what it needs ahead](11-machine.md#cold-code). Short calls lose most: key generation and signing then take 1.2 to 3.0 times as long as back to back, calls on stored tables take up to 3.5 times as long, and ECDH and verification take 1.06 to 1.7 times as long, with the highest ratios on Zen 5. AWS-LC's calls lose 8 to 35 µs, which in nearly all calls is a smaller share of their time. The lead over AWS-LC therefore shrinks, by up to about half in key generation on Zen 4 and in signing on Zen 5, and by up to 28% in ECDH and up to 36% in verification (Zen 5).

If the thread sleeps for 1 ms beforehand, the penalty is about 4 µs or less on the five recent cores with IFMA and the Neoverse cores, up to 20 µs on Cascade Lake, up to 23 µs on Zen 3, up to 36 µs on Zen 2, and 16 to 73 µs on [Ice Lake](#ice-lake). After a sleep, the times on Ice Lake, Zen 2 and Zen 3 [depend on what else the host runs](../bench/results/SUMMARY.md#the-c-and-rust-implementations): on another Ice Lake host, ECDH on P-521 took 109 µs longer ([summary.csv](../bench/results/ice-lake/summary.csv)). Across the four operations, the C implementation is 1.6 to 8.0 times as fast as AWS-LC from memory, and 1.5 to 12.6 times as fast after the sleep.

| ECDH, µs | P-384 warm | from memory | after 1 ms of sleep | P-521 warm | from memory | after 1 ms of sleep |
|---|---|---|---|---|---|---|
| Cascade Lake | 85.0 | 93.5 | 85.9 | 146 | 159 | 163 |
| Ice Lake | 34.5 | 43.6 | 103 | 57.2 | 67.5 | 129 |
| Sapphire Rapids | 41.6 | 50.9 | 42.6 | 64.4 | 77.4 | 65.5 |
| Emerald Rapids | 38.8 | 49.7 | 40.4 | 57.8 | 70.3 | 59.0 |
| Granite Rapids | 31.6 | 38.7 | 31.9 | 46.5 | 56.6 | 46.8 |
| Zen 2 | 101 | 114 | 104 | 111 | 136 | 142 |
| Zen 3 | 74.9 | 83.5 | 94.2 | 75.9 | 91.5 | 96.6 |
| Zen 4 | 30.8 | 39.8 | 31.4 | 50.5 | 60.2 | 51.2 |
| Zen 5 | 19.5 | 31.0 | 19.6 | 28.1 | 43.3 | 28.1 |
| Neoverse N1 | 168 | 180 | 170 | 204 | 216 | 205 |
| Neoverse V1 | 91.7 | 102 | 92.4 | 132 | 143 | 133 |
| Neoverse V2 | 62.2 | 67.7 | 63.5 | 100 | 107 | 102 |
| Neoverse N3 | 79.2 | 89.3 | 79.5 | 101 | 110 | 102 |

If calls are interleaved with other work, the reported figure is the server cost. The next two tables give the speedup over AWS-LC for P-384 / P-521 in the two operations of a server in a TLS handshake: ECDHE, which is a key generation followed by ECDH, and signing. The [scenarios](../bench/README.md#scenarios) displace the first two cache levels or insert dependent additions, additions with a short copy every 0.4 ms, dependent loads or a sleep between calls ([headline.csv](../bench/results/headline.csv)). Cells with too few undisturbed samples show a dash.

| ECDHE, speedup over AWS-LC | back to back | from L3 | scalar work, 0.3 ms | 3 ms | with copies, 3 ms | loads, 0.3 ms | 3 ms | sleep, 3 ms |
|---|---|---|---|---|---|---|---|---|
| Cascade Lake | 2.4 / 1.9 | 2.3 / 1.9 | 2.4 / 1.9 | 2.4 / 1.7 | 2.3 / 1.9 | 2.3 / 1.8 | 2.3 / 1.6 | 2.3 / 1.7 |
| Ice Lake | 4.9 / 4.3 | 4.6 / 4.1 | 4.9 / 3.8 | 1.9 / 1.8 | 4.8 / 2.9 | 4.8 / 3.7 | 1.8 / 1.7 | 1.9 / 2.2 |
| Sapphire Rapids | 4.0 / 3.9 | 3.9 / 3.7 | 4.0 / 3.8 | 4.0 / 3.8 | 4.0 / 3.8 | 3.7 / 3.4 | 3.6 / 3.0 | 4.0 / 3.6 |
| Emerald Rapids | 4.4 / 4.3 | 4.2 / 4.1 | 4.3 / 4.3 | 4.1 / 4.2 | 4.2 / 4.2 | 4.1 / 3.5 | 3.6 / 3.6 | 4.2 / 4.3 |
| Granite Rapids | 4.3 / 4.4 | 4.1 / 3.9 | 4.3 / 4.2 | 4.3 / 4.1 | 4.3 / 4.1 | 4.2 / 4.0 | 3.7 / 3.9 | 4.3 / 4.2 |
| Zen 2 | 1.8 / 2.8 | 1.8 / 2.8 | 1.8 / 2.3 | 1.9 / 2.5 | 1.9 / 2.3 | 1.7 / 2.2 | 1.8 / 2.2 | 1.9 / 2.3 |
| Zen 3 | 2.1 / 3.4 | 2.1 / 3.3 | 1.8 / 3.0 | 1.4 / 2.4 | 1.3 / 2.4 | 1.5 / 2.4 | 1.3 / 2.2 | 1.3 / 2.4 |
| Zen 4 | 4.9 / 4.9 | 4.8 / 4.9 | 4.9 / 4.9 | 4.6 / 4.7 | 4.6 / 4.6 | 4.3 / 4.5 | 4.0 / 4.3 | 4.8 / 4.8 |
| Zen 5 | 5.3 / 6.1 | 5.1 / 5.9 | 5.2 / 6.1 | – / 5.9 | 4.9 / 6.2 | 4.9 / 5.5 | 4.4 / 5.2 | 5.2 / 6.1 |
| Neoverse N1 | 2.1 / 3.5 | 2.1 / 3.5 | 2.1 / 3.5 | 2.1 / 3.5 | 2.1 / 3.5 | 2.0 / 3.2 | 2.0 / 3.1 | 2.1 / 3.5 |
| Neoverse V1 | 2.3 / 2.7 | 2.3 / 2.6 | 2.3 / 2.6 | 2.3 / 2.6 | 2.3 / 2.6 | 2.2 / 2.4 | 2.2 / 2.3 | 2.3 / 2.6 |
| Neoverse V2 | 3.0 / 3.0 | 3.0 / 3.0 | 3.0 / 3.0 | 3.0 / 3.0 | 3.0 / 3.0 | 2.6 / 2.7 | 2.5 / 2.5 | 3.0 / 3.0 |
| Neoverse N3 | 2.4 / 3.7 | 2.4 / 3.7 | 2.4 / 3.7 | 2.4 / 3.7 | 2.4 / 3.7 | 2.2 / 3.5 | 2.2 / 3.4 | 2.4 / 3.7 |

| signing, speedup over AWS-LC | back to back | from L3 | scalar work, 0.3 ms | 3 ms | with copies, 3 ms | loads, 0.3 ms | 3 ms | sleep, 3 ms |
|---|---|---|---|---|---|---|---|---|
| Cascade Lake | 4.2 / 5.0 | 3.8 / 4.6 | 4.2 / 5.0 | 3.7 / 3.4 | 4.1 / 4.8 | 4.1 / 4.8 | 3.7 / 3.3 | 3.6 / 3.6 |
| Ice Lake | 7.1 / 8.9 | 6.0 / 7.6 | 7.0 / 6.0 | 2.9 / 3.2 | – / 3.6 | 6.7 / 5.8 | 2.7 / 3.1 | 2.9 / 3.2 |
| Sapphire Rapids | 6.4 / 8.0 | 5.4 / 7.0 | 6.1 / 8.0 | – / 7.8 | 5.9 / 7.8 | 5.5 / 7.6 | 5.0 / 7.0 | 6.2 / 8.2 |
| Emerald Rapids | 6.5 / 8.2 | 5.5 / 7.2 | 6.2 / 8.4 | – / 8.0 | 6.0 / 8.2 | 5.8 / 5.6 | 4.6 / 5.3 | 6.3 / 8.3 |
| Granite Rapids | 6.7 / 9.0 | 5.3 / 6.7 | 6.5 / 7.5 | 6.2 / 7.2 | 6.3 / 7.4 | 6.3 / 7.6 | 4.6 / – | 6.4 / 8.0 |
| Zen 2 | 3.6 / 6.1 | 3.5 / 5.9 | 3.1 / 5.8 | – / 5.4 | – / 5.4 | 2.8 / 4.9 | – / 4.0 | 3.0 / 5.8 |
| Zen 3 | 4.3 / 7.1 | 4.2 / 6.8 | 3.4 / 5.7 | 3.4 / 5.8 | 3.3 / 6.0 | 3.1 / 5.1 | 2.9 / 4.3 | 3.3 / 5.8 |
| Zen 4 | 7.8 / 10.4 | 7.4 / 10.0 | 7.4 / 10.0 | – / 8.9 | 6.7 / 8.6 | 5.8 / 7.8 | 4.6 / 6.6 | 6.9 / 9.2 |
| Zen 5 | 7.7 / 12.7 | 7.1 / 11.5 | 7.5 / 12.3 | – / – | – / – | 6.9 / 11.1 | – / – | 7.3 / 12.3 |
| Neoverse N1 | 5.3 / 9.2 | 5.2 / 9.0 | 5.2 / 9.1 | 5.1 / 9.0 | 5.1 / 8.9 | 4.3 / 6.9 | – / 5.8 | 5.1 / 9.1 |
| Neoverse V1 | 4.7 / 7.9 | 4.7 / 7.7 | 4.7 / 7.8 | 4.5 / 7.5 | 4.5 / 7.6 | 4.0 / 6.0 | 3.6 / 5.4 | 4.6 / 7.6 |
| Neoverse V2 | 5.8 / 7.9 | 5.4 / 7.5 | 5.3 / 7.4 | 5.1 / 7.2 | 5.0 / 7.2 | 3.4 / 6.2 | – / 7.4 | 5.2 / 7.3 |
| Neoverse N3 | 5.2 / 8.5 | 5.1 / 8.2 | 5.2 / 8.4 | 5.1 / 8.3 | 5.1 / 8.3 | 3.9 / 7.1 | 3.8 / 6.9 | 5.1 / 8.4 |

Scalar work, copies and sleep remove only a small part of the lead on most cores. Dependent loads, which compete for the caches, remove up to a quarter of it in ECDHE and up to two fifths in signing, apart from Ice Lake and from ECDHE on Zen 3. On Ice Lake, and on Cascade Lake for P-521, part of the lead is lost to [units that were powered down](11-machine.md#power-down-and-warm-up-of-wide-units). Zen 2 and Zen 3 [throttle infrequent calls](11-machine.md#zen) in vector code, and they throttle more strongly when the chip is busier. On our Zen 3 host, a P-384 ECDH that followed 3 ms of scalar work cost 508 thousand cycles, compared with 274 back to back and with AWS-LC's 530.

Dense IFMA code lowers the clock of recent Intel cores for the work that follows, and the [fences](11-machine.md#effect-of-the-fences) are meant to prevent this. In the first table below the sibling thread is idle, and 3 ms of work run between ECDH calls. For P-521 the programs without fences cost 1.7 to 2.0 times as much as those with fences. For P-384 they cost 2.3 times as much on Sapphire Rapids but 2 to 8% less on Emerald and Granite Rapids.

In the second table the sibling thread runs an empty shell loop, and the results depend on what it runs. When the loop runs in bash, the programs without fences cost 1.4 to 1.8 times as much for P-384 (1.26 to 1.35 times as much at 1 ms). For P-521 they cost 1.4 times as much on Emerald Rapids (1.1 times as much at 1 ms), but on Sapphire and Granite Rapids the fences of the programs give no gain. On Sapphire Rapids, the routine for $[k]P$ on P-384 lowers the clock in some processes and not in others: ECDH costs 64 to 93 µs with the routine, over 36 processes on two hosts, and 64 to 66 µs with the programs. When the same loop runs in dash, the clock of Emerald Rapids drops with or without fences, and at 3 ms most of the lead over AWS-LC is gone. How these costs change with the length of the pause is shown in [chapter 11](11-machine.md#server-cost-by-backend).

| ECDH, 3 ms of work between calls, µs | AWS-LC | default | programs | programs, no fences | ifma128 | mulx |
|---|---|---|---|---|---|---|
| Cascade Lake | 179 / 248 | 86.2 / 168 | 112 / 196 |  |  |  |
| Ice Lake | 152 / 222 | 96.8 / 155 | 98.8 / 155 |  | 58.1 / 93.3 | 95.3 / 204 |
| Sapphire Rapids | 148 / 219 | 43.2 / 66.0 | 49.1 / 79.3 | 111 / 143 | 62.3 / 98.3 | 101 / 218 |
| Emerald Rapids | 149 / 219 | 40.8 / 59.9 | 41.2 / 69.5 | 40.4 / 120 | 62.7 / 98.8 | 101 / 154 |
| Granite Rapids | 120 / 180 | 33.1 / 47.4 | 32.7 / 55.1 | 30.1 / 111 | 50.9 / 81.2 | 80.0 / 182 |

| ECDH beside a busy thread, µs | work between calls | AWS-LC | default | programs | programs, no fences |
|---|---|---|---|---|---|
| Sapphire Rapids, bash | 1 ms | 276 / 376 | 74.0 / 95.4 | 65.2 / 136 | 82.1 / 132 |
|  | 3 ms | 276 / 375 | 80.8 / 95.2 | 65.4 / 180 | 108 / 174 |
| Emerald Rapids, bash | 1 ms | 274 / 363 | 56.9 / 92.0 | 56.7 / 100 | 76.4 / 110 |
|  | 3 ms | 275 / 364 | 57.6 / 92.3 | 57.6 / 100 | 102 / 142 |
| Granite Rapids, bash | 1 ms | 161 / 247 | 54.6 / 91.5 | 53.6 / 105 | 68.9 / 104 |
|  | 3 ms | 161 / 247 | 69.0 / 125 | 70.6 / 140 | 102 / 137 |
| Emerald Rapids, dash | 1 ms | 254 / 311 | 107 / 136 | 106 / 143 | 105 / 141 |
|  | 3 ms | 256 / 312 | 207 / 238 | 207 / 248 | 205 / 245 |

### Building tables

Building per-key tables takes as long as 5.1 to 7.5 verifications, and building stored peer tables takes as long as 2.5 to 8.5 ECDH calls. The times below for `fastp_init` (the programs and the tables of $G$), `fastp_prepare_key` and `fastp_prepare_peer` were recorded by the [benchmark of the C implementation](../code/small/tests/bench.c), which passes in a fixed seed; every entry is the lowest of at least twelve medians. The portable C version of `fastp_init` finishes in 0.8 to 6.3 ms.

| µs | P-384 init | per-key tables | peer tables | P-521 init | per-key tables | peer tables |
|---|---|---|---|---|---|---|
| Cascade Lake | 1,456 | 738 | 723 | 1,776 | 1,156 | 589 |
| Ice Lake | 360 | 219 | 109 | 657 | 443 | 171 |
| Sapphire Rapids | 410 | 256 | 134 | 764 | 520 | 208 |
| Emerald Rapids | 358 | 219 | 111 | 676 | 458 | 180 |
| Granite Rapids | 286 | 176 | 90 | 527 | 357 | 140 |
| Zen 2 | 829 | 521 | 276 | 1,342 | 848 | 446 |
| Zen 3 | 582 | 368 | 190 | 951 | 602 | 318 |
| Zen 4 | 297 | 178 | 89 | 532 | 356 | 141 |
| Zen 5 | 190 | 112 | 58 | 349 | 229 | 92 |
| Neoverse N1 | 1,713 | 1,006 | 700 | 2,006 | 1,356 | 616 |
| Neoverse V1 | 1,236 | 615 | 624 | 1,309 | 879 | 402 |
| Neoverse V2 | 740 | 424 | 297 | 941 | 619 | 288 |
| Neoverse N3 | 867 | 508 | 351 | 1,191 | 809 | 363 |

Per-key tables occupy 96 to 220 KiB. A verifier that holds the tables of many keys finds them in outer caches or in memory. When 256 keys are used in rotation, a verification takes 1.03 to 1.24 times as long as with one key (run *keys*).

| verification, µs | P-384 no tables | one key | 256 keys | P-521 no tables | one key | 256 keys |
|---|---|---|---|---|---|---|
| Cascade Lake | 97.4 | 29.7 | 30.6 | 169 | 48.7 | 50.4 |
| Ice Lake | 38.2 | 9.5 | 10.0 | 63.1 | 14.6 | 15.7 |
| Sapphire Rapids | 46.6 | 9.8 | 10.9 | 73.2 | 17.6 | 19.2 |
| Emerald Rapids | 42.5 | 9.2 | 9.9 | 66.3 | 17.1 | 18.3 |
| Granite Rapids | 34.6 | 7.7 | 8.8 | 52.6 | 11.1 | 12.9 |
| Zen 2 | 70.3 | 25.5 | 28.3 | 127 | 30.6 | 35.0 |
| Zen 3 | 56.2 | 17.4 | 18.8 | 86.4 | 21.3 | 23.3 |
| Zen 4 | 33.0 | 7.7 | 9.1 | 54.5 | 11.7 | 14.6 |
| Zen 5 | 21.0 | 4.5 | 4.6 | 30.5 | 6.4 | 7.3 |
| Neoverse N1 | 187 | 40.5 | 45.5 | 232 | 58.8 | 64.9 |
| Neoverse V1 | 104 | 26.3 | 29.1 | 150 | 38.2 | 41.8 |
| Neoverse V2 | 70.8 | 16.3 | 18.6 | 112 | 25.4 | 28.6 |
| Neoverse N3 | 88.5 | 20.6 | 23.1 | 117 | 35.1 | 38.7 |

### Further calls

The [further calls](../code/small/C.md#further-calls) run as bytecode programs on every backend and call no routine, unless they fall back to ordinary verification. The tables give the speed per result of each further call relative to the ordinary call, back to back, for P-384 / P-521. The ratios come from times on Intel cores and from cycles on the other cores, and the rows for Zen 3 are accurate to about 10% ([program and results](../bench/ablations/verification/)). When the ordinary call has a routine, a further call must make up for not having one.

Eight keys or signatures in one call share their inversions. This gains up to 1.3 times and loses up to a quarter against a routine. Square roots for [decompression](08-verification.md#point-decompression) fill the lanes of a vector backend when they are computed side by side.

| speed over single calls | eight keys | eight signatures | both coordinates, over ECDH | 4 roots | 16 roots | 64 roots |
|---|---|---|---|---|---|---|
| Cascade Lake | 0.94 / 1.15 | 1.05 / 1.22 | 0.77 / 0.86 | 1.15 / 1.38 | 1.22 / 1.50 | 1.22 / 1.50 |
| Ice Lake | 1.09 / 1.21 | 1.15 / 1.25 | 1.00 / 0.99 | 4.07 / 4.25 | 4.80 / 4.94 | 4.79 / 4.94 |
| Sapphire Rapids | 0.89 / 1.03 | 0.91 / 1.05 | 0.89 / 0.84 | 4.33 / 3.88 | 4.66 / 4.39 | 4.65 / 4.38 |
| Emerald Rapids | 1.13 / 1.20 | 1.09 / 1.18 | 1.00 / 0.91 | 4.36 / 4.33 | 6.56 / 6.86 | 6.57 / 6.87 |
| Granite Rapids | 1.07 / 1.06 | 1.07 / 1.05 | 1.00 / 0.92 | 4.54 / 4.26 | 6.95 / 7.23 | 6.94 / 7.19 |
| Zen 2 | 1.16 / 1.18 | 1.19 / 1.22 | 0.99 / 0.82 | 3.77 / 3.72 | 4.14 / 4.21 | 4.14 / 4.21 |
| Zen 3 | 1.17 / 1.17 | 1.23 / 1.25 | 1.00 / 0.76 | 3.94 / 4.04 | 4.50 / 4.46 | 4.50 / 4.46 |
| Zen 4 | 1.08 / 1.22 | 1.06 / 1.17 | 1.00 / 1.00 | 4.18 / 4.46 | 5.37 / 5.47 | 5.37 / 5.47 |
| Zen 5 | 1.33 / 1.08 | 1.27 / 1.09 | 1.00 / 1.00 | 4.17 / 4.13 | 9.43 / 11.20 | 9.43 / 11.21 |
| Neoverse N1 | 1.10 / 1.10 | 1.12 / 1.12 | 1.00 / 1.00 | 2.71 / 1.49 | 3.02 / 1.62 | 3.02 / 1.62 |
| Neoverse V1 | 1.13 / 0.84 | 1.19 / 0.91 | 1.00 / 1.00 | 1.93 / 1.68 | 2.00 / 1.71 | 2.00 / 1.71 |
| Neoverse V2 | 1.00 / 1.01 | 1.08 / 1.07 | 0.86 / 1.00 | 2.65 / 2.62 | 3.05 / 2.97 | 3.05 / 2.97 |
| Neoverse N3 | 0.95 / 0.76 | 1.01 / 0.82 | 1.00 / 0.83 | 2.74 / 2.70 | 3.04 / 3.00 | 3.04 / 3.00 |

[Stored multiples of the key](08-verification.md#a-precomputed-multiple-of-the-key) gain up to 1.1 times with two multiples, one of which is the key itself, where verification has no routine, and 1.45 to 2.0 times with six multiples, except when compared with verification in floating point. [Half-size scalars](08-verification.md#half-size-scalars) gain at most 10% for a claim $[s]G = R + [h]A$ with $R$ given in full. For ECDSA with [even parity](08-verification.md#half-size-scalars-for-ecdsa), where the signer gives $R$ an even $y$, they make verification slower, because the square root that recovers $R$ costs more than the shorter chain saves. A [batch](08-verification.md#batch-verification) of 64 claims takes roughly a third to a fifth of the time of as many verifications.

| speed over verification | 2 multiples | 3 multiples | 6 multiples | even parity | claim | batch of 4 | batch of 16 | batch of 64 |
|---|---|---|---|---|---|---|---|---|
| Cascade Lake | 0.87 / 0.98 | 0.97 / 1.10 | 1.45 / 1.71 | 0.77 / 0.86 | 0.86 / 0.97 | 1.30 / 1.45 | 2.47 / 2.63 | 3.23 / 3.64 |
| Ice Lake | 1.07 / 1.08 | 1.17 / 1.19 | 1.58 / 1.69 | 0.75 / 0.79 | 1.04 / 1.06 | 1.54 / 1.58 | 2.88 / 2.97 | 3.80 / 4.21 |
| Sapphire Rapids | 0.97 / 0.95 | 1.07 / 1.05 | 1.53 / 1.56 | 0.68 / 0.70 | 0.94 / 0.93 | 1.44 / 1.42 | 2.79 / 2.72 | 3.73 / 3.90 |
| Emerald Rapids | 1.08 / 1.04 | 1.19 / 1.15 | 1.66 / 1.65 | 0.75 / 0.75 | 1.05 / 1.00 | 1.64 / 1.58 | 3.31 / 3.25 | 4.56 / 4.81 |
| Granite Rapids | 1.08 / 1.04 | 1.19 / 1.15 | 1.67 / 1.66 | 0.75 / 0.75 | 1.05 / 1.01 | 1.66 / 1.59 | 3.40 / 3.23 | 4.66 / 4.71 |
| Zen 2 | 0.64 / 0.93 | 0.71 / 1.04 | 0.98 / 1.54 | 0.48 / 0.74 | 0.64 / 0.93 | 0.92 / 1.39 | 1.98 / 2.85 | 2.86 / 4.22 |
| Zen 3 | 0.75 / 0.88 | 0.82 / 0.97 | 1.16 / 1.45 | 0.55 / 0.70 | 0.74 / 0.87 | 1.08 / 1.29 | 2.29 / 2.72 | 3.26 / 4.12 |
| Zen 4 | 1.08 / 1.09 | 1.18 / 1.21 | 1.62 / 1.79 | 0.75 / 0.79 | 1.05 / 1.07 | 1.58 / 1.67 | 3.03 / 3.16 | 3.99 / 4.45 |
| Zen 5 | 1.07 / 1.09 | 1.16 / 1.19 | 1.53 / 1.69 | 0.69 / 0.68 | 1.04 / 1.05 | 1.60 / 1.75 | 3.30 / 3.36 | 4.58 / 4.76 |
| Neoverse N1 | 1.10 / 1.10 | 1.22 / 1.22 | 1.83 / 1.86 | 0.88 / 0.95 | 1.09 / 1.09 | 1.61 / 1.65 | 3.19 / 2.96 | 4.34 / 4.05 |
| Neoverse V1 | 1.08 / 1.08 | 1.18 / 1.18 | 1.66 / 1.69 | 0.92 / 0.93 | 1.08 / 1.08 | 1.46 / 1.49 | 2.91 / 2.86 | 4.02 / 4.07 |
| Neoverse V2 | 0.99 / 1.11 | 1.12 / 1.25 | 1.78 / 1.99 | 0.80 / 0.88 | 0.99 / 1.10 | 1.62 / 1.81 | 3.09 / 3.32 | 4.11 / 4.59 |
| Neoverse N3 | 1.09 / 0.93 | 1.21 / 1.02 | 1.76 / 1.49 | 0.85 / 0.72 | 1.09 / 0.92 | 1.57 / 1.32 | 3.02 / 2.47 | 4.04 / 3.45 |

### Other methods

`fastp_init_with` selects one of ten other methods for ECDH or one of five layouts for the stored combs. All run as bytecode programs, so their times include the cost of bytecode. On Emerald Rapids and Neoverse V2 the ten methods run at 0.14 to 0.88 of the speed of the default on the same backend ([table](../code/small/C.md#other-methods-and-layouts), [methods.txt](../bench/results/methods.txt)). START joins the columns of a comb by column steps from $2P$. EIGHT and TOP join them by column steps from the top column (eight columns, or four on P-384 and ten on P-521). SUMS and FOURS join them by [doubling as two sums](03-addition.md#doubling-as-two-sums), over many tables or over four. The table below gives, for P-384 / P-521, the speed of $[k]G$ under each layout divided by its speed under the default layout, measured back to back and without routines (run *combs*). The default layout is the fastest or at most 3% slower than the fastest, except on avx2, where TOP is 7% faster than the default on P-384.

| [k]G, speed over the default layout | START | EIGHT | TOP | SUMS | FOURS |
|---|---|---|---|---|---|
| Cascade Lake (mulx) | 0.93 / 0.91 | 0.92 / 0.96 | 0.95 / 1.01 | 0.93 / 0.93 | 0.81 / 0.87 |
| Ice Lake (ifma) | 0.99 / 0.98 | 1.00 / 1.00 | 1.01 / 0.90 | 0.79 / 0.70 | 0.44 / 0.42 |
| Sapphire Rapids (ifma) | 0.99 / 0.98 | 1.00 / 1.00 | 1.01 / 0.90 | 0.77 / 0.68 | 0.43 / 0.43 |
| Emerald Rapids (ifma) | 0.98 / 0.98 | 1.00 / 1.00 | 0.94 / 0.90 | 0.74 / 0.68 | 0.40 / 0.43 |
| Granite Rapids (ifma) | 0.99 / 0.97 | 1.00 / 1.00 | 1.00 / 0.81 | 0.78 / 0.61 | 0.43 / 0.35 |
| Zen 2 (avx2) | 0.97 / 0.94 | 1.00 / 0.97 | 1.07 / 0.96 | 0.89 / 0.74 | 0.51 / 0.48 |
| Zen 3 (avx2) | 0.97 / 0.94 | 1.00 / 0.96 | 1.07 / 0.92 | 0.87 / 0.74 | 0.49 / 0.48 |
| Zen 4 (ifma) | 0.98 / 0.98 | 1.00 / 1.00 | 1.02 / 0.89 | 0.78 / 0.66 | 0.42 / 0.39 |
| Zen 5 (ifma) | 0.97 / 0.97 | 1.00 / 1.00 | 0.86 / 0.81 | 0.64 / 0.53 | 0.32 / 0.29 |
| Neoverse N1 (neon) | 0.97 / 0.92 | 0.97 / 0.93 | 1.00 / 1.00 | 0.94 / 0.90 | 0.74 / 0.79 |
| Neoverse V1 (words, neon) | 0.93 / 0.93 | 0.91 / 0.94 | 0.95 / 1.00 | 0.91 / 0.94 | 0.71 / 0.82 |
| Neoverse V2 (sve) | 0.98 / 0.95 | 0.97 / 0.96 | 1.00 / 1.00 | 0.93 / 0.89 | 0.72 / 0.72 |
| Neoverse N3 (sve) | 0.97 / 0.93 | 0.97 / 0.95 | 1.00 / 1.00 | 0.93 / 0.89 | 0.72 / 0.73 |

## Baselines and conditions

One baseline is AWS-LC 5.12 built with s2n-bignum's assembly, which was the fastest on x86-64, or level with the fastest, among the [widely deployed libraries we timed](../bench/results/SUMMARY.md#other-libraries). On Arm, AWS-LC is not always the fastest on P-521. On that curve its ECDH takes [1.06, 1.03 and 1.37 times](../bench/results/ratios-more.txt) as long as the ECDH of OpenSSL with its [nistp option](../bench/VERSIONS.md) on Neoverse V1, V2 and N3 respectively, and OpenSSL's verification on N3 and RustCrypto's signing on V1 and N3 take 4 to 13% less time than those of AWS-LC. The other baseline, Verified Garbage, is the more demanding one: back to back it runs faster than AWS-LC in every call except ECDH on Neoverse N1.

Commit f1d1d33 of Verified Garbage was timed on all twelve cores, alongside the C implementation and AWS-LC, alongside the Go implementation, and alongside release 0.1.1 ([conditions](../bench/results/SUMMARY.md#hosts-and-processes)). Back to back on the twelve cores, the release takes [0.99 to 1.03 times](../bench/results/ratios-more.txt) as long as the commit for ECDH and verification, and between 0.94 (Neoverse V1) and 1.16 (Zen 3) times as long for key generation and signing, apart from P-384 signing on Ice Lake, where the processes of both versions fall into [two groups](../bench/results/SUMMARY.md#comparison-with-verified-garbage). From main memory, the ratio for key generation and signing goes [up to 1.8](../bench/results/ratios-more.txt).

Figures, unless noted otherwise, refer to complete calls made back to back and are given in microseconds or in one of the [two cycle counts](01-problem.md#timing-settings) introduced in chapter 1. The AWS-LC time in each table comes from the run that produced the other rows of that table. Runs took place on different hosts, some with different clock rates, so the same call may have different figures in different tables. On Granite Rapids hosts that report another model number, the C and Go implementations were [given that core's settings](../bench/results/SUMMARY.md#hosts-and-processes).

The script [appendix_tables.py](../bench/appendix_tables.py) builds the tables of times and ratios shown here from the files in [bench/results](../bench/results/). Most of the ranges quoted in the text that do not follow from these tables are collected in [ratios-more.txt](../bench/results/ratios-more.txt), which [ratios_more.py](../bench/ratios_more.py) produces. Tables for individual machines, covering more libraries, are linked from [bench/RESULTS.md](../bench/RESULTS.md#machines), and [bench/README.md](../bench/README.md) sets out the method.
