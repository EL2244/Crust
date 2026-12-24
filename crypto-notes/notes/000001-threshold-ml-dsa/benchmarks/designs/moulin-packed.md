# Measured costs: Packed Moulin

As in majority Moulin, the claims on identification allow a spare batch under four rules for the coordinator that no code runs, at up to twice the failed batches ([proof](../../proofs/moulin-majority-findings.md#2-the-theorems)). See the [page](../../ideas/test-hidden/moulin-packed.md), [specification](../../specs/moulin-packed.md), [moulin-majority-full](../../code/moulin/majority-full), [moulin-majority](../../code/moulin/majority).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *full*: the larger library in code/moulin/majority-full, whose first signature also holds the certificate of the key, and whose online times hold the approval of the message; *parallel*: attempts signed at once; *sealed*: messages between parties are sealed, and their bytes are counted.

Costs of this design: *void*: the share of prepared attempts that were void and met no message; *rounds-certificate*: rounds of the signature by which a new key certifies its report, with the round of reports; *bytes-certificate*: bytes sent in them; *in-bytes-certificate*: bytes received in them; *coordinator-bytes-certificate*: bytes that the coordinator sends in them; *cpu-party-certificate*: their work at the busiest party; *cpu-coordinator-certificate*: their work at the coordinator; *wall-certificate*: their path.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh moulin-majority-full 3-of-5 7-of-10 17-of-25` | measured, 8 | `e21bae0848f0` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh moulin-majority` | measured, 8 | `9833bc183a42` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh moulin-majority group=cheaters form=packed` | measured, 8 | `9833bc183a42` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh moulin-majority-full 67-of-100` | measured, 8 | `e21bae0848f0` |

<a id="t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>

## t = 7, n = 10, f = 3, batch = 32, parallel = 1, variant = full, key = fips

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>accept | 0.5 | 0.438 | 0.594 | mean | 128 |
| <a id="bytes-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-certificate | 1.81 MB | 1.8 MB | 1.81 MB | mean | 4 |
| <a id="bytes-first-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-first | 14.5 MB | 14.5 MB | 14.5 MB | mean | 4 |
| <a id="bytes-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-keygen | 532 kB | 532 kB | 532 kB | mean | 4 |
| <a id="bytes-later-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-later | 808 kB | 681 kB | 923 kB | mean | 64 |
| <a id="bytes-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-offline | 791 kB | 666 kB | 905 kB | mean | 64 |
| <a id="bytes-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-online | 16.7 kB | 14.6 kB | 18.5 kB | mean | 64 |
| <a id="bytes-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-reshare | 67.8 kB | 67.8 kB | 67.8 kB | mean | 4 |
| <a id="coordinator-bytes-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-certificate | 16 MB | 16 MB | 16 MB | mean | 4 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-keygen | 5.08 MB | 5.08 MB | 5.08 MB | mean | 4 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-later | 7.19 MB | 6.06 MB | 8.22 MB | mean | 64 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-offline | 6.98 MB | 5.87 MB | 7.97 MB | mean | 64 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-online | 217 kB | 183 kB | 248 kB | mean | 64 |
| <a id="coordinator-bytes-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-reshare | 1.01 MB | 1.01 MB | 1.01 MB | mean | 4 |
| <a id="cpu-coordinator-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator | 109 ms | 101 ms | 112 ms | median | 64 |
| <a id="cpu-coordinator-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-certificate | 242 ms | 241 ms | 245 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-keygen | 17.7 ms | 17.6 ms | 17.7 ms | median | 4 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-offline | 100 ms | 93.8 ms | 103 ms | median | 64 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-online | 8.14 ms | 7.5 ms | 8.65 ms | median | 64 |
| <a id="cpu-coordinator-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-reshare | 2.24 ms | 2.24 ms | 2.26 ms | median | 4 |
| <a id="cpu-party-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party | 292 ms | 272 ms | 306 ms | median | 64 |
| <a id="cpu-party-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-certificate | 562 ms | 552 ms | 581 ms | median | 4 |
| <a id="cpu-party-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-keygen | 42.2 ms | 42 ms | 45.5 ms | median | 4 |
| <a id="cpu-party-mean-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean | 261 ms | 243 ms | 273 ms | median | 64 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-keygen | 35.2 ms | 34.4 ms | 35.9 ms | median | 4 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-offline | 254 ms | 236 ms | 266 ms | median | 64 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-online | 8.98 ms | 8.35 ms | 9.41 ms | median | 64 |
| <a id="cpu-party-mean-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-reshare | 9.17 ms | 9.17 ms | 9.19 ms | median | 4 |
| <a id="cpu-party-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-offline | 283 ms | 264 ms | 296 ms | median | 64 |
| <a id="cpu-party-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-online | 9.55 ms | 8.97 ms | 9.86 ms | median | 64 |
| <a id="cpu-party-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-reshare | 10 ms | 10 ms | 10.2 ms | median | 4 |
| <a id="in-bytes-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>in-bytes-certificate | 1.84 MB | 1.84 MB | 1.84 MB | mean | 4 |
| <a id="in-bytes-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>in-bytes-keygen | 522 kB | 522 kB | 522 kB | mean | 4 |
| <a id="in-bytes-later-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>in-bytes-later | 819 kB | 690 kB | 936 kB | mean | 64 |
| <a id="in-bytes-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>in-bytes-offline | 788 kB | 664 kB | 901 kB | mean | 64 |
| <a id="in-bytes-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>in-bytes-online | 31 kB | 26.1 kB | 35.4 kB | mean | 64 |
| <a id="in-bytes-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>in-bytes-reshare | 82.5 kB | 82.5 kB | 82.5 kB | mean | 4 |
| <a id="rounds-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>rounds-certificate | 27 | 27 | 27 | mean | 4 |
| <a id="rounds-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>rounds-keygen | 28 | 28 | 28 | mean | 4 |
| <a id="rounds-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>rounds-offline | 20 | 20 | 20 | mean | 4 |
| <a id="rounds-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>rounds-online | 11 | 9.42 | 12.4 | mean | 64 |
| <a id="rounds-online-p90-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>rounds-online-p90 | 16 | 11 | 36 | p90 | 64 |
| <a id="rounds-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 4 |
| <a id="store-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>store | 1.04 MB | 1.04 MB | 1.04 MB | mean | 4 |
| <a id="wall-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall | 407 ms | 382 ms | 423 ms | median | 64 |
| <a id="wall-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-certificate | 808 ms | 799 ms | 827 ms | median | 4 |
| <a id="wall-first-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-first | 6.82 s | 6.76 s | 6.89 s | median | 4 |
| <a id="wall-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-keygen | 65.7 ms | 60.6 ms | 71.5 ms | median | 4 |
| <a id="wall-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-offline | 388 ms | 364 ms | 404 ms | median | 64 |
| <a id="wall-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-online | 18.4 ms | 17.4 ms | 18.6 ms | median | 64 |
| <a id="wall-online-p90-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-online-p90 | 24.2 ms | 16.1 ms | 50.9 ms | p90 | 64 |
| <a id="wall-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-reshare | 13.9 ms | 13.8 ms | 14 ms | median | 4 |

<a id="t7-n10-f3-batch32-sealed1"></a>

## t = 7, n = 10, f = 3, batch = 32, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch32-sealed1"></a>accept | 0.552 | 0.469 | 0.656 | mean | 96 |
| <a id="bytes-first-t7-n10-f3-batch32-sealed1"></a>bytes-first | 12.7 MB | 12.7 MB | 12.7 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f3-batch32-sealed1"></a>bytes-later | 733 kB | 617 kB | 862 kB | mean | 53 |
| <a id="bytes-offline-t7-n10-f3-batch32-sealed1"></a>bytes-offline | 717 kB | 603 kB | 845 kB | mean | 53 |
| <a id="bytes-online-t7-n10-f3-batch32-sealed1"></a>bytes-online | 15.4 kB | 13.6 kB | 17.8 kB | mean | 53 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch32-sealed1"></a>coordinator-bytes-later | 6.52 MB | 5.49 MB | 7.68 MB | mean | 53 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch32-sealed1"></a>coordinator-bytes-offline | 6.32 MB | 5.32 MB | 7.45 MB | mean | 53 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch32-sealed1"></a>coordinator-bytes-online | 194 kB | 165 kB | 231 kB | mean | 53 |
| <a id="cpu-coordinator-t7-n10-f3-batch32-sealed1"></a>cpu-coordinator | 120 ms | 109 ms | 129 ms | median | 53 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch32-sealed1"></a>cpu-coordinator-offline | 114 ms | 103 ms | 123 ms | median | 53 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch32-sealed1"></a>cpu-coordinator-online | 6.3 ms | 5.76 ms | 6.75 ms | median | 53 |
| <a id="cpu-party-t7-n10-f3-batch32-sealed1"></a>cpu-party | 144 ms | 131 ms | 155 ms | median | 53 |
| <a id="cpu-party-mean-t7-n10-f3-batch32-sealed1"></a>cpu-party-mean | 130 ms | 118 ms | 138 ms | median | 53 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch32-sealed1"></a>cpu-party-mean-offline | 126 ms | 114 ms | 134 ms | median | 53 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch32-sealed1"></a>cpu-party-mean-online | 5.21 ms | 4.77 ms | 5.64 ms | median | 53 |
| <a id="cpu-party-offline-t7-n10-f3-batch32-sealed1"></a>cpu-party-offline | 139 ms | 127 ms | 149 ms | median | 53 |
| <a id="cpu-party-online-t7-n10-f3-batch32-sealed1"></a>cpu-party-online | 5.26 ms | 4.81 ms | 5.73 ms | median | 53 |
| <a id="in-bytes-later-t7-n10-f3-batch32-sealed1"></a>in-bytes-later | 742 kB | 625 kB | 874 kB | mean | 53 |
| <a id="in-bytes-offline-t7-n10-f3-batch32-sealed1"></a>in-bytes-offline | 714 kB | 601 kB | 841 kB | mean | 53 |
| <a id="in-bytes-online-t7-n10-f3-batch32-sealed1"></a>in-bytes-online | 27.8 kB | 23.6 kB | 33.1 kB | mean | 53 |
| <a id="rounds-offline-t7-n10-f3-batch32-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t7-n10-f3-batch32-sealed1"></a>rounds-online | 9.98 | 8.62 | 11.7 | mean | 53 |
| <a id="rounds-online-p90-t7-n10-f3-batch32-sealed1"></a>rounds-online-p90 | 16 | 6 | 26 | p90 | 53 |
| <a id="store-t7-n10-f3-batch32-sealed1"></a>store | 1.02 MB | 1.02 MB | 1.02 MB | mean | 3 |
| <a id="verify-bytes-t7-n10-f3-batch32-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-batch32-sealed1"></a>verify-time | 199 µs | 199 µs | 200 µs | median | 992 |
| <a id="void-t7-n10-f3-batch32-sealed1"></a>void | 0.0104 | 0 | 0.0312 | mean | 96 |
| <a id="wall-t7-n10-f3-batch32-sealed1"></a>wall | 269 ms | 245 ms | 288 ms | median | 53 |
| <a id="wall-first-t7-n10-f3-batch32-sealed1"></a>wall-first | 4.42 s | 4.4 s | 4.43 s | median | 3 |
| <a id="wall-offline-t7-n10-f3-batch32-sealed1"></a>wall-offline | 257 ms | 234 ms | 275 ms | median | 53 |
| <a id="wall-online-t7-n10-f3-batch32-sealed1"></a>wall-online | 11.8 ms | 10.8 ms | 12.7 ms | median | 53 |
| <a id="wall-online-p90-t7-n10-f3-batch32-sealed1"></a>wall-online-p90 | 19.1 ms | 6.85 ms | 32.2 ms | p90 | 53 |

<a id="t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>

## t = 7, n = 10, f = 3, batch = 4, parallel = 4, variant = full, key = fips

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>accept | 0.438 | 0.25 | 0.562 | mean | 64 |
| <a id="bytes-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-certificate | 1.81 MB | 1.8 MB | 1.81 MB | mean | 4 |
| <a id="bytes-first-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-first | 3.61 MB | 3.6 MB | 3.62 MB | mean | 4 |
| <a id="bytes-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-keygen | 532 kB | 532 kB | 532 kB | mean | 4 |
| <a id="bytes-later-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-later | 1.92 MB | 1.8 MB | 2.4 MB | mean | 15 |
| <a id="bytes-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-offline | 1.89 MB | 1.77 MB | 2.36 MB | mean | 15 |
| <a id="bytes-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-online | 32 kB | 26.8 kB | 39.4 kB | mean | 15 |
| <a id="bytes-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-reshare | 67.8 kB | 67.8 kB | 67.8 kB | mean | 4 |
| <a id="coordinator-bytes-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-certificate | 16 MB | 16 MB | 16 MB | mean | 4 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-keygen | 5.08 MB | 5.08 MB | 5.08 MB | mean | 4 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-later | 17 MB | 16 MB | 21.3 MB | mean | 15 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-offline | 16.6 MB | 15.6 MB | 20.8 MB | mean | 15 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-online | 439 kB | 411 kB | 548 kB | mean | 15 |
| <a id="coordinator-bytes-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-reshare | 1.01 MB | 1.01 MB | 1.01 MB | mean | 4 |
| <a id="cpu-coordinator-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator | 242 ms | 242 ms | 263 ms | median | 15 |
| <a id="cpu-coordinator-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-certificate | 242 ms | 241 ms | 242 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-keygen | 17.6 ms | 17.6 ms | 17.7 ms | median | 4 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-offline | 229 ms | 228 ms | 248 ms | median | 15 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-online | 13.8 ms | 13.7 ms | 14.9 ms | median | 15 |
| <a id="cpu-coordinator-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-reshare | 2.19 ms | 2.19 ms | 2.2 ms | median | 4 |
| <a id="cpu-party-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party | 544 ms | 542 ms | 589 ms | median | 15 |
| <a id="cpu-party-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-certificate | 542 ms | 541 ms | 542 ms | median | 4 |
| <a id="cpu-party-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-keygen | 42.2 ms | 42.1 ms | 42.3 ms | median | 4 |
| <a id="cpu-party-mean-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean | 495 ms | 494 ms | 537 ms | median | 15 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-keygen | 34.5 ms | 34.4 ms | 34.6 ms | median | 4 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-offline | 485 ms | 484 ms | 525 ms | median | 15 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-online | 14.1 ms | 14 ms | 15.1 ms | median | 15 |
| <a id="cpu-party-mean-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-reshare | 9.18 ms | 9.17 ms | 9.19 ms | median | 4 |
| <a id="cpu-party-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-offline | 530 ms | 528 ms | 574 ms | median | 15 |
| <a id="cpu-party-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-online | 14.2 ms | 14.2 ms | 15.3 ms | median | 15 |
| <a id="cpu-party-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-reshare | 10.1 ms | 10 ms | 10.1 ms | median | 4 |
| <a id="in-bytes-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>in-bytes-certificate | 1.84 MB | 1.84 MB | 1.84 MB | mean | 4 |
| <a id="in-bytes-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>in-bytes-keygen | 522 kB | 522 kB | 522 kB | mean | 4 |
| <a id="in-bytes-later-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>in-bytes-later | 1.96 MB | 1.84 MB | 2.45 MB | mean | 15 |
| <a id="in-bytes-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>in-bytes-offline | 1.9 MB | 1.78 MB | 2.38 MB | mean | 15 |
| <a id="in-bytes-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>in-bytes-online | 62.7 kB | 58.8 kB | 78.4 kB | mean | 15 |
| <a id="in-bytes-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>in-bytes-reshare | 82.5 kB | 82.5 kB | 82.5 kB | mean | 4 |
| <a id="rounds-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>rounds-certificate | 27 | 27 | 27 | mean | 4 |
| <a id="rounds-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>rounds-keygen | 28 | 28 | 28 | mean | 4 |
| <a id="rounds-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>rounds-offline | 20 | 20 | 20 | mean | 16 |
| <a id="rounds-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>rounds-online | 6.4 | 6 | 8 | mean | 15 |
| <a id="rounds-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 4 |
| <a id="store-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>store | 201 kB | 201 kB | 201 kB | mean | 4 |
| <a id="wall-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall | 790 ms | 787 ms | 856 ms | median | 15 |
| <a id="wall-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall-certificate | 786 ms | 785 ms | 786 ms | median | 4 |
| <a id="wall-first-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall-first | 1.57 s | 1.57 s | 1.58 s | median | 4 |
| <a id="wall-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall-keygen | 60.7 ms | 60.6 ms | 60.9 ms | median | 4 |
| <a id="wall-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall-offline | 762 ms | 759 ms | 826 ms | median | 15 |
| <a id="wall-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall-online | 28.1 ms | 28 ms | 30.3 ms | median | 15 |
| <a id="wall-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall-reshare | 13.7 ms | 13.7 ms | 13.9 ms | median | 4 |

<a id="t7-n10-f3-batch4-sealed1"></a>

## t = 7, n = 10, f = 3, batch = 4, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch4-sealed1"></a>accept | 0.583 | 0.25 | 0.75 | mean | 12 |
| <a id="bytes-first-t7-n10-f3-batch4-sealed1"></a>bytes-first | 1.79 MB | 1.79 MB | 1.8 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f3-batch4-sealed1"></a>bytes-later | 777 kB | 604 kB | 1.81 MB | mean | 7 |
| <a id="bytes-offline-t7-n10-f3-batch4-sealed1"></a>bytes-offline | 763 kB | 593 kB | 1.78 MB | mean | 7 |
| <a id="bytes-online-t7-n10-f3-batch4-sealed1"></a>bytes-online | 13.9 kB | 10.2 kB | 29.6 kB | mean | 7 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch4-sealed1"></a>coordinator-bytes-later | 6.89 MB | 5.33 MB | 16.1 MB | mean | 7 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch4-sealed1"></a>coordinator-bytes-offline | 6.72 MB | 5.23 MB | 15.7 MB | mean | 7 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch4-sealed1"></a>coordinator-bytes-online | 170 kB | 108 kB | 434 kB | mean | 7 |
| <a id="cpu-coordinator-t7-n10-f3-batch4-sealed1"></a>cpu-coordinator | 96.5 ms | 96.4 ms | 195 ms | median | 7 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch4-sealed1"></a>cpu-coordinator-offline | 92.8 ms | 92.3 ms | 186 ms | median | 7 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch4-sealed1"></a>cpu-coordinator-online | 4.65 ms | 4.12 ms | 9.02 ms | median | 7 |
| <a id="cpu-party-t7-n10-f3-batch4-sealed1"></a>cpu-party | 111 ms | 110 ms | 220 ms | median | 7 |
| <a id="cpu-party-mean-t7-n10-f3-batch4-sealed1"></a>cpu-party-mean | 99.6 ms | 99.4 ms | 200 ms | median | 7 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch4-sealed1"></a>cpu-party-mean-offline | 97 ms | 96.8 ms | 194 ms | median | 7 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch4-sealed1"></a>cpu-party-mean-online | 3.8 ms | 3.34 ms | 7.65 ms | median | 7 |
| <a id="cpu-party-offline-t7-n10-f3-batch4-sealed1"></a>cpu-party-offline | 108 ms | 106 ms | 213 ms | median | 7 |
| <a id="cpu-party-online-t7-n10-f3-batch4-sealed1"></a>cpu-party-online | 3.89 ms | 3.39 ms | 7.74 ms | median | 7 |
| <a id="in-bytes-later-t7-n10-f3-batch4-sealed1"></a>in-bytes-later | 793 kB | 614 kB | 1.86 MB | mean | 7 |
| <a id="in-bytes-offline-t7-n10-f3-batch4-sealed1"></a>in-bytes-offline | 769 kB | 598 kB | 1.79 MB | mean | 7 |
| <a id="in-bytes-online-t7-n10-f3-batch4-sealed1"></a>in-bytes-online | 24.4 kB | 15.5 kB | 62 kB | mean | 7 |
| <a id="rounds-offline-t7-n10-f3-batch4-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t7-n10-f3-batch4-sealed1"></a>rounds-online | 8.86 | 6 | 21 | mean | 7 |
| <a id="store-t7-n10-f3-batch4-sealed1"></a>store | 177 kB | 177 kB | 177 kB | mean | 3 |
| <a id="verify-bytes-t7-n10-f3-batch4-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-batch4-sealed1"></a>verify-time | 200 µs | 199 µs | 200 µs | median | 992 |
| <a id="void-t7-n10-f3-batch4-sealed1"></a>void | 0.0833 | 0 | 0.25 | mean | 12 |
| <a id="wall-t7-n10-f3-batch4-sealed1"></a>wall | 209 ms | 208 ms | 418 ms | median | 7 |
| <a id="wall-first-t7-n10-f3-batch4-sealed1"></a>wall-first | 613 ms | 610 ms | 614 ms | median | 3 |
| <a id="wall-offline-t7-n10-f3-batch4-sealed1"></a>wall-offline | 202 ms | 200 ms | 402 ms | median | 7 |
| <a id="wall-online-t7-n10-f3-batch4-sealed1"></a>wall-online | 8.63 ms | 7.59 ms | 17 ms | median | 7 |

<a id="t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>

## t = 17, n = 25, f = 8, batch = 32, parallel = 1, variant = full, key = fips

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>accept | 0.617 | 0.531 | 0.688 | mean | 128 |
| <a id="bytes-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-certificate | 1 MB | 998 kB | 1.01 MB | mean | 4 |
| <a id="bytes-first-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-first | 7.43 MB | 7.43 MB | 7.44 MB | mean | 4 |
| <a id="bytes-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-keygen | 650 kB | 650 kB | 650 kB | mean | 4 |
| <a id="bytes-later-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-later | 341 kB | 306 kB | 395 kB | mean | 79 |
| <a id="bytes-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-offline | 325 kB | 292 kB | 377 kB | mean | 79 |
| <a id="bytes-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-online | 15.9 kB | 14.7 kB | 17.8 kB | mean | 79 |
| <a id="bytes-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-reshare | 99.1 kB | 99.1 kB | 99.1 kB | mean | 4 |
| <a id="coordinator-bytes-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-certificate | 23 MB | 23 MB | 23 MB | mean | 4 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-keygen | 15.2 MB | 15.2 MB | 15.2 MB | mean | 4 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-later | 7.85 MB | 7.04 MB | 9.12 MB | mean | 79 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-offline | 7.32 MB | 6.57 MB | 8.51 MB | mean | 79 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-online | 526 kB | 472 kB | 611 kB | mean | 79 |
| <a id="coordinator-bytes-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-reshare | 4.3 MB | 4.3 MB | 4.3 MB | mean | 4 |
| <a id="cpu-coordinator-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator | 107 ms | 105 ms | 112 ms | median | 79 |
| <a id="cpu-coordinator-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-certificate | 367 ms | 364 ms | 372 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-keygen | 31.8 ms | 31.8 ms | 32 ms | median | 4 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-offline | 99.3 ms | 97.1 ms | 104 ms | median | 79 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-online | 8.05 ms | 7.89 ms | 8.39 ms | median | 79 |
| <a id="cpu-coordinator-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-reshare | 4.78 ms | 4.77 ms | 4.8 ms | median | 4 |
| <a id="cpu-party-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party | 94.3 ms | 91.9 ms | 98.7 ms | median | 79 |
| <a id="cpu-party-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-certificate | 267 ms | 263 ms | 271 ms | median | 4 |
| <a id="cpu-party-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-keygen | 54.9 ms | 54.8 ms | 55.1 ms | median | 4 |
| <a id="cpu-party-mean-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean | 77.1 ms | 75.3 ms | 80.8 ms | median | 79 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-keygen | 45 ms | 44.9 ms | 45 ms | median | 4 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-offline | 71.4 ms | 69.7 ms | 74.8 ms | median | 79 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-online | 8.39 ms | 8.18 ms | 8.72 ms | median | 79 |
| <a id="cpu-party-mean-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-reshare | 17.8 ms | 17.8 ms | 17.8 ms | median | 4 |
| <a id="cpu-party-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-offline | 85.8 ms | 83.6 ms | 89.8 ms | median | 79 |
| <a id="cpu-party-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-online | 9.14 ms | 8.76 ms | 9.61 ms | median | 79 |
| <a id="cpu-party-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-reshare | 20 ms | 19.8 ms | 20.2 ms | median | 4 |
| <a id="in-bytes-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>in-bytes-certificate | 1.02 MB | 1.02 MB | 1.02 MB | mean | 4 |
| <a id="in-bytes-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 4 |
| <a id="in-bytes-later-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>in-bytes-later | 339 kB | 304 kB | 394 kB | mean | 79 |
| <a id="in-bytes-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>in-bytes-offline | 308 kB | 276 kB | 358 kB | mean | 79 |
| <a id="in-bytes-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>in-bytes-online | 30.9 kB | 27.8 kB | 35.9 kB | mean | 79 |
| <a id="in-bytes-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>in-bytes-reshare | 138 kB | 138 kB | 138 kB | mean | 4 |
| <a id="rounds-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>rounds-certificate | 27 | 27 | 27 | mean | 4 |
| <a id="rounds-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>rounds-keygen | 28 | 28 | 28 | mean | 4 |
| <a id="rounds-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>rounds-offline | 20 | 20 | 20 | mean | 4 |
| <a id="rounds-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>rounds-online | 9.13 | 8.32 | 10.4 | mean | 79 |
| <a id="rounds-online-p90-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>rounds-online-p90 | 12.8 | 6 | 37 | p90 | 79 |
| <a id="rounds-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 4 |
| <a id="store-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>store | 1.09 MB | 1.09 MB | 1.09 MB | mean | 4 |
| <a id="wall-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall | 206 ms | 202 ms | 216 ms | median | 79 |
| <a id="wall-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-certificate | 648 ms | 641 ms | 652 ms | median | 4 |
| <a id="wall-first-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-first | 4.43 s | 4.42 s | 4.46 s | median | 4 |
| <a id="wall-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-keygen | 89.2 ms | 88.9 ms | 89.6 ms | median | 4 |
| <a id="wall-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-offline | 188 ms | 184 ms | 198 ms | median | 79 |
| <a id="wall-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-online | 17.6 ms | 17 ms | 18.7 ms | median | 79 |
| <a id="wall-online-p90-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-online-p90 | 28.7 ms | 11.9 ms | 76.3 ms | p90 | 79 |
| <a id="wall-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-reshare | 27.4 ms | 27.1 ms | 27.6 ms | median | 4 |

<a id="t17-n25-f8-batch32-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 32, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch32-sealed1"></a>accept | 0.562 | 0.531 | 0.625 | mean | 96 |
| <a id="bytes-first-t17-n25-f8-batch32-sealed1"></a>bytes-first | 6.46 MB | 6.45 MB | 6.46 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f8-batch32-sealed1"></a>bytes-later | 374 kB | 338 kB | 396 kB | mean | 54 |
| <a id="bytes-offline-t17-n25-f8-batch32-sealed1"></a>bytes-offline | 358 kB | 322 kB | 379 kB | mean | 54 |
| <a id="bytes-online-t17-n25-f8-batch32-sealed1"></a>bytes-online | 16.8 kB | 15.8 kB | 17.8 kB | mean | 54 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch32-sealed1"></a>coordinator-bytes-later | 8.64 MB | 7.79 MB | 9.16 MB | mean | 54 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch32-sealed1"></a>coordinator-bytes-offline | 8.08 MB | 7.27 MB | 8.55 MB | mean | 54 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch32-sealed1"></a>coordinator-bytes-online | 565 kB | 520 kB | 611 kB | mean | 54 |
| <a id="cpu-coordinator-t17-n25-f8-batch32-sealed1"></a>cpu-coordinator | 153 ms | 146 ms | 157 ms | median | 54 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch32-sealed1"></a>cpu-coordinator-offline | 144 ms | 138 ms | 148 ms | median | 54 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch32-sealed1"></a>cpu-coordinator-online | 8.78 ms | 8.6 ms | 8.91 ms | median | 54 |
| <a id="cpu-party-t17-n25-f8-batch32-sealed1"></a>cpu-party | 65 ms | 61.5 ms | 65.2 ms | median | 54 |
| <a id="cpu-party-mean-t17-n25-f8-batch32-sealed1"></a>cpu-party-mean | 55.2 ms | 51.3 ms | 55.4 ms | median | 54 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch32-sealed1"></a>cpu-party-mean-offline | 51.1 ms | 47.5 ms | 51.3 ms | median | 54 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch32-sealed1"></a>cpu-party-mean-online | 5.71 ms | 5.46 ms | 5.89 ms | median | 54 |
| <a id="cpu-party-offline-t17-n25-f8-batch32-sealed1"></a>cpu-party-offline | 58.9 ms | 55.9 ms | 59.3 ms | median | 54 |
| <a id="cpu-party-online-t17-n25-f8-batch32-sealed1"></a>cpu-party-online | 5.91 ms | 5.86 ms | 6.11 ms | median | 54 |
| <a id="in-bytes-later-t17-n25-f8-batch32-sealed1"></a>in-bytes-later | 373 kB | 336 kB | 396 kB | mean | 54 |
| <a id="in-bytes-offline-t17-n25-f8-batch32-sealed1"></a>in-bytes-offline | 340 kB | 306 kB | 360 kB | mean | 54 |
| <a id="in-bytes-online-t17-n25-f8-batch32-sealed1"></a>in-bytes-online | 33.3 kB | 30.6 kB | 36 kB | mean | 54 |
| <a id="rounds-offline-t17-n25-f8-batch32-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t17-n25-f8-batch32-sealed1"></a>rounds-online | 9.72 | 9.05 | 10.4 | mean | 54 |
| <a id="rounds-online-p90-t17-n25-f8-batch32-sealed1"></a>rounds-online-p90 | 16 | 6 | 36 | p90 | 54 |
| <a id="store-t17-n25-f8-batch32-sealed1"></a>store | 1.04 MB | 1.04 MB | 1.04 MB | mean | 3 |
| <a id="verify-bytes-t17-n25-f8-batch32-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-batch32-sealed1"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 992 |
| <a id="void-t17-n25-f8-batch32-sealed1"></a>void | 0.0208 | 0 | 0.0625 | mean | 96 |
| <a id="wall-t17-n25-f8-batch32-sealed1"></a>wall | 220 ms | 210 ms | 224 ms | median | 54 |
| <a id="wall-first-t17-n25-f8-batch32-sealed1"></a>wall-first | 3.62 s | 3.56 s | 3.68 s | median | 3 |
| <a id="wall-offline-t17-n25-f8-batch32-sealed1"></a>wall-offline | 204 ms | 195 ms | 208 ms | median | 54 |
| <a id="wall-online-t17-n25-f8-batch32-sealed1"></a>wall-online | 15.1 ms | 14.9 ms | 15.3 ms | median | 54 |
| <a id="wall-online-p90-t17-n25-f8-batch32-sealed1"></a>wall-online-p90 | 24.3 ms | 9.23 ms | 55.8 ms | p90 | 54 |

<a id="t17-n25-f8-batch4-cheaters0-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 0, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters0-sealed1"></a>bytes-first | 1.1 MB | 996 kB | 2.01 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters0-sealed1"></a>failed-sets | 0 | 0 | 0 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters1-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 1, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters1-sealed1"></a>bytes-first | 2.28 MB | 2.03 MB | 3.3 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters1-sealed1"></a>failed-sets | 1 | 1 | 1 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters2-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 2, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters2-sealed1"></a>bytes-first | 3.25 MB | 2.14 MB | 3.6 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters2-sealed1"></a>failed-sets | 1.9 | 1 | 2 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters3-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 3, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters3-sealed1"></a>bytes-first | 4.27 MB | 2.13 MB | 5.51 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters3-sealed1"></a>failed-sets | 2.5 | 1 | 3 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters4-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 4, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters4-sealed1"></a>bytes-first | 6.71 MB | 4.96 MB | 8.77 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters4-sealed1"></a>failed-sets | 3.5 | 3 | 4 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters5-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 5, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters5-sealed1"></a>bytes-first | 7.34 MB | 4.96 MB | 10.7 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters5-sealed1"></a>failed-sets | 3.9 | 3 | 5 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters6-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 6, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters6-sealed1"></a>bytes-first | 11.7 MB | 8.62 MB | 16.7 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters6-sealed1"></a>failed-sets | 5.3 | 4 | 7 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters7-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 7, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters7-sealed1"></a>bytes-first | 15.1 MB | 10.1 MB | 24 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters7-sealed1"></a>failed-sets | 6.6 | 5 | 9 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters8-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 8, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters8-sealed1"></a>bytes-first | 21.3 MB | 7.34 MB | 36.1 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters8-sealed1"></a>failed-sets | 8.4 | 4 | 13 | mean | 10 |

<a id="t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>

## t = 17, n = 25, f = 8, batch = 4, parallel = 4, variant = full, key = fips

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>accept | 0.5 | 0.438 | 0.562 | mean | 64 |
| <a id="bytes-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-certificate | 1 MB | 998 kB | 1.01 MB | mean | 4 |
| <a id="bytes-first-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-first | 2 MB | 2 MB | 2 MB | mean | 4 |
| <a id="bytes-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-keygen | 650 kB | 650 kB | 650 kB | mean | 4 |
| <a id="bytes-later-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-later | 1.14 MB | 993 kB | 1.33 MB | mean | 14 |
| <a id="bytes-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-offline | 1.1 MB | 964 kB | 1.29 MB | mean | 14 |
| <a id="bytes-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-online | 33.8 kB | 28.7 kB | 40.7 kB | mean | 14 |
| <a id="bytes-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-reshare | 99.1 kB | 99.1 kB | 99.1 kB | mean | 4 |
| <a id="coordinator-bytes-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-certificate | 23 MB | 23 MB | 23 MB | mean | 4 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-keygen | 15.2 MB | 15.2 MB | 15.2 MB | mean | 4 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-later | 26.1 MB | 22.9 MB | 30.5 MB | mean | 14 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-offline | 24.8 MB | 21.7 MB | 29 MB | mean | 14 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-online | 1.33 MB | 1.16 MB | 1.55 MB | mean | 14 |
| <a id="coordinator-bytes-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-reshare | 4.3 MB | 4.3 MB | 4.3 MB | mean | 4 |
| <a id="cpu-coordinator-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator | 427 ms | 367 ms | 486 ms | median | 14 |
| <a id="cpu-coordinator-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-certificate | 366 ms | 365 ms | 369 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-keygen | 31.8 ms | 31.7 ms | 31.8 ms | median | 4 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-offline | 406 ms | 350 ms | 462 ms | median | 14 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-online | 21.1 ms | 18.1 ms | 24.2 ms | median | 14 |
| <a id="cpu-coordinator-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-reshare | 4.71 ms | 4.65 ms | 4.77 ms | median | 4 |
| <a id="cpu-party-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party | 305 ms | 265 ms | 343 ms | median | 14 |
| <a id="cpu-party-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-certificate | 261 ms | 260 ms | 265 ms | median | 4 |
| <a id="cpu-party-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-keygen | 54.9 ms | 54.7 ms | 55.1 ms | median | 4 |
| <a id="cpu-party-mean-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean | 259 ms | 223 ms | 295 ms | median | 14 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-keygen | 44.9 ms | 44.8 ms | 45.1 ms | median | 4 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-offline | 247 ms | 213 ms | 282 ms | median | 14 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-online | 17.4 ms | 15.2 ms | 19.5 ms | median | 14 |
| <a id="cpu-party-mean-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-reshare | 17.8 ms | 17.8 ms | 17.9 ms | median | 4 |
| <a id="cpu-party-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-offline | 288 ms | 250 ms | 324 ms | median | 14 |
| <a id="cpu-party-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-online | 17.6 ms | 15.4 ms | 19.7 ms | median | 14 |
| <a id="cpu-party-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-reshare | 19.8 ms | 19.7 ms | 19.9 ms | median | 4 |
| <a id="in-bytes-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>in-bytes-certificate | 1.02 MB | 1.02 MB | 1.02 MB | mean | 4 |
| <a id="in-bytes-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 4 |
| <a id="in-bytes-later-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>in-bytes-later | 1.16 MB | 1.01 MB | 1.35 MB | mean | 14 |
| <a id="in-bytes-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>in-bytes-offline | 1.08 MB | 944 kB | 1.26 MB | mean | 14 |
| <a id="in-bytes-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>in-bytes-online | 78 kB | 68.2 kB | 90.9 kB | mean | 14 |
| <a id="in-bytes-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>in-bytes-reshare | 138 kB | 138 kB | 138 kB | mean | 4 |
| <a id="rounds-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>rounds-certificate | 27 | 27 | 27 | mean | 4 |
| <a id="rounds-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>rounds-keygen | 28 | 28 | 28 | mean | 4 |
| <a id="rounds-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>rounds-offline | 20 | 20 | 20 | mean | 16 |
| <a id="rounds-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>rounds-online | 6.71 | 6 | 7.67 | mean | 14 |
| <a id="rounds-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 4 |
| <a id="store-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>store | 249 kB | 249 kB | 249 kB | mean | 4 |
| <a id="wall-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall | 736 ms | 636 ms | 834 ms | median | 14 |
| <a id="wall-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall-certificate | 631 ms | 630 ms | 637 ms | median | 4 |
| <a id="wall-first-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall-first | 1.26 s | 1.26 s | 1.27 s | median | 4 |
| <a id="wall-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall-keygen | 89 ms | 88.6 ms | 89.5 ms | median | 4 |
| <a id="wall-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall-offline | 697 ms | 602 ms | 790 ms | median | 14 |
| <a id="wall-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall-online | 38.9 ms | 33.7 ms | 44.1 ms | median | 14 |
| <a id="wall-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall-reshare | 27 ms | 26.8 ms | 27.3 ms | median | 4 |

<a id="t17-n25-f8-batch4-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch4-sealed1"></a>accept | 0.583 | 0.25 | 0.75 | mean | 12 |
| <a id="bytes-first-t17-n25-f8-batch4-sealed1"></a>bytes-first | 1 MB | 996 kB | 1.01 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f8-batch4-sealed1"></a>bytes-later | 439 kB | 342 kB | 1.02 MB | mean | 7 |
| <a id="bytes-offline-t17-n25-f8-batch4-sealed1"></a>bytes-offline | 422 kB | 328 kB | 985 kB | mean | 7 |
| <a id="bytes-online-t17-n25-f8-batch4-sealed1"></a>bytes-online | 16.5 kB | 13.7 kB | 33.6 kB | mean | 7 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch4-sealed1"></a>coordinator-bytes-later | 10.2 MB | 7.93 MB | 23.8 MB | mean | 7 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch4-sealed1"></a>coordinator-bytes-offline | 9.64 MB | 7.49 MB | 22.5 MB | mean | 7 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch4-sealed1"></a>coordinator-bytes-online | 557 kB | 433 kB | 1.3 MB | mean | 7 |
| <a id="cpu-coordinator-t17-n25-f8-batch4-sealed1"></a>cpu-coordinator | 148 ms | 147 ms | 299 ms | median | 7 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch4-sealed1"></a>cpu-coordinator-offline | 141 ms | 141 ms | 286 ms | median | 7 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch4-sealed1"></a>cpu-coordinator-online | 6.54 ms | 6.54 ms | 12.5 ms | median | 7 |
| <a id="cpu-party-t17-n25-f8-batch4-sealed1"></a>cpu-party | 63.6 ms | 62.2 ms | 122 ms | median | 7 |
| <a id="cpu-party-mean-t17-n25-f8-batch4-sealed1"></a>cpu-party-mean | 52.2 ms | 52 ms | 104 ms | median | 7 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch4-sealed1"></a>cpu-party-mean-offline | 49.2 ms | 49.1 ms | 98 ms | median | 7 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch4-sealed1"></a>cpu-party-mean-online | 4.35 ms | 4.32 ms | 8.65 ms | median | 7 |
| <a id="cpu-party-offline-t17-n25-f8-batch4-sealed1"></a>cpu-party-offline | 59.3 ms | 57.9 ms | 113 ms | median | 7 |
| <a id="cpu-party-online-t17-n25-f8-batch4-sealed1"></a>cpu-party-online | 4.53 ms | 4.47 ms | 8.97 ms | median | 7 |
| <a id="in-bytes-later-t17-n25-f8-batch4-sealed1"></a>in-bytes-later | 451 kB | 351 kB | 1.05 MB | mean | 7 |
| <a id="in-bytes-offline-t17-n25-f8-batch4-sealed1"></a>in-bytes-offline | 418 kB | 325 kB | 976 kB | mean | 7 |
| <a id="in-bytes-online-t17-n25-f8-batch4-sealed1"></a>in-bytes-online | 32.7 kB | 25.5 kB | 76.4 kB | mean | 7 |
| <a id="rounds-offline-t17-n25-f8-batch4-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t17-n25-f8-batch4-sealed1"></a>rounds-online | 9.57 | 7.67 | 21 | mean | 7 |
| <a id="store-t17-n25-f8-batch4-sealed1"></a>store | 201 kB | 201 kB | 201 kB | mean | 3 |
| <a id="verify-bytes-t17-n25-f8-batch4-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-batch4-sealed1"></a>verify-time | 202 µs | 201 µs | 205 µs | median | 992 |
| <a id="void-t17-n25-f8-batch4-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t17-n25-f8-batch4-sealed1"></a>wall | 214 ms | 212 ms | 425 ms | median | 7 |
| <a id="wall-first-t17-n25-f8-batch4-sealed1"></a>wall-first | 618 ms | 610 ms | 623 ms | median | 3 |
| <a id="wall-offline-t17-n25-f8-batch4-sealed1"></a>wall-offline | 203 ms | 201 ms | 404 ms | median | 7 |
| <a id="wall-online-t17-n25-f8-batch4-sealed1"></a>wall-online | 11.2 ms | 11.1 ms | 21.8 ms | median | 7 |

<a id="t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>

## t = 67, n = 100, f = 33, batch = 32, parallel = 1, variant = full, key = fips

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>accept | 0.641 | 0.594 | 0.688 | mean | 64 |
| <a id="bytes-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-certificate | 581 kB | 580 kB | 583 kB | mean | 2 |
| <a id="bytes-first-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-first | 3.44 MB | 3.43 MB | 3.46 MB | mean | 2 |
| <a id="bytes-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-keygen | 1.26 MB | 838 kB | 1.67 MB | mean | 2 |
| <a id="bytes-later-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-later | 165 kB | 154 kB | 177 kB | mean | 41 |
| <a id="bytes-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-offline | 138 kB | 129 kB | 149 kB | mean | 41 |
| <a id="bytes-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-online | 26.9 kB | 25.7 kB | 28.4 kB | mean | 41 |
| <a id="bytes-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-reshare | 272 kB | 272 kB | 272 kB | mean | 2 |
| <a id="coordinator-bytes-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-certificate | 54.4 MB | 54.4 MB | 54.4 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-keygen | 122 MB | 83 MB | 161 MB | mean | 2 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-later | 14.6 MB | 13.6 MB | 15.7 MB | mean | 41 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-offline | 11.6 MB | 10.8 MB | 12.5 MB | mean | 41 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-online | 3 MB | 2.84 MB | 3.19 MB | mean | 41 |
| <a id="coordinator-bytes-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-reshare | 51.5 MB | 51.5 MB | 51.5 MB | mean | 2 |
| <a id="cpu-coordinator-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator | 254 ms | 243 ms | 265 ms | median | 41 |
| <a id="cpu-coordinator-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-certificate | 1.14 s | 1.13 s | 1.15 s | median | 2 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-keygen | 205 ms | 170 ms | 241 ms | median | 2 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-offline | 231 ms | 220 ms | 242 ms | median | 41 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-online | 22.9 ms | 22.2 ms | 23.5 ms | median | 41 |
| <a id="cpu-coordinator-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-reshare | 33.8 ms | 33.7 ms | 33.9 ms | median | 2 |
| <a id="cpu-party-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party | 75.6 ms | 73.3 ms | 77.9 ms | median | 41 |
| <a id="cpu-party-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-certificate | 557 ms | 553 ms | 562 ms | median | 2 |
| <a id="cpu-party-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-keygen | 264 ms | 253 ms | 274 ms | median | 2 |
| <a id="cpu-party-mean-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean | 59.1 ms | 57 ms | 61.2 ms | median | 41 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-keygen | 179 ms | 152 ms | 205 ms | median | 2 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-offline | 47 ms | 45.3 ms | 48.6 ms | median | 41 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-online | 17.6 ms | 17 ms | 18.2 ms | median | 41 |
| <a id="cpu-party-mean-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-reshare | 68.4 ms | 68.3 ms | 68.5 ms | median | 2 |
| <a id="cpu-party-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-offline | 58.1 ms | 56.2 ms | 60.1 ms | median | 41 |
| <a id="cpu-party-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-online | 18.5 ms | 17.8 ms | 19.1 ms | median | 41 |
| <a id="cpu-party-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-reshare | 84.6 ms | 84 ms | 85.2 ms | median | 2 |
| <a id="in-bytes-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>in-bytes-certificate | 669 kB | 669 kB | 669 kB | mean | 2 |
| <a id="in-bytes-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>in-bytes-keygen | 1.3 MB | 885 kB | 1.72 MB | mean | 2 |
| <a id="in-bytes-later-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>in-bytes-later | 178 kB | 167 kB | 192 kB | mean | 41 |
| <a id="in-bytes-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>in-bytes-offline | 134 kB | 124 kB | 144 kB | mean | 41 |
| <a id="in-bytes-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>in-bytes-online | 44.8 kB | 42.4 kB | 47.5 kB | mean | 41 |
| <a id="in-bytes-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>in-bytes-reshare | 389 kB | 389 kB | 389 kB | mean | 2 |
| <a id="rounds-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>rounds-certificate | 27 | 27 | 27 | mean | 2 |
| <a id="rounds-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>rounds-keygen | 41.5 | 28 | 55 | mean | 2 |
| <a id="rounds-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>rounds-offline | 20 | 20 | 20 | mean | 2 |
| <a id="rounds-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>rounds-online | 8.68 | 8.27 | 9.16 | mean | 41 |
| <a id="rounds-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 2 |
| <a id="store-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>store | 1.33 MB | 1.33 MB | 1.33 MB | mean | 2 |
| <a id="wall-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall | 340 ms | 325 ms | 356 ms | median | 41 |
| <a id="wall-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall-certificate | 1.73 s | 1.72 s | 1.74 s | median | 2 |
| <a id="wall-first-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall-first | 7.77 s | 7.71 s | 7.83 s | median | 2 |
| <a id="wall-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall-keygen | 515 ms | 480 ms | 551 ms | median | 2 |
| <a id="wall-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall-offline | 294 ms | 280 ms | 308 ms | median | 41 |
| <a id="wall-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall-online | 46.2 ms | 44.6 ms | 47.9 ms | median | 41 |
| <a id="wall-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall-reshare | 128 ms | 128 ms | 129 ms | median | 2 |

<a id="t67-n100-f33-batch32-sealed1"></a>

## t = 67, n = 100, f = 33, batch = 32, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch32-sealed1"></a>accept | 0.625 | 0.594 | 0.656 | mean | 96 |
| <a id="bytes-first-t67-n100-f33-batch32-sealed1"></a>bytes-first | 2.94 MB | 2.93 MB | 2.94 MB | mean | 3 |
| <a id="bytes-later-t67-n100-f33-batch32-sealed1"></a>bytes-later | 173 kB | 165 kB | 182 kB | mean | 60 |
| <a id="bytes-offline-t67-n100-f33-batch32-sealed1"></a>bytes-offline | 145 kB | 139 kB | 153 kB | mean | 60 |
| <a id="bytes-online-t67-n100-f33-batch32-sealed1"></a>bytes-online | 27.9 kB | 26.7 kB | 29.1 kB | mean | 60 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch32-sealed1"></a>coordinator-bytes-later | 15.6 MB | 14.8 MB | 16.4 MB | mean | 60 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch32-sealed1"></a>coordinator-bytes-offline | 12.5 MB | 11.9 MB | 13.1 MB | mean | 60 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch32-sealed1"></a>coordinator-bytes-online | 3.13 MB | 2.98 MB | 3.29 MB | mean | 60 |
| <a id="cpu-coordinator-t67-n100-f33-batch32-sealed1"></a>cpu-coordinator | 289 ms | 283 ms | 300 ms | median | 60 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch32-sealed1"></a>cpu-coordinator-offline | 261 ms | 257 ms | 272 ms | median | 60 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch32-sealed1"></a>cpu-coordinator-online | 27.1 ms | 26.4 ms | 27.8 ms | median | 60 |
| <a id="cpu-party-t67-n100-f33-batch32-sealed1"></a>cpu-party | 38.2 ms | 37.4 ms | 39.4 ms | median | 60 |
| <a id="cpu-party-mean-t67-n100-f33-batch32-sealed1"></a>cpu-party-mean | 30 ms | 29.2 ms | 30.8 ms | median | 60 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch32-sealed1"></a>cpu-party-mean-offline | 22.7 ms | 22.1 ms | 23.3 ms | median | 60 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch32-sealed1"></a>cpu-party-mean-online | 10.6 ms | 10.3 ms | 10.8 ms | median | 60 |
| <a id="cpu-party-offline-t67-n100-f33-batch32-sealed1"></a>cpu-party-offline | 27.5 ms | 27 ms | 28.4 ms | median | 60 |
| <a id="cpu-party-online-t67-n100-f33-batch32-sealed1"></a>cpu-party-online | 11.4 ms | 11.1 ms | 11.6 ms | median | 60 |
| <a id="in-bytes-later-t67-n100-f33-batch32-sealed1"></a>in-bytes-later | 190 kB | 181 kB | 200 kB | mean | 60 |
| <a id="in-bytes-offline-t67-n100-f33-batch32-sealed1"></a>in-bytes-offline | 143 kB | 136 kB | 150 kB | mean | 60 |
| <a id="in-bytes-online-t67-n100-f33-batch32-sealed1"></a>in-bytes-online | 46.6 kB | 44.4 kB | 49.1 kB | mean | 60 |
| <a id="rounds-offline-t67-n100-f33-batch32-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t67-n100-f33-batch32-sealed1"></a>rounds-online | 9 | 8.62 | 9.42 | mean | 60 |
| <a id="rounds-online-p90-t67-n100-f33-batch32-sealed1"></a>rounds-online-p90 | 11.5 | 6 | 26 | p90 | 60 |
| <a id="store-t67-n100-f33-batch32-sealed1"></a>store | 1.17 MB | 1.17 MB | 1.17 MB | mean | 3 |
| <a id="verify-bytes-t67-n100-f33-batch32-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch32-sealed1"></a>verify-time | 200 µs | 199 µs | 200 µs | median | 992 |
| <a id="void-t67-n100-f33-batch32-sealed1"></a>void | 0 | 0 | 0 | mean | 96 |
| <a id="wall-t67-n100-f33-batch32-sealed1"></a>wall | 329 ms | 323 ms | 342 ms | median | 60 |
| <a id="wall-first-t67-n100-f33-batch32-sealed1"></a>wall-first | 5.93 s | 5.89 s | 5.97 s | median | 3 |
| <a id="wall-offline-t67-n100-f33-batch32-sealed1"></a>wall-offline | 290 ms | 285 ms | 302 ms | median | 60 |
| <a id="wall-online-t67-n100-f33-batch32-sealed1"></a>wall-online | 38.9 ms | 37.8 ms | 39.8 ms | median | 60 |
| <a id="wall-online-p90-t67-n100-f33-batch32-sealed1"></a>wall-online-p90 | 51 ms | 25.6 ms | 118 ms | p90 | 60 |

<a id="t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>

## t = 67, n = 100, f = 33, batch = 4, parallel = 4, variant = full, key = fips

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>accept | 0.656 | 0.438 | 0.875 | mean | 32 |
| <a id="bytes-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-certificate | 581 kB | 580 kB | 583 kB | mean | 2 |
| <a id="bytes-first-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-first | 1.16 MB | 1.16 MB | 1.16 MB | mean | 2 |
| <a id="bytes-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-keygen | 1.26 MB | 838 kB | 1.67 MB | mean | 2 |
| <a id="bytes-later-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-later | 578 kB | 575 kB | 580 kB | mean | 8 |
| <a id="bytes-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-offline | 539 kB | 539 kB | 539 kB | mean | 8 |
| <a id="bytes-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-online | 38.9 kB | 36.1 kB | 41.7 kB | mean | 8 |
| <a id="bytes-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-reshare | 272 kB | 272 kB | 272 kB | mean | 2 |
| <a id="coordinator-bytes-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-certificate | 54.4 MB | 54.4 MB | 54.4 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-keygen | 122 MB | 83 MB | 161 MB | mean | 2 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-later | 54 MB | 54 MB | 54 MB | mean | 8 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-offline | 48.5 MB | 48.5 MB | 48.5 MB | mean | 8 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-online | 5.55 MB | 5.55 MB | 5.55 MB | mean | 8 |
| <a id="coordinator-bytes-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-reshare | 51.5 MB | 51.5 MB | 51.5 MB | mean | 2 |
| <a id="cpu-coordinator-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator | 1.14 s | 1.13 s | 1.14 s | median | 8 |
| <a id="cpu-coordinator-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-certificate | 1.14 s | 1.13 s | 1.14 s | median | 2 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-keygen | 202 ms | 169 ms | 236 ms | median | 2 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-offline | 1.09 s | 1.09 s | 1.09 s | median | 8 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-online | 44.6 ms | 43.9 ms | 45.2 ms | median | 8 |
| <a id="cpu-coordinator-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-reshare | 33.6 ms | 33.6 ms | 33.7 ms | median | 2 |
| <a id="cpu-party-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party | 541 ms | 541 ms | 541 ms | median | 8 |
| <a id="cpu-party-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-certificate | 563 ms | 552 ms | 574 ms | median | 2 |
| <a id="cpu-party-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-keygen | 212 ms | 178 ms | 246 ms | median | 2 |
| <a id="cpu-party-mean-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean | 509 ms | 508 ms | 509 ms | median | 8 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-keygen | 176 ms | 148 ms | 203 ms | median | 2 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-offline | 493 ms | 493 ms | 494 ms | median | 8 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-online | 22.4 ms | 22.3 ms | 22.4 ms | median | 8 |
| <a id="cpu-party-mean-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-reshare | 67.6 ms | 67.6 ms | 67.6 ms | median | 2 |
| <a id="cpu-party-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-offline | 519 ms | 518 ms | 519 ms | median | 8 |
| <a id="cpu-party-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-online | 24.1 ms | 23.4 ms | 24.8 ms | median | 8 |
| <a id="cpu-party-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-reshare | 81.3 ms | 80.8 ms | 81.8 ms | median | 2 |
| <a id="in-bytes-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>in-bytes-certificate | 669 kB | 669 kB | 669 kB | mean | 2 |
| <a id="in-bytes-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>in-bytes-keygen | 1.3 MB | 885 kB | 1.72 MB | mean | 2 |
| <a id="in-bytes-later-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>in-bytes-later | 666 kB | 666 kB | 666 kB | mean | 8 |
| <a id="in-bytes-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>in-bytes-offline | 583 kB | 583 kB | 583 kB | mean | 8 |
| <a id="in-bytes-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>in-bytes-online | 82.9 kB | 82.9 kB | 82.9 kB | mean | 8 |
| <a id="in-bytes-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>in-bytes-reshare | 389 kB | 389 kB | 389 kB | mean | 2 |
| <a id="rounds-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>rounds-certificate | 27 | 27 | 27 | mean | 2 |
| <a id="rounds-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>rounds-keygen | 41.5 | 28 | 55 | mean | 2 |
| <a id="rounds-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>rounds-offline | 20 | 20 | 20 | mean | 8 |
| <a id="rounds-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>rounds-online | 6 | 6 | 6 | mean | 8 |
| <a id="rounds-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 2 |
| <a id="store-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>store | 489 kB | 489 kB | 489 kB | mean | 2 |
| <a id="wall-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall | 1.7 s | 1.7 s | 1.71 s | median | 8 |
| <a id="wall-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall-certificate | 1.75 s | 1.73 s | 1.78 s | median | 2 |
| <a id="wall-first-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall-first | 3.46 s | 3.45 s | 3.48 s | median | 2 |
| <a id="wall-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall-keygen | 435 ms | 363 ms | 506 ms | median | 2 |
| <a id="wall-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall-offline | 1.63 s | 1.63 s | 1.64 s | median | 8 |
| <a id="wall-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall-online | 69.7 ms | 69.6 ms | 69.8 ms | median | 8 |
| <a id="wall-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall-reshare | 125 ms | 125 ms | 126 ms | median | 2 |

<a id="t67-n100-f33-batch4-sealed1"></a>

## t = 67, n = 100, f = 33, batch = 4, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch4-sealed1"></a>accept | 0.333 | 0.25 | 0.5 | mean | 12 |
| <a id="bytes-first-t67-n100-f33-batch4-sealed1"></a>bytes-first | 659 kB | 638 kB | 669 kB | mean | 3 |
| <a id="bytes-later-t67-n100-f33-batch4-sealed1"></a>bytes-later | 514 kB | 344 kB | 684 kB | mean | 4 |
| <a id="bytes-offline-t67-n100-f33-batch4-sealed1"></a>bytes-offline | 465 kB | 310 kB | 620 kB | mean | 4 |
| <a id="bytes-online-t67-n100-f33-batch4-sealed1"></a>bytes-online | 49 kB | 33.9 kB | 64.2 kB | mean | 4 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch4-sealed1"></a>coordinator-bytes-later | 50.7 MB | 33.8 MB | 67.6 MB | mean | 4 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch4-sealed1"></a>coordinator-bytes-offline | 44.9 MB | 29.9 MB | 59.8 MB | mean | 4 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch4-sealed1"></a>coordinator-bytes-online | 5.86 MB | 3.91 MB | 7.81 MB | mean | 4 |
| <a id="cpu-coordinator-t67-n100-f33-batch4-sealed1"></a>cpu-coordinator | 1.27 s | 958 ms | 1.27 s | median | 4 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch4-sealed1"></a>cpu-coordinator-offline | 1.21 s | 909 ms | 1.21 s | median | 4 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch4-sealed1"></a>cpu-coordinator-online | 63.2 ms | 48.6 ms | 63.8 ms | median | 4 |
| <a id="cpu-party-t67-n100-f33-batch4-sealed1"></a>cpu-party | 169 ms | 127 ms | 170 ms | median | 4 |
| <a id="cpu-party-mean-t67-n100-f33-batch4-sealed1"></a>cpu-party-mean | 138 ms | 104 ms | 139 ms | median | 4 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch4-sealed1"></a>cpu-party-mean-offline | 120 ms | 90.3 ms | 121 ms | median | 4 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch4-sealed1"></a>cpu-party-mean-online | 26.1 ms | 19.6 ms | 26.1 ms | median | 4 |
| <a id="cpu-party-offline-t67-n100-f33-batch4-sealed1"></a>cpu-party-offline | 143 ms | 107 ms | 144 ms | median | 4 |
| <a id="cpu-party-online-t67-n100-f33-batch4-sealed1"></a>cpu-party-online | 27.6 ms | 20.7 ms | 27.7 ms | median | 4 |
| <a id="in-bytes-later-t67-n100-f33-batch4-sealed1"></a>in-bytes-later | 616 kB | 410 kB | 821 kB | mean | 4 |
| <a id="in-bytes-offline-t67-n100-f33-batch4-sealed1"></a>in-bytes-offline | 528 kB | 352 kB | 704 kB | mean | 4 |
| <a id="in-bytes-online-t67-n100-f33-batch4-sealed1"></a>in-bytes-online | 87.5 kB | 58.3 kB | 117 kB | mean | 4 |
| <a id="rounds-offline-t67-n100-f33-batch4-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t67-n100-f33-batch4-sealed1"></a>rounds-online | 16 | 11 | 21 | mean | 4 |
| <a id="store-t67-n100-f33-batch4-sealed1"></a>store | 324 kB | 324 kB | 324 kB | mean | 3 |
| <a id="verify-bytes-t67-n100-f33-batch4-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch4-sealed1"></a>verify-time | 200 µs | 199 µs | 200 µs | median | 992 |
| <a id="void-t67-n100-f33-batch4-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t67-n100-f33-batch4-sealed1"></a>wall | 1.45 s | 1.09 s | 1.46 s | median | 4 |
| <a id="wall-first-t67-n100-f33-batch4-sealed1"></a>wall-first | 1.43 s | 1.41 s | 1.43 s | median | 3 |
| <a id="wall-offline-t67-n100-f33-batch4-sealed1"></a>wall-offline | 1.36 s | 1.02 s | 1.36 s | median | 4 |
| <a id="wall-online-t67-n100-f33-batch4-sealed1"></a>wall-online | 91.5 ms | 70 ms | 92.3 ms | median | 4 |
