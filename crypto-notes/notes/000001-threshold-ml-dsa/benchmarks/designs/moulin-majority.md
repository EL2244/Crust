# Measured costs: Majority Moulin

A refused key counts in the cost of the next one. Rows book each batch ahead of the message, as for a party that holds a spare one. The claims on keys allow this. The claims on identification allow it under four rules for the coordinator, which no code runs, if the cap on live runs at each host is at least two. Only the first of two failures then leaves a finding, so up to twice as many batches can fail ([proof](../../proofs/moulin-majority-findings.md#2-the-theorems)). With one batch of 32 at a time, [2.3% of signatures](../../code/calc/moulin/batch_waits.py) wait for the next batch, where attempts run one by one, no batch expires and messages leave time to prepare a batch. A coordinator that retires a batch of 32 between signatures once one attempt is left brings this under 1%, for 1.8% more bytes ahead of the message. At batches of 8 it retires a batch once fewer than four attempts are left, for 41% more (all [computed](../../code/calc/moulin/batch_waits.py) at a pass rate of 0.58). The specification retires a batch only at its expiry, and an earlier retirement takes the same steps, so identification holds ([proof](../../proofs/moulin-majority-findings.md#2-the-theorems); Lean for static corruption without the sealed layer). See the [page](../../ideas/test-hidden/moulin-majority.md), [specification](../../specs/moulin-majority.md), [moulin-majority-full](../../code/moulin/majority-full), [moulin-majority](../../code/moulin/majority).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *full*: the larger library in code/moulin/majority-full, whose first signature also holds the certificate of the key, and whose online times hold the approval of the message; *parallel*: attempts signed at once; *sealed*: messages between parties are sealed, and their bytes are counted.

Costs of this design: *void*: the share of prepared attempts that were void and met no message; *rounds-certificate*: rounds of the signature by which a new key certifies its report, with the round of reports; *bytes-certificate*: bytes sent in them; *in-bytes-certificate*: bytes received in them; *coordinator-bytes-certificate*: bytes that the coordinator sends in them; *cpu-party-certificate*: their work at the busiest party; *cpu-coordinator-certificate*: their work at the coordinator; *wall-certificate*: their path.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh moulin-majority-full 3-of-5 7-of-10 17-of-25` | measured, 8 | `e21bae0848f0` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh moulin-majority` | measured, 8 | `9833bc183a42` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh moulin-majority group=cheaters form=plain` | measured, 8 | `9833bc183a42` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh moulin-majority-full 67-of-100` | measured, 8 | `e21bae0848f0` |

<a id="t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>

## t = 3, n = 5, f = 1, batch = 32, parallel = 1, variant = full, key = fips

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>accept | 0.531 | 0.438 | 0.625 | mean | 128 |
| <a id="bytes-certificate-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>bytes-certificate | 1.77 MB | 1.76 MB | 1.77 MB | mean | 4 |
| <a id="bytes-first-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>bytes-first | 14.9 MB | 14.9 MB | 14.9 MB | mean | 4 |
| <a id="bytes-keygen-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>bytes-keygen | 389 kB | 389 kB | 389 kB | mean | 4 |
| <a id="bytes-later-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>bytes-later | 791 kB | 672 kB | 960 kB | mean | 68 |
| <a id="bytes-offline-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>bytes-offline | 774 kB | 658 kB | 940 kB | mean | 68 |
| <a id="bytes-online-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>bytes-online | 16.7 kB | 14.5 kB | 19.6 kB | mean | 68 |
| <a id="bytes-reshare-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>bytes-reshare | 59 kB | 59 kB | 59 kB | mean | 4 |
| <a id="coordinator-bytes-certificate-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-certificate | 5.23 MB | 5.23 MB | 5.23 MB | mean | 4 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-keygen | 1.96 MB | 1.96 MB | 1.96 MB | mean | 4 |
| <a id="coordinator-bytes-later-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-later | 2.32 MB | 1.97 MB | 2.82 MB | mean | 68 |
| <a id="coordinator-bytes-offline-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-offline | 2.26 MB | 1.92 MB | 2.74 MB | mean | 68 |
| <a id="coordinator-bytes-online-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-online | 64.3 kB | 53.4 kB | 78.7 kB | mean | 68 |
| <a id="coordinator-bytes-reshare-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-reshare | 351 kB | 351 kB | 351 kB | mean | 4 |
| <a id="cpu-coordinator-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator | 44.9 ms | 39 ms | 51 ms | median | 68 |
| <a id="cpu-coordinator-certificate-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-certificate | 94.7 ms | 94.3 ms | 94.8 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-keygen | 13.7 ms | 13.4 ms | 14.2 ms | median | 4 |
| <a id="cpu-coordinator-offline-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-offline | 38.1 ms | 33.6 ms | 42.8 ms | median | 68 |
| <a id="cpu-coordinator-online-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-online | 6.74 ms | 5.36 ms | 8.09 ms | median | 68 |
| <a id="cpu-coordinator-reshare-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-reshare | 1.53 ms | 1.53 ms | 1.54 ms | median | 4 |
| <a id="cpu-party-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-party | 112 ms | 97.9 ms | 127 ms | median | 68 |
| <a id="cpu-party-certificate-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-party-certificate | 216 ms | 214 ms | 220 ms | median | 4 |
| <a id="cpu-party-keygen-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-party-keygen | 38 ms | 37.7 ms | 38.7 ms | median | 4 |
| <a id="cpu-party-mean-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean | 111 ms | 97.3 ms | 126 ms | median | 68 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-keygen | 28.4 ms | 28.3 ms | 28.8 ms | median | 4 |
| <a id="cpu-party-mean-offline-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-offline | 104 ms | 90.4 ms | 117 ms | median | 68 |
| <a id="cpu-party-mean-online-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-online | 7.81 ms | 6.91 ms | 8.71 ms | median | 68 |
| <a id="cpu-party-mean-reshare-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-reshare | 6.24 ms | 6.23 ms | 6.24 ms | median | 4 |
| <a id="cpu-party-offline-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-party-offline | 104 ms | 91 ms | 119 ms | median | 68 |
| <a id="cpu-party-online-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-party-online | 7.89 ms | 6.95 ms | 8.82 ms | median | 68 |
| <a id="cpu-party-reshare-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>cpu-party-reshare | 6.59 ms | 6.58 ms | 6.59 ms | median | 4 |
| <a id="in-bytes-certificate-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>in-bytes-certificate | 1.74 MB | 1.74 MB | 1.74 MB | mean | 4 |
| <a id="in-bytes-keygen-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>in-bytes-keygen | 446 kB | 446 kB | 446 kB | mean | 4 |
| <a id="in-bytes-later-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>in-bytes-later | 773 kB | 657 kB | 939 kB | mean | 68 |
| <a id="in-bytes-offline-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>in-bytes-offline | 752 kB | 639 kB | 913 kB | mean | 68 |
| <a id="in-bytes-online-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>in-bytes-online | 21.4 kB | 17.8 kB | 26.2 kB | mean | 68 |
| <a id="in-bytes-reshare-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>in-bytes-reshare | 64.6 kB | 64.6 kB | 64.6 kB | mean | 4 |
| <a id="rounds-certificate-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>rounds-certificate | 26 | 26 | 26 | mean | 4 |
| <a id="rounds-keygen-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>rounds-keygen | 28 | 28 | 28 | mean | 4 |
| <a id="rounds-offline-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>rounds-offline | 19 | 19 | 19 | mean | 4 |
| <a id="rounds-online-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>rounds-online | 10.3 | 8.75 | 12.4 | mean | 68 |
| <a id="rounds-online-p90-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>rounds-online-p90 | 17.5 | 6 | 31 | p90 | 68 |
| <a id="rounds-reshare-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 4 |
| <a id="store-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>store | 1.03 MB | 1.03 MB | 1.03 MB | mean | 4 |
| <a id="wall-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>wall | 158 ms | 138 ms | 179 ms | median | 68 |
| <a id="wall-certificate-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>wall-certificate | 312 ms | 310 ms | 315 ms | median | 4 |
| <a id="wall-first-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>wall-first | 2.72 s | 2.7 s | 2.74 s | median | 4 |
| <a id="wall-keygen-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>wall-keygen | 52.4 ms | 51.9 ms | 53.4 ms | median | 4 |
| <a id="wall-offline-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>wall-offline | 143 ms | 126 ms | 162 ms | median | 68 |
| <a id="wall-online-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>wall-online | 14.8 ms | 12.4 ms | 17.1 ms | median | 68 |
| <a id="wall-online-p90-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>wall-online-p90 | 23 ms | 8.21 ms | 40.3 ms | p90 | 68 |
| <a id="wall-reshare-t3-n5-f1-batch32-parallel1-variant-full-key-fips"></a>wall-reshare | 9.61 ms | 9.58 ms | 9.64 ms | median | 4 |

<a id="t3-n5-f1-batch32-sealed1"></a>

## t = 3, n = 5, f = 1, batch = 32, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-batch32-sealed1"></a>accept | 0.646 | 0.625 | 0.656 | mean | 96 |
| <a id="bytes-first-t3-n5-f1-batch32-sealed1"></a>bytes-first | 13.2 MB | 13.2 MB | 13.2 MB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f1-batch32-sealed1"></a>bytes-keygen | 395 kB | 395 kB | 395 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f1-batch32-sealed1"></a>bytes-later | 651 kB | 641 kB | 673 kB | mean | 62 |
| <a id="bytes-offline-t3-n5-f1-batch32-sealed1"></a>bytes-offline | 637 kB | 627 kB | 658 kB | mean | 62 |
| <a id="bytes-online-t3-n5-f1-batch32-sealed1"></a>bytes-online | 14.3 kB | 14.3 kB | 14.5 kB | mean | 62 |
| <a id="bytes-reshare-t3-n5-f1-batch32-sealed1"></a>bytes-reshare | 61 kB | 61 kB | 61 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-batch32-sealed1"></a>coordinator-bytes-keygen | 2.02 MB | 2.02 MB | 2.02 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f1-batch32-sealed1"></a>coordinator-bytes-later | 1.91 MB | 1.88 MB | 1.97 MB | mean | 62 |
| <a id="coordinator-bytes-offline-t3-n5-f1-batch32-sealed1"></a>coordinator-bytes-offline | 1.86 MB | 1.83 MB | 1.92 MB | mean | 62 |
| <a id="coordinator-bytes-online-t3-n5-f1-batch32-sealed1"></a>coordinator-bytes-online | 52.9 kB | 52.6 kB | 53.5 kB | mean | 62 |
| <a id="coordinator-bytes-reshare-t3-n5-f1-batch32-sealed1"></a>coordinator-bytes-reshare | 379 kB | 379 kB | 379 kB | mean | 3 |
| <a id="cpu-coordinator-t3-n5-f1-batch32-sealed1"></a>cpu-coordinator | 45.2 ms | 44.9 ms | 46 ms | median | 62 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-batch32-sealed1"></a>cpu-coordinator-keygen | 16 ms | 15.8 ms | 17.6 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f1-batch32-sealed1"></a>cpu-coordinator-offline | 40.4 ms | 40.2 ms | 41.3 ms | median | 62 |
| <a id="cpu-coordinator-online-t3-n5-f1-batch32-sealed1"></a>cpu-coordinator-online | 4.65 ms | 4.65 ms | 4.69 ms | median | 62 |
| <a id="cpu-coordinator-reshare-t3-n5-f1-batch32-sealed1"></a>cpu-coordinator-reshare | 2.38 ms | 2.38 ms | 2.4 ms | median | 3 |
| <a id="cpu-party-t3-n5-f1-batch32-sealed1"></a>cpu-party | 78.7 ms | 78 ms | 80.1 ms | median | 62 |
| <a id="cpu-party-keygen-t3-n5-f1-batch32-sealed1"></a>cpu-party-keygen | 40.4 ms | 40.1 ms | 41 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f1-batch32-sealed1"></a>cpu-party-mean | 77 ms | 76.5 ms | 78.3 ms | median | 62 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-batch32-sealed1"></a>cpu-party-mean-keygen | 28.6 ms | 28.5 ms | 29 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f1-batch32-sealed1"></a>cpu-party-mean-offline | 72.8 ms | 72.3 ms | 74.1 ms | median | 62 |
| <a id="cpu-party-mean-online-t3-n5-f1-batch32-sealed1"></a>cpu-party-mean-online | 4.21 ms | 4.15 ms | 4.23 ms | median | 62 |
| <a id="cpu-party-mean-reshare-t3-n5-f1-batch32-sealed1"></a>cpu-party-mean-reshare | 4.63 ms | 4.63 ms | 4.63 ms | median | 3 |
| <a id="cpu-party-offline-t3-n5-f1-batch32-sealed1"></a>cpu-party-offline | 74.2 ms | 73.7 ms | 75.7 ms | median | 62 |
| <a id="cpu-party-online-t3-n5-f1-batch32-sealed1"></a>cpu-party-online | 4.23 ms | 4.18 ms | 4.38 ms | median | 62 |
| <a id="cpu-party-reshare-t3-n5-f1-batch32-sealed1"></a>cpu-party-reshare | 5.11 ms | 5.11 ms | 5.13 ms | median | 3 |
| <a id="in-bytes-keygen-t3-n5-f1-batch32-sealed1"></a>in-bytes-keygen | 457 kB | 457 kB | 457 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f1-batch32-sealed1"></a>in-bytes-later | 636 kB | 627 kB | 657 kB | mean | 62 |
| <a id="in-bytes-offline-t3-n5-f1-batch32-sealed1"></a>in-bytes-offline | 619 kB | 609 kB | 639 kB | mean | 62 |
| <a id="in-bytes-online-t3-n5-f1-batch32-sealed1"></a>in-bytes-online | 17.6 kB | 17.5 kB | 17.8 kB | mean | 62 |
| <a id="in-bytes-reshare-t3-n5-f1-batch32-sealed1"></a>in-bytes-reshare | 68.4 kB | 68.4 kB | 68.4 kB | mean | 3 |
| <a id="rounds-keygen-t3-n5-f1-batch32-sealed1"></a>rounds-keygen | 28 | 28 | 28 | mean | 3 |
| <a id="rounds-offline-t3-n5-f1-batch32-sealed1"></a>rounds-offline | 19 | 19 | 19 | mean | 3 |
| <a id="rounds-online-t3-n5-f1-batch32-sealed1"></a>rounds-online | 8.66 | 8.62 | 8.75 | mean | 62 |
| <a id="rounds-online-p90-t3-n5-f1-batch32-sealed1"></a>rounds-online-p90 | 11 | 6 | 21 | p90 | 62 |
| <a id="rounds-reshare-t3-n5-f1-batch32-sealed1"></a>rounds-reshare | 7 | 7 | 7 | mean | 3 |
| <a id="store-t3-n5-f1-batch32-sealed1"></a>store | 1.01 MB | 1.01 MB | 1.01 MB | mean | 3 |
| <a id="verify-bytes-t3-n5-f1-batch32-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f1-batch32-sealed1"></a>verify-time | 200 µs | 199 µs | 200 µs | median | 992 |
| <a id="void-t3-n5-f1-batch32-sealed1"></a>void | 0.0104 | 0 | 0.0312 | mean | 96 |
| <a id="wall-t3-n5-f1-batch32-sealed1"></a>wall | 124 ms | 124 ms | 126 ms | median | 62 |
| <a id="wall-first-t3-n5-f1-batch32-sealed1"></a>wall-first | 2.42 s | 2.41 s | 2.42 s | median | 3 |
| <a id="wall-keygen-t3-n5-f1-batch32-sealed1"></a>wall-keygen | 56.9 ms | 56.3 ms | 59.1 ms | median | 3 |
| <a id="wall-offline-t3-n5-f1-batch32-sealed1"></a>wall-offline | 115 ms | 115 ms | 118 ms | median | 62 |
| <a id="wall-online-t3-n5-f1-batch32-sealed1"></a>wall-online | 8.95 ms | 8.92 ms | 9.1 ms | median | 62 |
| <a id="wall-online-p90-t3-n5-f1-batch32-sealed1"></a>wall-online-p90 | 11.7 ms | 6.06 ms | 22.5 ms | p90 | 62 |
| <a id="wall-reshare-t3-n5-f1-batch32-sealed1"></a>wall-reshare | 7.81 ms | 7.81 ms | 7.84 ms | median | 3 |

<a id="t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>

## t = 3, n = 5, f = 1, batch = 4, parallel = 4, variant = full, key = fips

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>accept | 0.562 | 0.312 | 0.75 | mean | 64 |
| <a id="bytes-certificate-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>bytes-certificate | 1.77 MB | 1.76 MB | 1.77 MB | mean | 4 |
| <a id="bytes-first-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>bytes-first | 3.53 MB | 3.52 MB | 3.54 MB | mean | 4 |
| <a id="bytes-keygen-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>bytes-keygen | 389 kB | 389 kB | 389 kB | mean | 4 |
| <a id="bytes-later-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>bytes-later | 1.76 MB | 1.76 MB | 1.76 MB | mean | 16 |
| <a id="bytes-offline-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>bytes-offline | 1.73 MB | 1.73 MB | 1.73 MB | mean | 16 |
| <a id="bytes-online-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>bytes-online | 35.1 kB | 31.5 kB | 37.9 kB | mean | 16 |
| <a id="bytes-reshare-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>bytes-reshare | 59 kB | 59 kB | 59 kB | mean | 4 |
| <a id="coordinator-bytes-certificate-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-certificate | 5.23 MB | 5.23 MB | 5.23 MB | mean | 4 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-keygen | 1.96 MB | 1.96 MB | 1.96 MB | mean | 4 |
| <a id="coordinator-bytes-later-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-later | 5.22 MB | 5.22 MB | 5.22 MB | mean | 16 |
| <a id="coordinator-bytes-offline-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-offline | 5.08 MB | 5.08 MB | 5.08 MB | mean | 16 |
| <a id="coordinator-bytes-online-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-online | 134 kB | 134 kB | 134 kB | mean | 16 |
| <a id="coordinator-bytes-reshare-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-reshare | 351 kB | 351 kB | 351 kB | mean | 4 |
| <a id="cpu-coordinator-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator | 93.3 ms | 93.2 ms | 93.5 ms | median | 16 |
| <a id="cpu-coordinator-certificate-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-certificate | 93.6 ms | 93 ms | 93.7 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-keygen | 12.6 ms | 12.6 ms | 12.7 ms | median | 4 |
| <a id="cpu-coordinator-offline-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-offline | 81.2 ms | 80.9 ms | 81.5 ms | median | 16 |
| <a id="cpu-coordinator-online-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-online | 12.3 ms | 12.1 ms | 12.4 ms | median | 16 |
| <a id="cpu-coordinator-reshare-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-reshare | 1.5 ms | 1.47 ms | 1.53 ms | median | 4 |
| <a id="cpu-party-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-party | 210 ms | 210 ms | 211 ms | median | 16 |
| <a id="cpu-party-certificate-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-party-certificate | 213 ms | 212 ms | 214 ms | median | 4 |
| <a id="cpu-party-keygen-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-party-keygen | 37 ms | 36.8 ms | 37.2 ms | median | 4 |
| <a id="cpu-party-mean-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean | 210 ms | 209 ms | 210 ms | median | 16 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-keygen | 28 ms | 27.9 ms | 28 ms | median | 4 |
| <a id="cpu-party-mean-offline-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-offline | 196 ms | 195 ms | 196 ms | median | 16 |
| <a id="cpu-party-mean-online-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-online | 13.6 ms | 13.5 ms | 13.9 ms | median | 16 |
| <a id="cpu-party-mean-reshare-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-reshare | 6.22 ms | 6.21 ms | 6.25 ms | median | 4 |
| <a id="cpu-party-offline-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-party-offline | 197 ms | 196 ms | 197 ms | median | 16 |
| <a id="cpu-party-online-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-party-online | 13.6 ms | 13.5 ms | 14.5 ms | median | 16 |
| <a id="cpu-party-reshare-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>cpu-party-reshare | 6.54 ms | 6.53 ms | 6.58 ms | median | 4 |
| <a id="in-bytes-certificate-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>in-bytes-certificate | 1.74 MB | 1.74 MB | 1.74 MB | mean | 4 |
| <a id="in-bytes-keygen-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>in-bytes-keygen | 446 kB | 446 kB | 446 kB | mean | 4 |
| <a id="in-bytes-later-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>in-bytes-later | 1.74 MB | 1.74 MB | 1.74 MB | mean | 16 |
| <a id="in-bytes-offline-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>in-bytes-offline | 1.69 MB | 1.69 MB | 1.69 MB | mean | 16 |
| <a id="in-bytes-online-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>in-bytes-online | 44.7 kB | 44.7 kB | 44.7 kB | mean | 16 |
| <a id="in-bytes-reshare-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>in-bytes-reshare | 64.6 kB | 64.6 kB | 64.6 kB | mean | 4 |
| <a id="rounds-certificate-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>rounds-certificate | 26 | 26 | 26 | mean | 4 |
| <a id="rounds-keygen-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>rounds-keygen | 28 | 28 | 28 | mean | 4 |
| <a id="rounds-offline-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>rounds-offline | 19 | 19 | 19 | mean | 16 |
| <a id="rounds-online-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>rounds-online | 6 | 6 | 6 | mean | 16 |
| <a id="rounds-reshare-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 4 |
| <a id="store-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>store | 185 kB | 185 kB | 185 kB | mean | 4 |
| <a id="wall-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>wall | 307 ms | 305 ms | 308 ms | median | 16 |
| <a id="wall-certificate-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>wall-certificate | 309 ms | 307 ms | 311 ms | median | 4 |
| <a id="wall-first-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>wall-first | 615 ms | 612 ms | 617 ms | median | 4 |
| <a id="wall-keygen-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>wall-keygen | 50.3 ms | 50.1 ms | 50.4 ms | median | 4 |
| <a id="wall-offline-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>wall-offline | 280 ms | 279 ms | 281 ms | median | 16 |
| <a id="wall-online-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>wall-online | 26 ms | 25.7 ms | 26.9 ms | median | 16 |
| <a id="wall-reshare-t3-n5-f1-batch4-parallel4-variant-full-key-fips"></a>wall-reshare | 9.54 ms | 9.46 ms | 9.62 ms | median | 4 |

<a id="t3-n5-f1-batch4-sealed1"></a>

## t = 3, n = 5, f = 1, batch = 4, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-batch4-sealed1"></a>accept | 0.667 | 0.5 | 1 | mean | 12 |
| <a id="bytes-first-t3-n5-f1-batch4-sealed1"></a>bytes-first | 1.74 MB | 1.74 MB | 1.75 MB | mean | 3 |
| <a id="bytes-later-t3-n5-f1-batch4-sealed1"></a>bytes-later | 662 kB | 443 kB | 882 kB | mean | 8 |
| <a id="bytes-offline-t3-n5-f1-batch4-sealed1"></a>bytes-offline | 648 kB | 432 kB | 864 kB | mean | 8 |
| <a id="bytes-online-t3-n5-f1-batch4-sealed1"></a>bytes-online | 14.1 kB | 10.6 kB | 17.6 kB | mean | 8 |
| <a id="coordinator-bytes-later-t3-n5-f1-batch4-sealed1"></a>coordinator-bytes-later | 1.96 MB | 1.31 MB | 2.62 MB | mean | 8 |
| <a id="coordinator-bytes-offline-t3-n5-f1-batch4-sealed1"></a>coordinator-bytes-offline | 1.91 MB | 1.27 MB | 2.55 MB | mean | 8 |
| <a id="coordinator-bytes-online-t3-n5-f1-batch4-sealed1"></a>coordinator-bytes-online | 51.7 kB | 34.5 kB | 69 kB | mean | 8 |
| <a id="cpu-coordinator-t3-n5-f1-batch4-sealed1"></a>cpu-coordinator | 58.5 ms | 44.2 ms | 59.1 ms | median | 8 |
| <a id="cpu-coordinator-offline-t3-n5-f1-batch4-sealed1"></a>cpu-coordinator-offline | 52.7 ms | 39.8 ms | 53.3 ms | median | 8 |
| <a id="cpu-coordinator-online-t3-n5-f1-batch4-sealed1"></a>cpu-coordinator-online | 5.81 ms | 4.46 ms | 5.85 ms | median | 8 |
| <a id="cpu-party-t3-n5-f1-batch4-sealed1"></a>cpu-party | 102 ms | 79.7 ms | 105 ms | median | 8 |
| <a id="cpu-party-mean-t3-n5-f1-batch4-sealed1"></a>cpu-party-mean | 99.6 ms | 76.2 ms | 101 ms | median | 8 |
| <a id="cpu-party-mean-offline-t3-n5-f1-batch4-sealed1"></a>cpu-party-mean-offline | 94.3 ms | 72.2 ms | 95.5 ms | median | 8 |
| <a id="cpu-party-mean-online-t3-n5-f1-batch4-sealed1"></a>cpu-party-mean-online | 5.35 ms | 4.02 ms | 5.35 ms | median | 8 |
| <a id="cpu-party-offline-t3-n5-f1-batch4-sealed1"></a>cpu-party-offline | 96.6 ms | 75.7 ms | 99.3 ms | median | 8 |
| <a id="cpu-party-online-t3-n5-f1-batch4-sealed1"></a>cpu-party-online | 5.37 ms | 4.03 ms | 5.37 ms | median | 8 |
| <a id="in-bytes-later-t3-n5-f1-batch4-sealed1"></a>in-bytes-later | 654 kB | 436 kB | 872 kB | mean | 8 |
| <a id="in-bytes-offline-t3-n5-f1-batch4-sealed1"></a>in-bytes-offline | 637 kB | 425 kB | 849 kB | mean | 8 |
| <a id="in-bytes-online-t3-n5-f1-batch4-sealed1"></a>in-bytes-online | 17.2 kB | 11.5 kB | 23 kB | mean | 8 |
| <a id="rounds-offline-t3-n5-f1-batch4-sealed1"></a>rounds-offline | 19 | 19 | 19 | mean | 3 |
| <a id="rounds-online-t3-n5-f1-batch4-sealed1"></a>rounds-online | 8.5 | 6 | 11 | mean | 8 |
| <a id="store-t3-n5-f1-batch4-sealed1"></a>store | 169 kB | 169 kB | 169 kB | mean | 3 |
| <a id="verify-bytes-t3-n5-f1-batch4-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f1-batch4-sealed1"></a>verify-time | 200 µs | 200 µs | 200 µs | median | 992 |
| <a id="void-t3-n5-f1-batch4-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t3-n5-f1-batch4-sealed1"></a>wall | 165 ms | 127 ms | 167 ms | median | 8 |
| <a id="wall-first-t3-n5-f1-batch4-sealed1"></a>wall-first | 329 ms | 321 ms | 334 ms | median | 3 |
| <a id="wall-offline-t3-n5-f1-batch4-sealed1"></a>wall-offline | 153 ms | 118 ms | 156 ms | median | 8 |
| <a id="wall-online-t3-n5-f1-batch4-sealed1"></a>wall-online | 11.2 ms | 8.54 ms | 11.3 ms | median | 8 |

<a id="t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>

## t = 7, n = 10, f = 3, batch = 32, parallel = 1, variant = full, key = fips

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>accept | 0.602 | 0.594 | 0.625 | mean | 128 |
| <a id="bytes-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-certificate | 2.65 MB | 2.65 MB | 2.65 MB | mean | 4 |
| <a id="bytes-first-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-first | 22.6 MB | 22.6 MB | 22.6 MB | mean | 4 |
| <a id="bytes-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-keygen | 532 kB | 532 kB | 532 kB | mean | 4 |
| <a id="bytes-later-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-later | 1.05 MB | 1.01 MB | 1.07 MB | mean | 77 |
| <a id="bytes-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-offline | 1.04 MB | 999 kB | 1.05 MB | mean | 77 |
| <a id="bytes-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-online | 14.6 kB | 14.1 kB | 14.8 kB | mean | 77 |
| <a id="bytes-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>bytes-reshare | 67.8 kB | 67.8 kB | 67.8 kB | mean | 4 |
| <a id="coordinator-bytes-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-certificate | 18.6 MB | 18.6 MB | 18.6 MB | mean | 4 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-keygen | 5.08 MB | 5.08 MB | 5.08 MB | mean | 4 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-later | 7.31 MB | 7.04 MB | 7.41 MB | mean | 77 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-offline | 7.13 MB | 6.86 MB | 7.23 MB | mean | 77 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-online | 180 kB | 173 kB | 183 kB | mean | 77 |
| <a id="coordinator-bytes-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-reshare | 1.01 MB | 1.01 MB | 1.01 MB | mean | 4 |
| <a id="cpu-coordinator-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator | 65.8 ms | 64.4 ms | 66.7 ms | median | 77 |
| <a id="cpu-coordinator-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-certificate | 160 ms | 159 ms | 161 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-keygen | 17.5 ms | 17.4 ms | 17.6 ms | median | 4 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-offline | 59.5 ms | 58.2 ms | 60.4 ms | median | 77 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-online | 6.26 ms | 6.19 ms | 6.27 ms | median | 77 |
| <a id="cpu-coordinator-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-reshare | 2.2 ms | 2.19 ms | 2.21 ms | median | 4 |
| <a id="cpu-party-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party | 106 ms | 105 ms | 107 ms | median | 77 |
| <a id="cpu-party-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-certificate | 228 ms | 227 ms | 230 ms | median | 4 |
| <a id="cpu-party-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-keygen | 42.1 ms | 41.7 ms | 42.5 ms | median | 4 |
| <a id="cpu-party-mean-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean | 105 ms | 103 ms | 105 ms | median | 77 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-keygen | 34.4 ms | 34.2 ms | 34.5 ms | median | 4 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-offline | 97.3 ms | 95.7 ms | 97.7 ms | median | 77 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-online | 7.4 ms | 7.32 ms | 7.42 ms | median | 77 |
| <a id="cpu-party-mean-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-reshare | 9.16 ms | 9.15 ms | 9.17 ms | median | 4 |
| <a id="cpu-party-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-offline | 98.8 ms | 97.5 ms | 99.1 ms | median | 77 |
| <a id="cpu-party-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-online | 7.47 ms | 7.4 ms | 7.5 ms | median | 77 |
| <a id="cpu-party-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>cpu-party-reshare | 10 ms | 10 ms | 10.1 ms | median | 4 |
| <a id="in-bytes-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>in-bytes-certificate | 2.66 MB | 2.66 MB | 2.66 MB | mean | 4 |
| <a id="in-bytes-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>in-bytes-keygen | 522 kB | 522 kB | 522 kB | mean | 4 |
| <a id="in-bytes-later-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>in-bytes-later | 1.04 MB | 1.01 MB | 1.06 MB | mean | 77 |
| <a id="in-bytes-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>in-bytes-offline | 1.02 MB | 981 kB | 1.03 MB | mean | 77 |
| <a id="in-bytes-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>in-bytes-online | 25.7 kB | 24.8 kB | 26.1 kB | mean | 77 |
| <a id="in-bytes-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>in-bytes-reshare | 82.5 kB | 82.5 kB | 82.5 kB | mean | 4 |
| <a id="rounds-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>rounds-certificate | 26 | 26 | 26 | mean | 4 |
| <a id="rounds-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>rounds-keygen | 28 | 28 | 28 | mean | 4 |
| <a id="rounds-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>rounds-offline | 19 | 19 | 19 | mean | 4 |
| <a id="rounds-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>rounds-online | 9.34 | 9 | 9.47 | mean | 77 |
| <a id="rounds-online-p90-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>rounds-online-p90 | 16 | 6 | 22 | p90 | 77 |
| <a id="rounds-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 4 |
| <a id="store-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>store | 1.04 MB | 1.04 MB | 1.04 MB | mean | 4 |
| <a id="wall-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall | 173 ms | 170 ms | 175 ms | median | 77 |
| <a id="wall-certificate-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-certificate | 391 ms | 390 ms | 392 ms | median | 4 |
| <a id="wall-first-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-first | 3.44 s | 3.42 s | 3.46 s | median | 4 |
| <a id="wall-keygen-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-keygen | 60.8 ms | 60.3 ms | 61.4 ms | median | 4 |
| <a id="wall-offline-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-offline | 159 ms | 156 ms | 161 ms | median | 77 |
| <a id="wall-online-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-online | 13.9 ms | 13.7 ms | 13.9 ms | median | 77 |
| <a id="wall-online-p90-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-online-p90 | 23 ms | 9.12 ms | 30.7 ms | p90 | 77 |
| <a id="wall-reshare-t7-n10-f3-batch32-parallel1-variant-full-key-fips"></a>wall-reshare | 13.7 ms | 13.7 ms | 13.8 ms | median | 4 |

<a id="t7-n10-f3-batch32-sealed1"></a>

## t = 7, n = 10, f = 3, batch = 32, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch32-sealed1"></a>accept | 0.562 | 0.531 | 0.625 | mean | 96 |
| <a id="bytes-first-t7-n10-f3-batch32-sealed1"></a>bytes-first | 20 MB | 20 MB | 20 MB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f3-batch32-sealed1"></a>bytes-keygen | 544 kB | 544 kB | 544 kB | mean | 3 |
| <a id="bytes-later-t7-n10-f3-batch32-sealed1"></a>bytes-later | 1.13 MB | 1.01 MB | 1.19 MB | mean | 54 |
| <a id="bytes-offline-t7-n10-f3-batch32-sealed1"></a>bytes-offline | 1.11 MB | 999 kB | 1.18 MB | mean | 54 |
| <a id="bytes-online-t7-n10-f3-batch32-sealed1"></a>bytes-online | 15.3 kB | 14.1 kB | 16.1 kB | mean | 54 |
| <a id="bytes-reshare-t7-n10-f3-batch32-sealed1"></a>bytes-reshare | 72 kB | 72 kB | 72 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-batch32-sealed1"></a>coordinator-bytes-keygen | 5.28 MB | 5.28 MB | 5.28 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch32-sealed1"></a>coordinator-bytes-later | 7.82 MB | 7.04 MB | 8.28 MB | mean | 54 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch32-sealed1"></a>coordinator-bytes-offline | 7.63 MB | 6.87 MB | 8.08 MB | mean | 54 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch32-sealed1"></a>coordinator-bytes-online | 193 kB | 174 kB | 204 kB | mean | 54 |
| <a id="coordinator-bytes-reshare-t7-n10-f3-batch32-sealed1"></a>coordinator-bytes-reshare | 1.13 MB | 1.13 MB | 1.13 MB | mean | 3 |
| <a id="cpu-coordinator-t7-n10-f3-batch32-sealed1"></a>cpu-coordinator | 103 ms | 94.1 ms | 106 ms | median | 54 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-batch32-sealed1"></a>cpu-coordinator-keygen | 28.1 ms | 27.9 ms | 28.5 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch32-sealed1"></a>cpu-coordinator-offline | 96.3 ms | 88.2 ms | 99.2 ms | median | 54 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch32-sealed1"></a>cpu-coordinator-online | 6.39 ms | 5.95 ms | 6.42 ms | median | 54 |
| <a id="cpu-coordinator-reshare-t7-n10-f3-batch32-sealed1"></a>cpu-coordinator-reshare | 4.63 ms | 4.56 ms | 4.66 ms | median | 3 |
| <a id="cpu-party-t7-n10-f3-batch32-sealed1"></a>cpu-party | 106 ms | 98.4 ms | 107 ms | median | 54 |
| <a id="cpu-party-keygen-t7-n10-f3-batch32-sealed1"></a>cpu-party-keygen | 47 ms | 46.4 ms | 47.4 ms | median | 3 |
| <a id="cpu-party-mean-t7-n10-f3-batch32-sealed1"></a>cpu-party-mean | 103 ms | 95.5 ms | 104 ms | median | 54 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-batch32-sealed1"></a>cpu-party-mean-keygen | 36.3 ms | 36.1 ms | 36.4 ms | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch32-sealed1"></a>cpu-party-mean-offline | 97.7 ms | 90.6 ms | 98.8 ms | median | 54 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch32-sealed1"></a>cpu-party-mean-online | 5.35 ms | 4.97 ms | 5.4 ms | median | 54 |
| <a id="cpu-party-mean-reshare-t7-n10-f3-batch32-sealed1"></a>cpu-party-mean-reshare | 7.86 ms | 7.85 ms | 7.87 ms | median | 3 |
| <a id="cpu-party-offline-t7-n10-f3-batch32-sealed1"></a>cpu-party-offline | 100 ms | 93.4 ms | 102 ms | median | 54 |
| <a id="cpu-party-online-t7-n10-f3-batch32-sealed1"></a>cpu-party-online | 5.43 ms | 5.03 ms | 5.74 ms | median | 54 |
| <a id="cpu-party-reshare-t7-n10-f3-batch32-sealed1"></a>cpu-party-reshare | 9.18 ms | 9.11 ms | 9.24 ms | median | 3 |
| <a id="in-bytes-keygen-t7-n10-f3-batch32-sealed1"></a>in-bytes-keygen | 542 kB | 542 kB | 542 kB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f3-batch32-sealed1"></a>in-bytes-later | 1.12 MB | 1.01 MB | 1.18 MB | mean | 54 |
| <a id="in-bytes-offline-t7-n10-f3-batch32-sealed1"></a>in-bytes-offline | 1.09 MB | 981 kB | 1.15 MB | mean | 54 |
| <a id="in-bytes-online-t7-n10-f3-batch32-sealed1"></a>in-bytes-online | 27.6 kB | 24.8 kB | 29.2 kB | mean | 54 |
| <a id="in-bytes-reshare-t7-n10-f3-batch32-sealed1"></a>in-bytes-reshare | 90.4 kB | 90.4 kB | 90.4 kB | mean | 3 |
| <a id="rounds-keygen-t7-n10-f3-batch32-sealed1"></a>rounds-keygen | 28 | 28 | 28 | mean | 3 |
| <a id="rounds-offline-t7-n10-f3-batch32-sealed1"></a>rounds-offline | 19 | 19 | 19 | mean | 3 |
| <a id="rounds-online-t7-n10-f3-batch32-sealed1"></a>rounds-online | 9.91 | 9 | 10.5 | mean | 54 |
| <a id="rounds-online-p90-t7-n10-f3-batch32-sealed1"></a>rounds-online-p90 | 16 | 6 | 36 | p90 | 54 |
| <a id="rounds-reshare-t7-n10-f3-batch32-sealed1"></a>rounds-reshare | 7 | 7 | 7 | mean | 3 |
| <a id="store-t7-n10-f3-batch32-sealed1"></a>store | 1.02 MB | 1.02 MB | 1.02 MB | mean | 3 |
| <a id="verify-bytes-t7-n10-f3-batch32-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-batch32-sealed1"></a>verify-time | 200 µs | 199 µs | 200 µs | median | 992 |
| <a id="void-t7-n10-f3-batch32-sealed1"></a>void | 0 | 0 | 0 | mean | 96 |
| <a id="wall-t7-n10-f3-batch32-sealed1"></a>wall | 211 ms | 196 ms | 216 ms | median | 54 |
| <a id="wall-first-t7-n10-f3-batch32-sealed1"></a>wall-first | 3.41 s | 3.4 s | 3.48 s | median | 3 |
| <a id="wall-keygen-t7-n10-f3-batch32-sealed1"></a>wall-keygen | 76.7 ms | 75.3 ms | 76.9 ms | median | 3 |
| <a id="wall-offline-t7-n10-f3-batch32-sealed1"></a>wall-offline | 199 ms | 184 ms | 204 ms | median | 54 |
| <a id="wall-online-t7-n10-f3-batch32-sealed1"></a>wall-online | 11.9 ms | 11.2 ms | 12.3 ms | median | 54 |
| <a id="wall-online-p90-t7-n10-f3-batch32-sealed1"></a>wall-online-p90 | 18.7 ms | 6.71 ms | 54 ms | p90 | 54 |
| <a id="wall-reshare-t7-n10-f3-batch32-sealed1"></a>wall-reshare | 14.5 ms | 14.3 ms | 14.5 ms | median | 3 |

<a id="t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>

## t = 7, n = 10, f = 3, batch = 4, parallel = 4, variant = full, key = fips

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>accept | 0.578 | 0.375 | 0.75 | mean | 64 |
| <a id="bytes-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-certificate | 2.65 MB | 2.65 MB | 2.65 MB | mean | 4 |
| <a id="bytes-first-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-first | 5.3 MB | 5.29 MB | 5.3 MB | mean | 4 |
| <a id="bytes-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-keygen | 532 kB | 532 kB | 532 kB | mean | 4 |
| <a id="bytes-later-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-later | 2.64 MB | 2.64 MB | 2.65 MB | mean | 16 |
| <a id="bytes-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-offline | 2.61 MB | 2.61 MB | 2.61 MB | mean | 16 |
| <a id="bytes-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-online | 31.5 kB | 28.1 kB | 34.1 kB | mean | 16 |
| <a id="bytes-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>bytes-reshare | 67.8 kB | 67.8 kB | 67.8 kB | mean | 4 |
| <a id="coordinator-bytes-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-certificate | 18.6 MB | 18.6 MB | 18.6 MB | mean | 4 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-keygen | 5.08 MB | 5.08 MB | 5.08 MB | mean | 4 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-later | 18.6 MB | 18.6 MB | 18.6 MB | mean | 16 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-offline | 18.2 MB | 18.2 MB | 18.2 MB | mean | 16 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-online | 405 kB | 386 kB | 411 kB | mean | 16 |
| <a id="coordinator-bytes-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-reshare | 1.01 MB | 1.01 MB | 1.01 MB | mean | 4 |
| <a id="cpu-coordinator-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator | 159 ms | 159 ms | 159 ms | median | 16 |
| <a id="cpu-coordinator-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-certificate | 158 ms | 158 ms | 160 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-keygen | 17.5 ms | 17.4 ms | 17.5 ms | median | 4 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-offline | 145 ms | 145 ms | 146 ms | median | 16 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-online | 13.8 ms | 13.4 ms | 14 ms | median | 16 |
| <a id="cpu-coordinator-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-reshare | 2.16 ms | 2.14 ms | 2.18 ms | median | 4 |
| <a id="cpu-party-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party | 226 ms | 225 ms | 226 ms | median | 16 |
| <a id="cpu-party-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-certificate | 226 ms | 226 ms | 227 ms | median | 4 |
| <a id="cpu-party-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-keygen | 41.9 ms | 41.9 ms | 41.9 ms | median | 4 |
| <a id="cpu-party-mean-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean | 225 ms | 225 ms | 226 ms | median | 16 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-keygen | 34.2 ms | 34.2 ms | 34.3 ms | median | 4 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-offline | 212 ms | 211 ms | 212 ms | median | 16 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-online | 14 ms | 13.8 ms | 14.1 ms | median | 16 |
| <a id="cpu-party-mean-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-reshare | 9.16 ms | 9.16 ms | 9.16 ms | median | 4 |
| <a id="cpu-party-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-offline | 212 ms | 211 ms | 213 ms | median | 16 |
| <a id="cpu-party-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-online | 14.1 ms | 13.9 ms | 14.2 ms | median | 16 |
| <a id="cpu-party-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>cpu-party-reshare | 9.97 ms | 9.95 ms | 9.98 ms | median | 4 |
| <a id="in-bytes-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>in-bytes-certificate | 2.66 MB | 2.66 MB | 2.66 MB | mean | 4 |
| <a id="in-bytes-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>in-bytes-keygen | 522 kB | 522 kB | 522 kB | mean | 4 |
| <a id="in-bytes-later-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>in-bytes-later | 2.65 MB | 2.65 MB | 2.66 MB | mean | 16 |
| <a id="in-bytes-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>in-bytes-offline | 2.6 MB | 2.6 MB | 2.6 MB | mean | 16 |
| <a id="in-bytes-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>in-bytes-online | 57.9 kB | 55.2 kB | 58.8 kB | mean | 16 |
| <a id="in-bytes-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>in-bytes-reshare | 82.5 kB | 82.5 kB | 82.5 kB | mean | 4 |
| <a id="rounds-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>rounds-certificate | 26 | 26 | 26 | mean | 4 |
| <a id="rounds-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>rounds-keygen | 28 | 28 | 28 | mean | 4 |
| <a id="rounds-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>rounds-offline | 19 | 19 | 19 | mean | 16 |
| <a id="rounds-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>rounds-online | 6 | 6 | 6 | mean | 16 |
| <a id="rounds-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 4 |
| <a id="store-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>store | 201 kB | 201 kB | 201 kB | mean | 4 |
| <a id="wall-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall | 386 ms | 386 ms | 388 ms | median | 16 |
| <a id="wall-certificate-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall-certificate | 386 ms | 385 ms | 387 ms | median | 4 |
| <a id="wall-first-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall-first | 774 ms | 773 ms | 776 ms | median | 4 |
| <a id="wall-keygen-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall-keygen | 60.3 ms | 60.3 ms | 60.4 ms | median | 4 |
| <a id="wall-offline-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall-offline | 359 ms | 358 ms | 361 ms | median | 16 |
| <a id="wall-online-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall-online | 28 ms | 27.4 ms | 28.2 ms | median | 16 |
| <a id="wall-reshare-t7-n10-f3-batch4-parallel4-variant-full-key-fips"></a>wall-reshare | 13.7 ms | 13.7 ms | 13.7 ms | median | 4 |

<a id="t7-n10-f3-batch4-sealed1"></a>

## t = 7, n = 10, f = 3, batch = 4, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch4-sealed1"></a>accept | 0.5 | 0.5 | 0.5 | mean | 12 |
| <a id="bytes-first-t7-n10-f3-batch4-sealed1"></a>bytes-first | 2.63 MB | 2.63 MB | 2.64 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f3-batch4-sealed1"></a>bytes-later | 1.33 MB | 1.33 MB | 1.33 MB | mean | 6 |
| <a id="bytes-offline-t7-n10-f3-batch4-sealed1"></a>bytes-offline | 1.31 MB | 1.31 MB | 1.31 MB | mean | 6 |
| <a id="bytes-online-t7-n10-f3-batch4-sealed1"></a>bytes-online | 16.7 kB | 16.7 kB | 16.7 kB | mean | 6 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch4-sealed1"></a>coordinator-bytes-later | 9.34 MB | 9.34 MB | 9.34 MB | mean | 6 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch4-sealed1"></a>coordinator-bytes-offline | 9.12 MB | 9.12 MB | 9.12 MB | mean | 6 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch4-sealed1"></a>coordinator-bytes-online | 217 kB | 217 kB | 217 kB | mean | 6 |
| <a id="cpu-coordinator-t7-n10-f3-batch4-sealed1"></a>cpu-coordinator | 107 ms | 107 ms | 109 ms | median | 6 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch4-sealed1"></a>cpu-coordinator-offline | 100 ms | 100 ms | 102 ms | median | 6 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch4-sealed1"></a>cpu-coordinator-online | 6.72 ms | 6.7 ms | 6.73 ms | median | 6 |
| <a id="cpu-party-t7-n10-f3-batch4-sealed1"></a>cpu-party | 122 ms | 116 ms | 122 ms | median | 6 |
| <a id="cpu-party-mean-t7-n10-f3-batch4-sealed1"></a>cpu-party-mean | 110 ms | 109 ms | 111 ms | median | 6 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch4-sealed1"></a>cpu-party-mean-offline | 105 ms | 104 ms | 105 ms | median | 6 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch4-sealed1"></a>cpu-party-mean-online | 5.66 ms | 5.66 ms | 5.7 ms | median | 6 |
| <a id="cpu-party-offline-t7-n10-f3-batch4-sealed1"></a>cpu-party-offline | 116 ms | 111 ms | 117 ms | median | 6 |
| <a id="cpu-party-online-t7-n10-f3-batch4-sealed1"></a>cpu-party-online | 5.75 ms | 5.72 ms | 5.83 ms | median | 6 |
| <a id="in-bytes-later-t7-n10-f3-batch4-sealed1"></a>in-bytes-later | 1.33 MB | 1.33 MB | 1.33 MB | mean | 6 |
| <a id="in-bytes-offline-t7-n10-f3-batch4-sealed1"></a>in-bytes-offline | 1.3 MB | 1.3 MB | 1.3 MB | mean | 6 |
| <a id="in-bytes-online-t7-n10-f3-batch4-sealed1"></a>in-bytes-online | 31 kB | 31 kB | 31 kB | mean | 6 |
| <a id="rounds-offline-t7-n10-f3-batch4-sealed1"></a>rounds-offline | 19 | 19 | 19 | mean | 3 |
| <a id="rounds-online-t7-n10-f3-batch4-sealed1"></a>rounds-online | 11 | 11 | 11 | mean | 6 |
| <a id="store-t7-n10-f3-batch4-sealed1"></a>store | 177 kB | 177 kB | 177 kB | mean | 3 |
| <a id="verify-bytes-t7-n10-f3-batch4-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-batch4-sealed1"></a>verify-time | 200 µs | 199 µs | 200 µs | median | 992 |
| <a id="void-t7-n10-f3-batch4-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t7-n10-f3-batch4-sealed1"></a>wall | 234 ms | 227 ms | 235 ms | median | 6 |
| <a id="wall-first-t7-n10-f3-batch4-sealed1"></a>wall-first | 449 ms | 437 ms | 454 ms | median | 3 |
| <a id="wall-offline-t7-n10-f3-batch4-sealed1"></a>wall-offline | 221 ms | 214 ms | 222 ms | median | 6 |
| <a id="wall-online-t7-n10-f3-batch4-sealed1"></a>wall-online | 12.6 ms | 12.6 ms | 12.7 ms | median | 6 |

<a id="t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>

## t = 17, n = 25, f = 8, batch = 32, parallel = 1, variant = full, key = fips

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>accept | 0.594 | 0.562 | 0.625 | mean | 128 |
| <a id="bytes-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-certificate | 3.14 MB | 3.14 MB | 3.15 MB | mean | 4 |
| <a id="bytes-first-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-first | 26.9 MB | 26.9 MB | 26.9 MB | mean | 4 |
| <a id="bytes-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-keygen | 650 kB | 650 kB | 650 kB | mean | 4 |
| <a id="bytes-later-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-later | 1.27 MB | 1.2 MB | 1.34 MB | mean | 76 |
| <a id="bytes-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-offline | 1.25 MB | 1.19 MB | 1.32 MB | mean | 76 |
| <a id="bytes-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-online | 16.3 kB | 15.6 kB | 17 kB | mean | 76 |
| <a id="bytes-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>bytes-reshare | 99.1 kB | 99.1 kB | 99.1 kB | mean | 4 |
| <a id="coordinator-bytes-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-certificate | 53.9 MB | 53.7 MB | 54 MB | mean | 4 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-keygen | 15.2 MB | 15.2 MB | 15.2 MB | mean | 4 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-later | 21.5 MB | 20.4 MB | 22.7 MB | mean | 76 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-offline | 20.9 MB | 19.9 MB | 22.1 MB | mean | 76 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-online | 546 kB | 519 kB | 577 kB | mean | 76 |
| <a id="coordinator-bytes-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-reshare | 4.3 MB | 4.3 MB | 4.3 MB | mean | 4 |
| <a id="cpu-coordinator-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator | 132 ms | 130 ms | 134 ms | median | 76 |
| <a id="cpu-coordinator-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-certificate | 323 ms | 322 ms | 323 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-keygen | 32 ms | 31.9 ms | 32 ms | median | 4 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-offline | 123 ms | 122 ms | 125 ms | median | 76 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-online | 8.44 ms | 8.33 ms | 8.54 ms | median | 76 |
| <a id="cpu-coordinator-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-reshare | 4.74 ms | 4.72 ms | 4.76 ms | median | 4 |
| <a id="cpu-party-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party | 120 ms | 118 ms | 122 ms | median | 76 |
| <a id="cpu-party-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-certificate | 260 ms | 259 ms | 260 ms | median | 4 |
| <a id="cpu-party-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-keygen | 55.3 ms | 55 ms | 55.5 ms | median | 4 |
| <a id="cpu-party-mean-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean | 116 ms | 115 ms | 118 ms | median | 76 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-keygen | 44.9 ms | 44.9 ms | 45 ms | median | 4 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-offline | 108 ms | 106 ms | 109 ms | median | 76 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-online | 8.64 ms | 8.56 ms | 8.74 ms | median | 76 |
| <a id="cpu-party-mean-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-reshare | 17.8 ms | 17.8 ms | 17.8 ms | median | 4 |
| <a id="cpu-party-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-offline | 111 ms | 109 ms | 113 ms | median | 76 |
| <a id="cpu-party-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-online | 8.93 ms | 8.71 ms | 9.17 ms | median | 76 |
| <a id="cpu-party-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>cpu-party-reshare | 19.7 ms | 19.7 ms | 19.8 ms | median | 4 |
| <a id="in-bytes-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>in-bytes-certificate | 3.17 MB | 3.16 MB | 3.18 MB | mean | 4 |
| <a id="in-bytes-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 4 |
| <a id="in-bytes-later-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>in-bytes-later | 1.26 MB | 1.2 MB | 1.33 MB | mean | 76 |
| <a id="in-bytes-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>in-bytes-offline | 1.23 MB | 1.17 MB | 1.3 MB | mean | 76 |
| <a id="in-bytes-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>in-bytes-online | 32.1 kB | 30.5 kB | 33.9 kB | mean | 76 |
| <a id="in-bytes-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>in-bytes-reshare | 138 kB | 138 kB | 138 kB | mean | 4 |
| <a id="rounds-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>rounds-certificate | 26 | 26 | 26 | mean | 4 |
| <a id="rounds-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>rounds-keygen | 28 | 28 | 28 | mean | 4 |
| <a id="rounds-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>rounds-offline | 19 | 19 | 19 | mean | 4 |
| <a id="rounds-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>rounds-online | 9.42 | 9 | 9.89 | mean | 76 |
| <a id="rounds-online-p90-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>rounds-online-p90 | 16 | 6 | 21 | p90 | 76 |
| <a id="rounds-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 4 |
| <a id="store-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>store | 1.09 MB | 1.09 MB | 1.09 MB | mean | 4 |
| <a id="wall-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall | 254 ms | 250 ms | 258 ms | median | 76 |
| <a id="wall-certificate-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-certificate | 587 ms | 584 ms | 589 ms | median | 4 |
| <a id="wall-first-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-first | 5.1 s | 5.09 s | 5.1 s | median | 4 |
| <a id="wall-keygen-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-keygen | 89.4 ms | 88.9 ms | 89.7 ms | median | 4 |
| <a id="wall-offline-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-offline | 236 ms | 232 ms | 240 ms | median | 76 |
| <a id="wall-online-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-online | 17.9 ms | 17.3 ms | 18.2 ms | median | 76 |
| <a id="wall-online-p90-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-online-p90 | 28.7 ms | 11.7 ms | 37.5 ms | p90 | 76 |
| <a id="wall-reshare-t17-n25-f8-batch32-parallel1-variant-full-key-fips"></a>wall-reshare | 27.1 ms | 27 ms | 27.2 ms | median | 4 |

<a id="t17-n25-f8-batch32-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 32, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch32-sealed1"></a>accept | 0.573 | 0.531 | 0.656 | mean | 96 |
| <a id="bytes-first-t17-n25-f8-batch32-sealed1"></a>bytes-first | 23.8 MB | 23.8 MB | 23.8 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f8-batch32-sealed1"></a>bytes-keygen | 681 kB | 681 kB | 681 kB | mean | 3 |
| <a id="bytes-later-t17-n25-f8-batch32-sealed1"></a>bytes-later | 1.31 MB | 1.15 MB | 1.42 MB | mean | 55 |
| <a id="bytes-offline-t17-n25-f8-batch32-sealed1"></a>bytes-offline | 1.3 MB | 1.13 MB | 1.4 MB | mean | 55 |
| <a id="bytes-online-t17-n25-f8-batch32-sealed1"></a>bytes-online | 16.8 kB | 15.1 kB | 18 kB | mean | 55 |
| <a id="bytes-reshare-t17-n25-f8-batch32-sealed1"></a>bytes-reshare | 110 kB | 110 kB | 110 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch32-sealed1"></a>coordinator-bytes-keygen | 16.4 MB | 16.4 MB | 16.4 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch32-sealed1"></a>coordinator-bytes-later | 22.3 MB | 19.5 MB | 24 MB | mean | 55 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch32-sealed1"></a>coordinator-bytes-offline | 21.7 MB | 19 MB | 23.4 MB | mean | 55 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch32-sealed1"></a>coordinator-bytes-online | 567 kB | 495 kB | 611 kB | mean | 55 |
| <a id="coordinator-bytes-reshare-t17-n25-f8-batch32-sealed1"></a>coordinator-bytes-reshare | 5.01 MB | 5.01 MB | 5.01 MB | mean | 3 |
| <a id="cpu-coordinator-t17-n25-f8-batch32-sealed1"></a>cpu-coordinator | 227 ms | 207 ms | 230 ms | median | 55 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch32-sealed1"></a>cpu-coordinator-keygen | 66.3 ms | 65.9 ms | 66.6 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch32-sealed1"></a>cpu-coordinator-offline | 217 ms | 199 ms | 221 ms | median | 55 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch32-sealed1"></a>cpu-coordinator-online | 9.06 ms | 8.25 ms | 9.06 ms | median | 55 |
| <a id="cpu-coordinator-reshare-t17-n25-f8-batch32-sealed1"></a>cpu-coordinator-reshare | 14.8 ms | 14.5 ms | 75 ms | median | 3 |
| <a id="cpu-party-t17-n25-f8-batch32-sealed1"></a>cpu-party | 129 ms | 114 ms | 130 ms | median | 55 |
| <a id="cpu-party-keygen-t17-n25-f8-batch32-sealed1"></a>cpu-party-keygen | 60.6 ms | 60.6 ms | 60.8 ms | median | 3 |
| <a id="cpu-party-mean-t17-n25-f8-batch32-sealed1"></a>cpu-party-mean | 118 ms | 107 ms | 118 ms | median | 55 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch32-sealed1"></a>cpu-party-mean-keygen | 47.9 ms | 47.8 ms | 47.9 ms | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch32-sealed1"></a>cpu-party-mean-offline | 112 ms | 101 ms | 112 ms | median | 55 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch32-sealed1"></a>cpu-party-mean-online | 6.08 ms | 5.5 ms | 6.08 ms | median | 55 |
| <a id="cpu-party-mean-reshare-t17-n25-f8-batch32-sealed1"></a>cpu-party-mean-reshare | 17.1 ms | 17.1 ms | 17.1 ms | median | 3 |
| <a id="cpu-party-offline-t17-n25-f8-batch32-sealed1"></a>cpu-party-offline | 123 ms | 108 ms | 124 ms | median | 55 |
| <a id="cpu-party-online-t17-n25-f8-batch32-sealed1"></a>cpu-party-online | 6.31 ms | 5.71 ms | 6.36 ms | median | 55 |
| <a id="cpu-party-reshare-t17-n25-f8-batch32-sealed1"></a>cpu-party-reshare | 19.9 ms | 19.8 ms | 20 ms | median | 3 |
| <a id="in-bytes-keygen-t17-n25-f8-batch32-sealed1"></a>in-bytes-keygen | 695 kB | 695 kB | 695 kB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f8-batch32-sealed1"></a>in-bytes-later | 1.31 MB | 1.15 MB | 1.41 MB | mean | 55 |
| <a id="in-bytes-offline-t17-n25-f8-batch32-sealed1"></a>in-bytes-offline | 1.28 MB | 1.12 MB | 1.38 MB | mean | 55 |
| <a id="in-bytes-online-t17-n25-f8-batch32-sealed1"></a>in-bytes-online | 33.3 kB | 29.1 kB | 36 kB | mean | 55 |
| <a id="in-bytes-reshare-t17-n25-f8-batch32-sealed1"></a>in-bytes-reshare | 157 kB | 157 kB | 157 kB | mean | 3 |
| <a id="rounds-keygen-t17-n25-f8-batch32-sealed1"></a>rounds-keygen | 28 | 28 | 28 | mean | 3 |
| <a id="rounds-offline-t17-n25-f8-batch32-sealed1"></a>rounds-offline | 19 | 19 | 19 | mean | 3 |
| <a id="rounds-online-t17-n25-f8-batch32-sealed1"></a>rounds-online | 9.75 | 8.62 | 10.5 | mean | 55 |
| <a id="rounds-online-p90-t17-n25-f8-batch32-sealed1"></a>rounds-online-p90 | 16 | 6 | 21 | p90 | 55 |
| <a id="rounds-reshare-t17-n25-f8-batch32-sealed1"></a>rounds-reshare | 7 | 7 | 7 | mean | 3 |
| <a id="store-t17-n25-f8-batch32-sealed1"></a>store | 1.04 MB | 1.04 MB | 1.04 MB | mean | 3 |
| <a id="verify-bytes-t17-n25-f8-batch32-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-batch32-sealed1"></a>verify-time | 202 µs | 201 µs | 204 µs | median | 992 |
| <a id="void-t17-n25-f8-batch32-sealed1"></a>void | 0 | 0 | 0 | mean | 96 |
| <a id="wall-t17-n25-f8-batch32-sealed1"></a>wall | 361 ms | 327 ms | 366 ms | median | 55 |
| <a id="wall-first-t17-n25-f8-batch32-sealed1"></a>wall-first | 5.9 s | 5.89 s | 5.97 s | median | 3 |
| <a id="wall-keygen-t17-n25-f8-batch32-sealed1"></a>wall-keygen | 131 ms | 130 ms | 131 ms | median | 3 |
| <a id="wall-offline-t17-n25-f8-batch32-sealed1"></a>wall-offline | 346 ms | 313 ms | 350 ms | median | 55 |
| <a id="wall-online-t17-n25-f8-batch32-sealed1"></a>wall-online | 15.5 ms | 14.1 ms | 15.6 ms | median | 55 |
| <a id="wall-online-p90-t17-n25-f8-batch32-sealed1"></a>wall-online-p90 | 24.2 ms | 8.69 ms | 31.8 ms | p90 | 55 |
| <a id="wall-reshare-t17-n25-f8-batch32-sealed1"></a>wall-reshare | 35.9 ms | 35.4 ms | 96.3 ms | median | 3 |

<a id="t17-n25-f8-batch4-cheaters0-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 0, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters0-sealed1"></a>bytes-first | 3.14 MB | 3.13 MB | 3.16 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters0-sealed1"></a>failed-sets | 0 | 0 | 0 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters1-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 1, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters1-sealed1"></a>bytes-first | 5.31 MB | 3.13 MB | 9.38 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters1-sealed1"></a>failed-sets | 0.6 | 0 | 1 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters2-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 2, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters2-sealed1"></a>bytes-first | 7.58 MB | 3.13 MB | 9.38 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters2-sealed1"></a>failed-sets | 1.5 | 0 | 2 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters3-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 3, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters3-sealed1"></a>bytes-first | 11.4 MB | 6.24 MB | 12.5 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters3-sealed1"></a>failed-sets | 2.7 | 1 | 3 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters4-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 4, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters4-sealed1"></a>bytes-first | 12.3 MB | 9.31 MB | 15.2 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters4-sealed1"></a>failed-sets | 3.2 | 2 | 4 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters5-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 5, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters5-sealed1"></a>bytes-first | 16 MB | 12.1 MB | 18.7 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters5-sealed1"></a>failed-sets | 4.2 | 3 | 5 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters6-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 6, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters6-sealed1"></a>bytes-first | 20.4 MB | 15.3 MB | 28 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters6-sealed1"></a>failed-sets | 5.7 | 4 | 8 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters7-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 7, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters7-sealed1"></a>bytes-first | 25.6 MB | 18.6 MB | 31 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters7-sealed1"></a>failed-sets | 7.3 | 5 | 9 | mean | 10 |

<a id="t17-n25-f8-batch4-cheaters8-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, cheaters = 8, sealed = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-batch4-cheaters8-sealed1"></a>bytes-first | 30.2 MB | 21.7 MB | 40.2 MB | mean | 10 |
| <a id="failed-sets-t17-n25-f8-batch4-cheaters8-sealed1"></a>failed-sets | 8.8 | 6 | 12 | mean | 10 |

<a id="t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>

## t = 17, n = 25, f = 8, batch = 4, parallel = 4, variant = full, key = fips

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>accept | 0.562 | 0.375 | 0.75 | mean | 64 |
| <a id="bytes-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-certificate | 3.14 MB | 3.14 MB | 3.15 MB | mean | 4 |
| <a id="bytes-first-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-first | 7.07 MB | 6.28 MB | 9.41 MB | mean | 4 |
| <a id="bytes-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-keygen | 650 kB | 650 kB | 650 kB | mean | 4 |
| <a id="bytes-later-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-later | 3.35 MB | 3.14 MB | 4.18 MB | mean | 15 |
| <a id="bytes-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-offline | 3.32 MB | 3.11 MB | 4.14 MB | mean | 15 |
| <a id="bytes-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-online | 32.2 kB | 30.5 kB | 35.4 kB | mean | 15 |
| <a id="bytes-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>bytes-reshare | 99.1 kB | 99.1 kB | 99.1 kB | mean | 4 |
| <a id="coordinator-bytes-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-certificate | 53.9 MB | 53.7 MB | 54 MB | mean | 4 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-keygen | 15.2 MB | 15.2 MB | 15.2 MB | mean | 4 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-later | 57.5 MB | 53.9 MB | 71.8 MB | mean | 15 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-offline | 56.3 MB | 52.8 MB | 70.4 MB | mean | 15 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-online | 1.22 MB | 1.16 MB | 1.45 MB | mean | 15 |
| <a id="coordinator-bytes-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-reshare | 4.3 MB | 4.3 MB | 4.3 MB | mean | 4 |
| <a id="cpu-coordinator-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator | 325 ms | 324 ms | 351 ms | median | 15 |
| <a id="cpu-coordinator-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-certificate | 323 ms | 323 ms | 323 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-keygen | 31.9 ms | 31.7 ms | 32 ms | median | 4 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-offline | 306 ms | 305 ms | 332 ms | median | 15 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-online | 18.4 ms | 18.1 ms | 19.6 ms | median | 15 |
| <a id="cpu-coordinator-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-reshare | 4.76 ms | 4.71 ms | 4.8 ms | median | 4 |
| <a id="cpu-party-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party | 259 ms | 257 ms | 281 ms | median | 15 |
| <a id="cpu-party-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-certificate | 261 ms | 258 ms | 265 ms | median | 4 |
| <a id="cpu-party-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-keygen | 55 ms | 54.9 ms | 55.2 ms | median | 4 |
| <a id="cpu-party-mean-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean | 257 ms | 256 ms | 279 ms | median | 15 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-keygen | 44.9 ms | 44.9 ms | 44.9 ms | median | 4 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-offline | 242 ms | 241 ms | 263 ms | median | 15 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-online | 15.2 ms | 15.1 ms | 16 ms | median | 15 |
| <a id="cpu-party-mean-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-reshare | 17.8 ms | 17.8 ms | 17.8 ms | median | 4 |
| <a id="cpu-party-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-offline | 244 ms | 241 ms | 265 ms | median | 15 |
| <a id="cpu-party-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-online | 15.4 ms | 15.3 ms | 16.2 ms | median | 15 |
| <a id="cpu-party-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>cpu-party-reshare | 19.8 ms | 19.7 ms | 19.8 ms | median | 4 |
| <a id="in-bytes-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>in-bytes-certificate | 3.17 MB | 3.16 MB | 3.18 MB | mean | 4 |
| <a id="in-bytes-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>in-bytes-keygen | 649 kB | 649 kB | 649 kB | mean | 4 |
| <a id="in-bytes-later-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>in-bytes-later | 3.38 MB | 3.17 MB | 4.22 MB | mean | 15 |
| <a id="in-bytes-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>in-bytes-offline | 3.31 MB | 3.1 MB | 4.14 MB | mean | 15 |
| <a id="in-bytes-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>in-bytes-online | 71.7 kB | 68.2 kB | 85.5 kB | mean | 15 |
| <a id="in-bytes-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>in-bytes-reshare | 138 kB | 138 kB | 138 kB | mean | 4 |
| <a id="rounds-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>rounds-certificate | 26 | 26 | 26 | mean | 4 |
| <a id="rounds-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>rounds-keygen | 28 | 28 | 28 | mean | 4 |
| <a id="rounds-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>rounds-offline | 19 | 19 | 19 | mean | 16 |
| <a id="rounds-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>rounds-online | 6.33 | 6 | 7.67 | mean | 15 |
| <a id="rounds-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 4 |
| <a id="store-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>store | 249 kB | 249 kB | 249 kB | mean | 4 |
| <a id="wall-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall | 591 ms | 584 ms | 644 ms | median | 15 |
| <a id="wall-certificate-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall-certificate | 591 ms | 586 ms | 595 ms | median | 4 |
| <a id="wall-first-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall-first | 1.19 s | 1.17 s | 1.34 s | median | 4 |
| <a id="wall-keygen-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall-keygen | 89.1 ms | 88.6 ms | 89.6 ms | median | 4 |
| <a id="wall-offline-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall-offline | 557 ms | 550 ms | 608 ms | median | 15 |
| <a id="wall-online-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall-online | 34 ms | 33.6 ms | 36 ms | median | 15 |
| <a id="wall-reshare-t17-n25-f8-batch4-parallel4-variant-full-key-fips"></a>wall-reshare | 27 ms | 27 ms | 27.2 ms | median | 4 |

<a id="t17-n25-f8-batch4-sealed1"></a>

## t = 17, n = 25, f = 8, batch = 4, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch4-sealed1"></a>accept | 0.417 | 0.25 | 0.5 | mean | 12 |
| <a id="bytes-first-t17-n25-f8-batch4-sealed1"></a>bytes-first | 3.14 MB | 3.13 MB | 3.14 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f8-batch4-sealed1"></a>bytes-later | 1.89 MB | 1.58 MB | 3.16 MB | mean | 5 |
| <a id="bytes-offline-t17-n25-f8-batch4-sealed1"></a>bytes-offline | 1.87 MB | 1.56 MB | 3.12 MB | mean | 5 |
| <a id="bytes-online-t17-n25-f8-batch4-sealed1"></a>bytes-online | 21.6 kB | 18.6 kB | 33.6 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch4-sealed1"></a>coordinator-bytes-later | 32.7 MB | 27.2 MB | 54.4 MB | mean | 5 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch4-sealed1"></a>coordinator-bytes-offline | 31.9 MB | 26.6 MB | 53.1 MB | mean | 5 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch4-sealed1"></a>coordinator-bytes-online | 779 kB | 650 kB | 1.3 MB | mean | 5 |
| <a id="cpu-coordinator-t17-n25-f8-batch4-sealed1"></a>cpu-coordinator | 243 ms | 241 ms | 428 ms | median | 5 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch4-sealed1"></a>cpu-coordinator-offline | 234 ms | 231 ms | 414 ms | median | 5 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch4-sealed1"></a>cpu-coordinator-online | 9.69 ms | 9.6 ms | 14 ms | median | 5 |
| <a id="cpu-party-t17-n25-f8-batch4-sealed1"></a>cpu-party | 131 ms | 129 ms | 195 ms | median | 5 |
| <a id="cpu-party-mean-t17-n25-f8-batch4-sealed1"></a>cpu-party-mean | 124 ms | 124 ms | 188 ms | median | 5 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch4-sealed1"></a>cpu-party-mean-offline | 118 ms | 118 ms | 178 ms | median | 5 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch4-sealed1"></a>cpu-party-mean-online | 6.43 ms | 6.41 ms | 9.64 ms | median | 5 |
| <a id="cpu-party-offline-t17-n25-f8-batch4-sealed1"></a>cpu-party-offline | 125 ms | 123 ms | 185 ms | median | 5 |
| <a id="cpu-party-online-t17-n25-f8-batch4-sealed1"></a>cpu-party-online | 6.66 ms | 6.64 ms | 9.98 ms | median | 5 |
| <a id="in-bytes-later-t17-n25-f8-batch4-sealed1"></a>in-bytes-later | 1.92 MB | 1.6 MB | 3.2 MB | mean | 5 |
| <a id="in-bytes-offline-t17-n25-f8-batch4-sealed1"></a>in-bytes-offline | 1.88 MB | 1.56 MB | 3.13 MB | mean | 5 |
| <a id="in-bytes-online-t17-n25-f8-batch4-sealed1"></a>in-bytes-online | 45.8 kB | 38.2 kB | 76.4 kB | mean | 5 |
| <a id="rounds-offline-t17-n25-f8-batch4-sealed1"></a>rounds-offline | 19 | 19 | 19 | mean | 3 |
| <a id="rounds-online-t17-n25-f8-batch4-sealed1"></a>rounds-online | 13 | 11 | 21 | mean | 5 |
| <a id="store-t17-n25-f8-batch4-sealed1"></a>store | 201 kB | 201 kB | 201 kB | mean | 3 |
| <a id="verify-bytes-t17-n25-f8-batch4-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-batch4-sealed1"></a>verify-time | 202 µs | 201 µs | 204 µs | median | 992 |
| <a id="void-t17-n25-f8-batch4-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t17-n25-f8-batch4-sealed1"></a>wall | 376 ms | 375 ms | 626 ms | median | 5 |
| <a id="wall-first-t17-n25-f8-batch4-sealed1"></a>wall-first | 736 ms | 734 ms | 794 ms | median | 3 |
| <a id="wall-offline-t17-n25-f8-batch4-sealed1"></a>wall-offline | 360 ms | 359 ms | 602 ms | median | 5 |
| <a id="wall-online-t17-n25-f8-batch4-sealed1"></a>wall-online | 16.5 ms | 16.4 ms | 24.4 ms | median | 5 |

<a id="t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>

## t = 67, n = 100, f = 33, batch = 32, parallel = 1, variant = full, key = fips

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>accept | 0.594 | 0.531 | 0.656 | mean | 64 |
| <a id="bytes-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-certificate | 3.46 MB | 3.46 MB | 3.46 MB | mean | 2 |
| <a id="bytes-first-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-first | 29.5 MB | 29.5 MB | 29.5 MB | mean | 2 |
| <a id="bytes-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-keygen | 1.26 MB | 838 kB | 1.67 MB | mean | 2 |
| <a id="bytes-later-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-later | 1.4 MB | 1.26 MB | 1.56 MB | mean | 38 |
| <a id="bytes-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-offline | 1.37 MB | 1.24 MB | 1.53 MB | mean | 38 |
| <a id="bytes-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-online | 28.8 kB | 26.2 kB | 32.1 kB | mean | 38 |
| <a id="bytes-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>bytes-reshare | 272 kB | 272 kB | 272 kB | mean | 2 |
| <a id="coordinator-bytes-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-certificate | 236 MB | 236 MB | 236 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-keygen | 122 MB | 83 MB | 161 MB | mean | 2 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-later | 93.8 MB | 84.8 MB | 105 MB | mean | 38 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-offline | 90.6 MB | 81.9 MB | 101 MB | mean | 38 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-online | 3.24 MB | 2.88 MB | 3.67 MB | mean | 38 |
| <a id="coordinator-bytes-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>coordinator-bytes-reshare | 51.5 MB | 51.5 MB | 51.5 MB | mean | 2 |
| <a id="cpu-coordinator-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator | 516 ms | 488 ms | 545 ms | median | 38 |
| <a id="cpu-coordinator-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-certificate | 1.31 s | 1.3 s | 1.31 s | median | 2 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-keygen | 232 ms | 189 ms | 275 ms | median | 2 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-offline | 492 ms | 465 ms | 518 ms | median | 38 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-online | 24.8 ms | 23.5 ms | 26.2 ms | median | 38 |
| <a id="cpu-coordinator-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-coordinator-reshare | 47.2 ms | 44.1 ms | 50.3 ms | median | 2 |
| <a id="cpu-party-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party | 195 ms | 185 ms | 205 ms | median | 38 |
| <a id="cpu-party-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-certificate | 453 ms | 449 ms | 456 ms | median | 2 |
| <a id="cpu-party-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-keygen | 215 ms | 181 ms | 249 ms | median | 2 |
| <a id="cpu-party-mean-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean | 188 ms | 179 ms | 198 ms | median | 38 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-keygen | 178 ms | 150 ms | 206 ms | median | 2 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-offline | 169 ms | 161 ms | 178 ms | median | 38 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-online | 18.8 ms | 17.9 ms | 19.6 ms | median | 38 |
| <a id="cpu-party-mean-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-mean-reshare | 68.3 ms | 68.2 ms | 68.4 ms | median | 2 |
| <a id="cpu-party-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-offline | 176 ms | 167 ms | 185 ms | median | 38 |
| <a id="cpu-party-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-online | 20.4 ms | 19 ms | 21.8 ms | median | 38 |
| <a id="cpu-party-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>cpu-party-reshare | 81.1 ms | 80.9 ms | 81.4 ms | median | 2 |
| <a id="in-bytes-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>in-bytes-certificate | 3.52 MB | 3.52 MB | 3.52 MB | mean | 2 |
| <a id="in-bytes-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>in-bytes-keygen | 1.3 MB | 885 kB | 1.72 MB | mean | 2 |
| <a id="in-bytes-later-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>in-bytes-later | 1.4 MB | 1.27 MB | 1.57 MB | mean | 38 |
| <a id="in-bytes-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>in-bytes-offline | 1.35 MB | 1.22 MB | 1.51 MB | mean | 38 |
| <a id="in-bytes-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>in-bytes-online | 48.3 kB | 43 kB | 54.8 kB | mean | 38 |
| <a id="in-bytes-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>in-bytes-reshare | 389 kB | 389 kB | 389 kB | mean | 2 |
| <a id="rounds-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>rounds-certificate | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>rounds-keygen | 41.5 | 28 | 55 | mean | 2 |
| <a id="rounds-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>rounds-offline | 19 | 19 | 19 | mean | 2 |
| <a id="rounds-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>rounds-online | 9.32 | 8.43 | 10.4 | mean | 38 |
| <a id="rounds-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 2 |
| <a id="store-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>store | 1.33 MB | 1.33 MB | 1.33 MB | mean | 2 |
| <a id="wall-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall | 726 ms | 685 ms | 767 ms | median | 38 |
| <a id="wall-certificate-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall-certificate | 1.8 s | 1.79 s | 1.81 s | median | 2 |
| <a id="wall-first-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall-first | 14.5 s | 14.5 s | 14.6 s | median | 2 |
| <a id="wall-keygen-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall-keygen | 479 ms | 395 ms | 563 ms | median | 2 |
| <a id="wall-offline-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall-offline | 675 ms | 638 ms | 713 ms | median | 38 |
| <a id="wall-online-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall-online | 50.7 ms | 47.1 ms | 54.3 ms | median | 38 |
| <a id="wall-reshare-t67-n100-f33-batch32-parallel1-variant-full-key-fips"></a>wall-reshare | 145 ms | 141 ms | 148 ms | median | 2 |

<a id="t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>

## t = 67, n = 100, f = 33, batch = 4, parallel = 4, variant = full, key = fips

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>accept | 0.656 | 0.625 | 0.688 | mean | 32 |
| <a id="bytes-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-certificate | 3.46 MB | 3.46 MB | 3.46 MB | mean | 2 |
| <a id="bytes-first-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-first | 6.91 MB | 6.91 MB | 6.92 MB | mean | 2 |
| <a id="bytes-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-keygen | 1.26 MB | 838 kB | 1.67 MB | mean | 2 |
| <a id="bytes-later-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-later | 3.45 MB | 3.45 MB | 3.45 MB | mean | 8 |
| <a id="bytes-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-offline | 3.42 MB | 3.42 MB | 3.42 MB | mean | 8 |
| <a id="bytes-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-online | 38.4 kB | 38 kB | 38.9 kB | mean | 8 |
| <a id="bytes-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>bytes-reshare | 272 kB | 272 kB | 272 kB | mean | 2 |
| <a id="coordinator-bytes-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-certificate | 236 MB | 236 MB | 236 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-keygen | 122 MB | 83 MB | 161 MB | mean | 2 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-later | 235 MB | 235 MB | 235 MB | mean | 8 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-offline | 230 MB | 230 MB | 230 MB | mean | 8 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-online | 5.55 MB | 5.55 MB | 5.55 MB | mean | 8 |
| <a id="coordinator-bytes-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>coordinator-bytes-reshare | 51.5 MB | 51.5 MB | 51.5 MB | mean | 2 |
| <a id="cpu-coordinator-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator | 1.26 s | 1.26 s | 1.26 s | median | 8 |
| <a id="cpu-coordinator-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-certificate | 1.25 s | 1.25 s | 1.25 s | median | 2 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-keygen | 209 ms | 175 ms | 243 ms | median | 2 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-offline | 1.22 s | 1.21 s | 1.22 s | median | 8 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-online | 44.4 ms | 44.3 ms | 44.5 ms | median | 8 |
| <a id="cpu-coordinator-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-coordinator-reshare | 54.6 ms | 53.7 ms | 55.4 ms | median | 2 |
| <a id="cpu-party-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party | 457 ms | 452 ms | 462 ms | median | 8 |
| <a id="cpu-party-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-certificate | 479 ms | 477 ms | 481 ms | median | 2 |
| <a id="cpu-party-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-keygen | 211 ms | 178 ms | 244 ms | median | 2 |
| <a id="cpu-party-mean-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean | 430 ms | 429 ms | 430 ms | median | 8 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-keygen | 176 ms | 148 ms | 203 ms | median | 2 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-offline | 407 ms | 407 ms | 407 ms | median | 8 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-online | 22.6 ms | 22.5 ms | 22.7 ms | median | 8 |
| <a id="cpu-party-mean-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-mean-reshare | 68.9 ms | 68.8 ms | 69.1 ms | median | 2 |
| <a id="cpu-party-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-offline | 435 ms | 430 ms | 440 ms | median | 8 |
| <a id="cpu-party-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-online | 34.7 ms | 28.8 ms | 40.6 ms | median | 8 |
| <a id="cpu-party-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>cpu-party-reshare | 88.4 ms | 87.9 ms | 88.9 ms | median | 2 |
| <a id="in-bytes-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>in-bytes-certificate | 3.52 MB | 3.52 MB | 3.52 MB | mean | 2 |
| <a id="in-bytes-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>in-bytes-keygen | 1.3 MB | 885 kB | 1.72 MB | mean | 2 |
| <a id="in-bytes-later-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>in-bytes-later | 3.51 MB | 3.51 MB | 3.51 MB | mean | 8 |
| <a id="in-bytes-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>in-bytes-offline | 3.43 MB | 3.43 MB | 3.43 MB | mean | 8 |
| <a id="in-bytes-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>in-bytes-online | 82.9 kB | 82.9 kB | 82.9 kB | mean | 8 |
| <a id="in-bytes-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>in-bytes-reshare | 389 kB | 389 kB | 389 kB | mean | 2 |
| <a id="rounds-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>rounds-certificate | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>rounds-keygen | 41.5 | 28 | 55 | mean | 2 |
| <a id="rounds-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>rounds-offline | 19 | 19 | 19 | mean | 8 |
| <a id="rounds-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>rounds-online | 6 | 6 | 6 | mean | 8 |
| <a id="rounds-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>rounds-reshare | 7 | 7 | 7 | mean | 2 |
| <a id="store-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>store | 489 kB | 489 kB | 489 kB | mean | 2 |
| <a id="wall-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall | 1.77 s | 1.77 s | 1.78 s | median | 8 |
| <a id="wall-certificate-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall-certificate | 1.76 s | 1.76 s | 1.77 s | median | 2 |
| <a id="wall-first-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall-first | 3.52 s | 3.51 s | 3.52 s | median | 2 |
| <a id="wall-keygen-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall-keygen | 476 ms | 387 ms | 566 ms | median | 2 |
| <a id="wall-offline-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall-offline | 1.69 s | 1.69 s | 1.69 s | median | 8 |
| <a id="wall-online-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall-online | 80.3 ms | 74.4 ms | 86.1 ms | median | 8 |
| <a id="wall-reshare-t67-n100-f33-batch4-parallel4-variant-full-key-fips"></a>wall-reshare | 169 ms | 164 ms | 175 ms | median | 2 |

<a id="t67-n100-f33-batch4-sealed1"></a>

## t = 67, n = 100, f = 33, batch = 4, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch4-sealed1"></a>accept | 0.5 | 0.25 | 0.75 | mean | 12 |
| <a id="bytes-first-t67-n100-f33-batch4-sealed1"></a>bytes-first | 3.5 MB | 3.49 MB | 3.52 MB | mean | 3 |
| <a id="bytes-later-t67-n100-f33-batch4-sealed1"></a>bytes-later | 1.77 MB | 1.18 MB | 3.53 MB | mean | 6 |
| <a id="bytes-offline-t67-n100-f33-batch4-sealed1"></a>bytes-offline | 1.73 MB | 1.16 MB | 3.47 MB | mean | 6 |
| <a id="bytes-online-t67-n100-f33-batch4-sealed1"></a>bytes-online | 33.9 kB | 23.8 kB | 64.2 kB | mean | 6 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch4-sealed1"></a>coordinator-bytes-later | 122 MB | 81.1 MB | 243 MB | mean | 6 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch4-sealed1"></a>coordinator-bytes-offline | 118 MB | 78.5 MB | 235 MB | mean | 6 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch4-sealed1"></a>coordinator-bytes-online | 3.91 MB | 2.6 MB | 7.81 MB | mean | 6 |
| <a id="cpu-coordinator-t67-n100-f33-batch4-sealed1"></a>cpu-coordinator | 938 ms | 783 ms | 1.41 s | median | 6 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch4-sealed1"></a>cpu-coordinator-offline | 905 ms | 755 ms | 1.36 s | median | 6 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch4-sealed1"></a>cpu-coordinator-online | 33.7 ms | 28.4 ms | 49.5 ms | median | 6 |
| <a id="cpu-party-t67-n100-f33-batch4-sealed1"></a>cpu-party | 223 ms | 189 ms | 339 ms | median | 6 |
| <a id="cpu-party-mean-t67-n100-f33-batch4-sealed1"></a>cpu-party-mean | 214 ms | 180 ms | 323 ms | median | 6 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch4-sealed1"></a>cpu-party-mean-offline | 201 ms | 169 ms | 303 ms | median | 6 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch4-sealed1"></a>cpu-party-mean-online | 13 ms | 10.9 ms | 19.6 ms | median | 6 |
| <a id="cpu-party-offline-t67-n100-f33-batch4-sealed1"></a>cpu-party-offline | 210 ms | 178 ms | 320 ms | median | 6 |
| <a id="cpu-party-online-t67-n100-f33-batch4-sealed1"></a>cpu-party-online | 13.9 ms | 11.6 ms | 20.9 ms | median | 6 |
| <a id="in-bytes-later-t67-n100-f33-batch4-sealed1"></a>in-bytes-later | 1.82 MB | 1.21 MB | 3.63 MB | mean | 6 |
| <a id="in-bytes-offline-t67-n100-f33-batch4-sealed1"></a>in-bytes-offline | 1.76 MB | 1.17 MB | 3.51 MB | mean | 6 |
| <a id="in-bytes-online-t67-n100-f33-batch4-sealed1"></a>in-bytes-online | 58.3 kB | 38.9 kB | 117 kB | mean | 6 |
| <a id="rounds-offline-t67-n100-f33-batch4-sealed1"></a>rounds-offline | 19 | 19 | 19 | mean | 3 |
| <a id="rounds-online-t67-n100-f33-batch4-sealed1"></a>rounds-online | 11 | 7.67 | 21 | mean | 6 |
| <a id="store-t67-n100-f33-batch4-sealed1"></a>store | 324 kB | 324 kB | 324 kB | mean | 3 |
| <a id="verify-bytes-t67-n100-f33-batch4-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch4-sealed1"></a>verify-time | 200 µs | 199 µs | 200 µs | median | 992 |
| <a id="void-t67-n100-f33-batch4-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t67-n100-f33-batch4-sealed1"></a>wall | 1.18 s | 989 ms | 1.79 s | median | 6 |
| <a id="wall-first-t67-n100-f33-batch4-sealed1"></a>wall-first | 2.33 s | 2.33 s | 2.34 s | median | 3 |
| <a id="wall-offline-t67-n100-f33-batch4-sealed1"></a>wall-offline | 1.13 s | 948 ms | 1.72 s | median | 6 |
| <a id="wall-online-t67-n100-f33-batch4-sealed1"></a>wall-online | 47.8 ms | 40.4 ms | 71.6 ms | median | 6 |

<a id="t67-n100-f33-batch8-sealed1"></a>

## t = 67, n = 100, f = 33, batch = 8, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch8-sealed1"></a>accept | 0.667 | 0.5 | 0.875 | mean | 24 |
| <a id="bytes-first-t67-n100-f33-batch8-sealed1"></a>bytes-first | 6.76 MB | 6.75 MB | 6.77 MB | mean | 3 |
| <a id="bytes-keygen-t67-n100-f33-batch8-sealed1"></a>bytes-keygen | 963 kB | 963 kB | 963 kB | mean | 3 |
| <a id="bytes-later-t67-n100-f33-batch8-sealed1"></a>bytes-later | 1.29 MB | 983 kB | 1.72 MB | mean | 16 |
| <a id="bytes-offline-t67-n100-f33-batch8-sealed1"></a>bytes-offline | 1.26 MB | 962 kB | 1.68 MB | mean | 16 |
| <a id="bytes-online-t67-n100-f33-batch8-sealed1"></a>bytes-online | 26.4 kB | 21 kB | 33.9 kB | mean | 16 |
| <a id="bytes-reshare-t67-n100-f33-batch8-sealed1"></a>bytes-reshare | 309 kB | 309 kB | 309 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch8-sealed1"></a>coordinator-bytes-keygen | 101 MB | 101 MB | 101 MB | mean | 3 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch8-sealed1"></a>coordinator-bytes-later | 87.5 MB | 66.6 MB | 117 MB | mean | 16 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch8-sealed1"></a>coordinator-bytes-offline | 84.5 MB | 64.4 MB | 113 MB | mean | 16 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch8-sealed1"></a>coordinator-bytes-online | 2.93 MB | 2.23 MB | 3.91 MB | mean | 16 |
| <a id="coordinator-bytes-reshare-t67-n100-f33-batch8-sealed1"></a>coordinator-bytes-reshare | 62.6 MB | 62.6 MB | 62.6 MB | mean | 3 |
| <a id="cpu-coordinator-t67-n100-f33-batch8-sealed1"></a>cpu-coordinator | 734 ms | 631 ms | 837 ms | median | 16 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch8-sealed1"></a>cpu-coordinator-keygen | 323 ms | 323 ms | 325 ms | median | 3 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch8-sealed1"></a>cpu-coordinator-offline | 707 ms | 608 ms | 806 ms | median | 16 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch8-sealed1"></a>cpu-coordinator-online | 26.8 ms | 23.4 ms | 30.4 ms | median | 16 |
| <a id="cpu-coordinator-reshare-t67-n100-f33-batch8-sealed1"></a>cpu-coordinator-reshare | 154 ms | 152 ms | 154 ms | median | 3 |
| <a id="cpu-party-t67-n100-f33-batch8-sealed1"></a>cpu-party | 182 ms | 154 ms | 205 ms | median | 16 |
| <a id="cpu-party-keygen-t67-n100-f33-batch8-sealed1"></a>cpu-party-keygen | 149 ms | 149 ms | 150 ms | median | 3 |
| <a id="cpu-party-mean-t67-n100-f33-batch8-sealed1"></a>cpu-party-mean | 168 ms | 145 ms | 191 ms | median | 16 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch8-sealed1"></a>cpu-party-mean-keygen | 123 ms | 123 ms | 123 ms | median | 3 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch8-sealed1"></a>cpu-party-mean-offline | 158 ms | 135 ms | 179 ms | median | 16 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch8-sealed1"></a>cpu-party-mean-online | 10.5 ms | 9.05 ms | 11.8 ms | median | 16 |
| <a id="cpu-party-mean-reshare-t67-n100-f33-batch8-sealed1"></a>cpu-party-mean-reshare | 67.9 ms | 67.9 ms | 67.9 ms | median | 3 |
| <a id="cpu-party-offline-t67-n100-f33-batch8-sealed1"></a>cpu-party-offline | 171 ms | 145 ms | 193 ms | median | 16 |
| <a id="cpu-party-online-t67-n100-f33-batch8-sealed1"></a>cpu-party-online | 11.2 ms | 9.7 ms | 12.6 ms | median | 16 |
| <a id="cpu-party-reshare-t67-n100-f33-batch8-sealed1"></a>cpu-party-reshare | 79.3 ms | 79.2 ms | 79.5 ms | median | 3 |
| <a id="in-bytes-keygen-t67-n100-f33-batch8-sealed1"></a>in-bytes-keygen | 1.07 MB | 1.07 MB | 1.07 MB | mean | 3 |
| <a id="in-bytes-later-t67-n100-f33-batch8-sealed1"></a>in-bytes-later | 1.31 MB | 995 kB | 1.74 MB | mean | 16 |
| <a id="in-bytes-offline-t67-n100-f33-batch8-sealed1"></a>in-bytes-offline | 1.26 MB | 961 kB | 1.68 MB | mean | 16 |
| <a id="in-bytes-online-t67-n100-f33-batch8-sealed1"></a>in-bytes-online | 43.7 kB | 33.3 kB | 58.3 kB | mean | 16 |
| <a id="in-bytes-reshare-t67-n100-f33-batch8-sealed1"></a>in-bytes-reshare | 464 kB | 464 kB | 464 kB | mean | 3 |
| <a id="rounds-keygen-t67-n100-f33-batch8-sealed1"></a>rounds-keygen | 28 | 28 | 28 | mean | 3 |
| <a id="rounds-offline-t67-n100-f33-batch8-sealed1"></a>rounds-offline | 19 | 19 | 19 | mean | 3 |
| <a id="rounds-online-t67-n100-f33-batch8-sealed1"></a>rounds-online | 8.5 | 6.71 | 11 | mean | 16 |
| <a id="rounds-reshare-t67-n100-f33-batch8-sealed1"></a>rounds-reshare | 7 | 7 | 7 | mean | 3 |
| <a id="store-t67-n100-f33-batch8-sealed1"></a>store | 444 kB | 444 kB | 444 kB | mean | 3 |
| <a id="verify-bytes-t67-n100-f33-batch8-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f33-batch8-sealed1"></a>verify-time | 200 µs | 199 µs | 200 µs | median | 992 |
| <a id="void-t67-n100-f33-batch8-sealed1"></a>void | 0 | 0 | 0 | mean | 24 |
| <a id="wall-t67-n100-f33-batch8-sealed1"></a>wall | 929 ms | 795 ms | 1.06 s | median | 16 |
| <a id="wall-first-t67-n100-f33-batch8-sealed1"></a>wall-first | 4.48 s | 4.47 s | 4.54 s | median | 3 |
| <a id="wall-keygen-t67-n100-f33-batch8-sealed1"></a>wall-keygen | 485 ms | 482 ms | 488 ms | median | 3 |
| <a id="wall-offline-t67-n100-f33-batch8-sealed1"></a>wall-offline | 891 ms | 762 ms | 1.01 s | median | 16 |
| <a id="wall-online-t67-n100-f33-batch8-sealed1"></a>wall-online | 38.3 ms | 33.5 ms | 43.7 ms | median | 16 |
| <a id="wall-reshare-t67-n100-f33-batch8-sealed1"></a>wall-reshare | 241 ms | 239 ms | 241 ms | median | 3 |
