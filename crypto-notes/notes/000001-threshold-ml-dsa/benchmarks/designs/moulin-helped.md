# Measured costs: Helped Moulin

As in majority Moulin, the claims on identification and the bounds of the fallback allow a spare batch under four rules for the coordinator that no code runs, at up to twice the failed batches ([proof](../../proofs/moulin-majority-findings.md#2-the-theorems)). The bound on corrupt parties is that of the whole committee, and the parties that prepare a batch, signers and helpers together, need an honest majority. A refused key counts in the cost of the next one. See the [page](../../ideas/test-hidden/moulin-helped.md), [specification](../../specs/moulin-helped.md), [moulin-helped](../../code/moulin/helped).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Costs of this design: *void*: the share of prepared attempts that were void and met no message.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh moulin-helped 2-of-3 3-of-5 5-of-9 7-of-10 9-of-25 17-of-25` | measured, 8 | `d9d8c7a87136` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh moulin-helped 34-of-100 67-of-100` | measured, 8 | `d9d8c7a87136` |

<a id="t2-n3-f1-batch32-pack0-sealed1"></a>

## t = 2, n = 3, f = 1, batch = 32, pack = 0, sealed = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch32-pack0-sealed1"></a>accept | 0.51 | 0.5 | 0.531 | mean | 96 |
| <a id="bytes-first-t2-n3-f1-batch32-pack0-sealed1"></a>bytes-first | 13.7 MB | 13.7 MB | 13.7 MB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-batch32-pack0-sealed1"></a>bytes-keygen | 351 kB | 351 kB | 351 kB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-batch32-pack0-sealed1"></a>bytes-later | 836 kB | 803 kB | 854 kB | mean | 49 |
| <a id="bytes-offline-t2-n3-f1-batch32-pack0-sealed1"></a>bytes-offline | 836 kB | 803 kB | 854 kB | mean | 49 |
| <a id="bytes-online-t2-n3-f1-batch32-pack0-sealed1"></a>bytes-online | 22.6 kB | 21.7 kB | 23.1 kB | mean | 49 |
| <a id="bytes-reshare-t2-n3-f1-batch32-pack0-sealed1"></a>bytes-reshare | 86.9 kB | 86.9 kB | 86.9 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-batch32-pack0-sealed1"></a>coordinator-bytes-keygen | 1.1 MB | 1.1 MB | 1.1 MB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch32-pack0-sealed1"></a>coordinator-bytes-later | 2.37 MB | 2.27 MB | 2.42 MB | mean | 49 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch32-pack0-sealed1"></a>coordinator-bytes-offline | 2.35 MB | 2.26 MB | 2.4 MB | mean | 49 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch32-pack0-sealed1"></a>coordinator-bytes-online | 18.1 kB | 17.4 kB | 18.4 kB | mean | 49 |
| <a id="coordinator-bytes-reshare-t2-n3-f1-batch32-pack0-sealed1"></a>coordinator-bytes-reshare | 334 kB | 334 kB | 334 kB | mean | 3 |
| <a id="cpu-coordinator-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-coordinator | 57.4 ms | 55.7 ms | 57.8 ms | median | 49 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-coordinator-keygen | 14.7 ms | 14.6 ms | 16.6 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-coordinator-offline | 51.6 ms | 50.1 ms | 52.1 ms | median | 49 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-coordinator-online | 5.73 ms | 5.56 ms | 5.74 ms | median | 49 |
| <a id="cpu-coordinator-reshare-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-coordinator-reshare | 1.73 ms | 1.73 ms | 1.74 ms | median | 3 |
| <a id="cpu-party-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-party | 102 ms | 99 ms | 103 ms | median | 49 |
| <a id="cpu-party-keygen-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-party-keygen | 40.5 ms | 39.9 ms | 41.8 ms | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-party-mean | 99.3 ms | 96.1 ms | 100 ms | median | 49 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-party-mean-keygen | 40.1 ms | 39.6 ms | 41 ms | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-party-mean-offline | 95.6 ms | 92.5 ms | 96.6 ms | median | 49 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-party-mean-online | 5.64 ms | 5.46 ms | 5.66 ms | median | 49 |
| <a id="cpu-party-mean-reshare-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-party-mean-reshare | 3.32 ms | 3.32 ms | 3.33 ms | median | 3 |
| <a id="cpu-party-offline-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-party-offline | 97.1 ms | 93.8 ms | 98.4 ms | median | 49 |
| <a id="cpu-party-online-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-party-online | 5.66 ms | 5.49 ms | 5.68 ms | median | 49 |
| <a id="cpu-party-reshare-t2-n3-f1-batch32-pack0-sealed1"></a>cpu-party-reshare | 3.76 ms | 3.74 ms | 3.77 ms | median | 3 |
| <a id="in-bytes-keygen-t2-n3-f1-batch32-pack0-sealed1"></a>in-bytes-keygen | 365 kB | 365 kB | 365 kB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-batch32-pack0-sealed1"></a>in-bytes-later | 792 kB | 761 kB | 809 kB | mean | 49 |
| <a id="in-bytes-offline-t2-n3-f1-batch32-pack0-sealed1"></a>in-bytes-offline | 783 kB | 752 kB | 799 kB | mean | 49 |
| <a id="in-bytes-online-t2-n3-f1-batch32-pack0-sealed1"></a>in-bytes-online | 9.03 kB | 8.68 kB | 9.22 kB | mean | 49 |
| <a id="in-bytes-reshare-t2-n3-f1-batch32-pack0-sealed1"></a>in-bytes-reshare | 93.1 kB | 93.1 kB | 93.1 kB | mean | 3 |
| <a id="rounds-keygen-t2-n3-f1-batch32-pack0-sealed1"></a>rounds-keygen | 32 | 32 | 32 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-batch32-pack0-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t2-n3-f1-batch32-pack0-sealed1"></a>rounds-online | 7.84 | 7.53 | 8 | mean | 49 |
| <a id="rounds-reshare-t2-n3-f1-batch32-pack0-sealed1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t2-n3-f1-batch32-pack0-sealed1"></a>store | 1.76 MB | 1.76 MB | 1.76 MB | mean | 3 |
| <a id="verify-bytes-t2-n3-f1-batch32-pack0-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-batch32-pack0-sealed1"></a>verify-time | 202 µs | 202 µs | 202 µs | median | 992 |
| <a id="void-t2-n3-f1-batch32-pack0-sealed1"></a>void | 0 | 0 | 0 | mean | 96 |
| <a id="wall-t2-n3-f1-batch32-pack0-sealed1"></a>wall | 161 ms | 156 ms | 163 ms | median | 49 |
| <a id="wall-first-t2-n3-f1-batch32-pack0-sealed1"></a>wall-first | 2.4 s | 2.4 s | 2.43 s | median | 3 |
| <a id="wall-keygen-t2-n3-f1-batch32-pack0-sealed1"></a>wall-keygen | 55.6 ms | 54.9 ms | 58.8 ms | median | 3 |
| <a id="wall-offline-t2-n3-f1-batch32-pack0-sealed1"></a>wall-offline | 150 ms | 145 ms | 151 ms | median | 49 |
| <a id="wall-online-t2-n3-f1-batch32-pack0-sealed1"></a>wall-online | 11.4 ms | 11.1 ms | 11.5 ms | median | 49 |
| <a id="wall-reshare-t2-n3-f1-batch32-pack0-sealed1"></a>wall-reshare | 6.32 ms | 6.31 ms | 6.35 ms | median | 3 |

<a id="t2-n3-f1-batch4-pack0-sealed1"></a>

## t = 2, n = 3, f = 1, batch = 4, pack = 0, sealed = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch4-pack0-sealed1"></a>accept | 0.5 | 0.25 | 0.75 | mean | 12 |
| <a id="bytes-first-t2-n3-f1-batch4-pack0-sealed1"></a>bytes-first | 1.79 MB | 1.79 MB | 1.79 MB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-batch4-pack0-sealed1"></a>bytes-later | 897 kB | 598 kB | 1.79 MB | mean | 6 |
| <a id="bytes-offline-t2-n3-f1-batch4-pack0-sealed1"></a>bytes-offline | 897 kB | 598 kB | 1.79 MB | mean | 6 |
| <a id="bytes-online-t2-n3-f1-batch4-pack0-sealed1"></a>bytes-online | 23.1 kB | 15.4 kB | 46.2 kB | mean | 6 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch4-pack0-sealed1"></a>coordinator-bytes-later | 2.57 MB | 1.71 MB | 5.13 MB | mean | 6 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch4-pack0-sealed1"></a>coordinator-bytes-offline | 2.55 MB | 1.7 MB | 5.09 MB | mean | 6 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch4-pack0-sealed1"></a>coordinator-bytes-online | 18.4 kB | 12.3 kB | 36.9 kB | mean | 6 |
| <a id="cpu-coordinator-t2-n3-f1-batch4-pack0-sealed1"></a>cpu-coordinator | 59.4 ms | 49.5 ms | 88.6 ms | median | 6 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch4-pack0-sealed1"></a>cpu-coordinator-offline | 53.6 ms | 44.7 ms | 80.1 ms | median | 6 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch4-pack0-sealed1"></a>cpu-coordinator-online | 5.72 ms | 4.8 ms | 8.51 ms | median | 6 |
| <a id="cpu-party-t2-n3-f1-batch4-pack0-sealed1"></a>cpu-party | 99.2 ms | 82.5 ms | 154 ms | median | 6 |
| <a id="cpu-party-mean-t2-n3-f1-batch4-pack0-sealed1"></a>cpu-party-mean | 96.7 ms | 80.7 ms | 148 ms | median | 6 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch4-pack0-sealed1"></a>cpu-party-mean-offline | 93 ms | 77.6 ms | 142 ms | median | 6 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch4-pack0-sealed1"></a>cpu-party-mean-online | 5.57 ms | 4.66 ms | 8.48 ms | median | 6 |
| <a id="cpu-party-offline-t2-n3-f1-batch4-pack0-sealed1"></a>cpu-party-offline | 93.6 ms | 77.9 ms | 145 ms | median | 6 |
| <a id="cpu-party-online-t2-n3-f1-batch4-pack0-sealed1"></a>cpu-party-online | 5.6 ms | 4.68 ms | 8.53 ms | median | 6 |
| <a id="in-bytes-later-t2-n3-f1-batch4-pack0-sealed1"></a>in-bytes-later | 858 kB | 572 kB | 1.72 MB | mean | 6 |
| <a id="in-bytes-offline-t2-n3-f1-batch4-pack0-sealed1"></a>in-bytes-offline | 849 kB | 566 kB | 1.7 MB | mean | 6 |
| <a id="in-bytes-online-t2-n3-f1-batch4-pack0-sealed1"></a>in-bytes-online | 9.22 kB | 6.15 kB | 18.4 kB | mean | 6 |
| <a id="rounds-offline-t2-n3-f1-batch4-pack0-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t2-n3-f1-batch4-pack0-sealed1"></a>rounds-online | 8 | 5.33 | 16 | mean | 6 |
| <a id="store-t2-n3-f1-batch4-pack0-sealed1"></a>store | 283 kB | 283 kB | 283 kB | mean | 3 |
| <a id="verify-bytes-t2-n3-f1-batch4-pack0-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-batch4-pack0-sealed1"></a>verify-time | 202 µs | 202 µs | 203 µs | median | 992 |
| <a id="void-t2-n3-f1-batch4-pack0-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t2-n3-f1-batch4-pack0-sealed1"></a>wall | 159 ms | 133 ms | 246 ms | median | 6 |
| <a id="wall-first-t2-n3-f1-batch4-pack0-sealed1"></a>wall-first | 301 ms | 301 ms | 317 ms | median | 3 |
| <a id="wall-offline-t2-n3-f1-batch4-pack0-sealed1"></a>wall-offline | 148 ms | 123 ms | 229 ms | median | 6 |
| <a id="wall-online-t2-n3-f1-batch4-pack0-sealed1"></a>wall-online | 11.3 ms | 9.49 ms | 17 ms | median | 6 |

<a id="t3-n5-f2-batch32-pack0-sealed1"></a>

## t = 3, n = 5, f = 2, batch = 32, pack = 0, sealed = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-batch32-pack0-sealed1"></a>accept | 0.542 | 0.5 | 0.562 | mean | 96 |
| <a id="bytes-first-t3-n5-f2-batch32-pack0-sealed1"></a>bytes-first | 18.3 MB | 18.3 MB | 18.3 MB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-batch32-pack0-sealed1"></a>bytes-keygen | 464 kB | 464 kB | 464 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-batch32-pack0-sealed1"></a>bytes-later | 1.05 MB | 1.02 MB | 1.14 MB | mean | 52 |
| <a id="bytes-offline-t3-n5-f2-batch32-pack0-sealed1"></a>bytes-offline | 1.05 MB | 1.02 MB | 1.14 MB | mean | 52 |
| <a id="bytes-online-t3-n5-f2-batch32-pack0-sealed1"></a>bytes-online | 20.9 kB | 20.6 kB | 21.7 kB | mean | 52 |
| <a id="bytes-reshare-t3-n5-f2-batch32-pack0-sealed1"></a>bytes-reshare | 132 kB | 132 kB | 132 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-batch32-pack0-sealed1"></a>coordinator-bytes-keygen | 2.44 MB | 2.44 MB | 2.44 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-batch32-pack0-sealed1"></a>coordinator-bytes-later | 5.05 MB | 4.86 MB | 5.47 MB | mean | 52 |
| <a id="coordinator-bytes-offline-t3-n5-f2-batch32-pack0-sealed1"></a>coordinator-bytes-offline | 5.03 MB | 4.84 MB | 5.44 MB | mean | 52 |
| <a id="coordinator-bytes-online-t3-n5-f2-batch32-pack0-sealed1"></a>coordinator-bytes-online | 25.1 kB | 24.7 kB | 26.1 kB | mean | 52 |
| <a id="coordinator-bytes-reshare-t3-n5-f2-batch32-pack0-sealed1"></a>coordinator-bytes-reshare | 704 kB | 704 kB | 704 kB | mean | 3 |
| <a id="cpu-coordinator-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-coordinator | 79.5 ms | 78.5 ms | 82.6 ms | median | 52 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-coordinator-keygen | 20.8 ms | 20.8 ms | 20.8 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-coordinator-offline | 74.1 ms | 73.2 ms | 77 ms | median | 52 |
| <a id="cpu-coordinator-online-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-coordinator-online | 5.43 ms | 5.35 ms | 5.55 ms | median | 52 |
| <a id="cpu-coordinator-reshare-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-coordinator-reshare | 2.89 ms | 2.85 ms | 2.93 ms | median | 3 |
| <a id="cpu-party-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-party | 95.2 ms | 94.8 ms | 101 ms | median | 52 |
| <a id="cpu-party-keygen-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-party-keygen | 42.5 ms | 42.4 ms | 42.8 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-party-mean | 92.3 ms | 91.9 ms | 98 ms | median | 52 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-party-mean-keygen | 42.2 ms | 42.1 ms | 42.3 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-party-mean-offline | 89.3 ms | 88.8 ms | 94.8 ms | median | 52 |
| <a id="cpu-party-mean-online-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-party-mean-online | 5.06 ms | 5.06 ms | 5.3 ms | median | 52 |
| <a id="cpu-party-mean-reshare-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-party-mean-reshare | 4.66 ms | 4.65 ms | 4.68 ms | median | 3 |
| <a id="cpu-party-offline-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-party-offline | 90.9 ms | 90.4 ms | 96.3 ms | median | 52 |
| <a id="cpu-party-online-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-party-online | 5.09 ms | 5.08 ms | 5.56 ms | median | 52 |
| <a id="cpu-party-reshare-t3-n5-f2-batch32-pack0-sealed1"></a>cpu-party-reshare | 5.31 ms | 5.27 ms | 5.33 ms | median | 3 |
| <a id="in-bytes-keygen-t3-n5-f2-batch32-pack0-sealed1"></a>in-bytes-keygen | 487 kB | 487 kB | 487 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-batch32-pack0-sealed1"></a>in-bytes-later | 1.01 MB | 976 kB | 1.1 MB | mean | 52 |
| <a id="in-bytes-offline-t3-n5-f2-batch32-pack0-sealed1"></a>in-bytes-offline | 1.01 MB | 968 kB | 1.09 MB | mean | 52 |
| <a id="in-bytes-online-t3-n5-f2-batch32-pack0-sealed1"></a>in-bytes-online | 8.38 kB | 8.24 kB | 8.69 kB | mean | 52 |
| <a id="in-bytes-reshare-t3-n5-f2-batch32-pack0-sealed1"></a>in-bytes-reshare | 142 kB | 142 kB | 142 kB | mean | 3 |
| <a id="rounds-keygen-t3-n5-f2-batch32-pack0-sealed1"></a>rounds-keygen | 32 | 32 | 32 | mean | 3 |
| <a id="rounds-offline-t3-n5-f2-batch32-pack0-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t3-n5-f2-batch32-pack0-sealed1"></a>rounds-online | 7.23 | 7.11 | 7.5 | mean | 52 |
| <a id="rounds-online-p90-t3-n5-f2-batch32-pack0-sealed1"></a>rounds-online-p90 | 12 | 4 | 16 | p90 | 52 |
| <a id="rounds-reshare-t3-n5-f2-batch32-pack0-sealed1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t3-n5-f2-batch32-pack0-sealed1"></a>store | 1.76 MB | 1.76 MB | 1.76 MB | mean | 3 |
| <a id="verify-bytes-t3-n5-f2-batch32-pack0-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-batch32-pack0-sealed1"></a>verify-time | 203 µs | 202 µs | 203 µs | median | 992 |
| <a id="void-t3-n5-f2-batch32-pack0-sealed1"></a>void | 0.0208 | 0 | 0.0625 | mean | 96 |
| <a id="wall-t3-n5-f2-batch32-pack0-sealed1"></a>wall | 176 ms | 175 ms | 186 ms | median | 52 |
| <a id="wall-first-t3-n5-f2-batch32-pack0-sealed1"></a>wall-first | 2.97 s | 2.96 s | 2.98 s | median | 3 |
| <a id="wall-keygen-t3-n5-f2-batch32-pack0-sealed1"></a>wall-keygen | 63.9 ms | 63.7 ms | 64.2 ms | median | 3 |
| <a id="wall-offline-t3-n5-f2-batch32-pack0-sealed1"></a>wall-offline | 165 ms | 165 ms | 174 ms | median | 52 |
| <a id="wall-online-t3-n5-f2-batch32-pack0-sealed1"></a>wall-online | 10.5 ms | 10.5 ms | 11.1 ms | median | 52 |
| <a id="wall-online-p90-t3-n5-f2-batch32-pack0-sealed1"></a>wall-online-p90 | 17.9 ms | 6.17 ms | 34.3 ms | p90 | 52 |
| <a id="wall-reshare-t3-n5-f2-batch32-pack0-sealed1"></a>wall-reshare | 9.04 ms | 8.95 ms | 9.06 ms | median | 3 |

<a id="t3-n5-f2-batch4-pack0-sealed1"></a>

## t = 3, n = 5, f = 2, batch = 4, pack = 0, sealed = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-batch4-pack0-sealed1"></a>accept | 0.75 | 0.75 | 0.75 | mean | 12 |
| <a id="bytes-first-t3-n5-f2-batch4-pack0-sealed1"></a>bytes-first | 2.4 MB | 2.4 MB | 2.4 MB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-batch4-pack0-sealed1"></a>bytes-later | 799 kB | 799 kB | 799 kB | mean | 9 |
| <a id="bytes-offline-t3-n5-f2-batch4-pack0-sealed1"></a>bytes-offline | 799 kB | 799 kB | 799 kB | mean | 9 |
| <a id="bytes-online-t3-n5-f2-batch4-pack0-sealed1"></a>bytes-online | 15.4 kB | 15.4 kB | 15.4 kB | mean | 9 |
| <a id="coordinator-bytes-later-t3-n5-f2-batch4-pack0-sealed1"></a>coordinator-bytes-later | 3.87 MB | 3.87 MB | 3.87 MB | mean | 9 |
| <a id="coordinator-bytes-offline-t3-n5-f2-batch4-pack0-sealed1"></a>coordinator-bytes-offline | 3.86 MB | 3.86 MB | 3.86 MB | mean | 9 |
| <a id="coordinator-bytes-online-t3-n5-f2-batch4-pack0-sealed1"></a>coordinator-bytes-online | 18.5 kB | 18.5 kB | 18.5 kB | mean | 9 |
| <a id="cpu-coordinator-t3-n5-f2-batch4-pack0-sealed1"></a>cpu-coordinator | 55.4 ms | 55.2 ms | 55.7 ms | median | 9 |
| <a id="cpu-coordinator-offline-t3-n5-f2-batch4-pack0-sealed1"></a>cpu-coordinator-offline | 51.3 ms | 51.2 ms | 51.7 ms | median | 9 |
| <a id="cpu-coordinator-online-t3-n5-f2-batch4-pack0-sealed1"></a>cpu-coordinator-online | 3.97 ms | 3.96 ms | 4.03 ms | median | 9 |
| <a id="cpu-party-t3-n5-f2-batch4-pack0-sealed1"></a>cpu-party | 70.6 ms | 70.5 ms | 71.9 ms | median | 9 |
| <a id="cpu-party-mean-t3-n5-f2-batch4-pack0-sealed1"></a>cpu-party-mean | 69 ms | 68.7 ms | 69.3 ms | median | 9 |
| <a id="cpu-party-mean-offline-t3-n5-f2-batch4-pack0-sealed1"></a>cpu-party-mean-offline | 66.8 ms | 66.5 ms | 67.1 ms | median | 9 |
| <a id="cpu-party-mean-online-t3-n5-f2-batch4-pack0-sealed1"></a>cpu-party-mean-online | 3.79 ms | 3.77 ms | 3.79 ms | median | 9 |
| <a id="cpu-party-offline-t3-n5-f2-batch4-pack0-sealed1"></a>cpu-party-offline | 69.4 ms | 68.1 ms | 69.6 ms | median | 9 |
| <a id="cpu-party-online-t3-n5-f2-batch4-pack0-sealed1"></a>cpu-party-online | 3.79 ms | 3.78 ms | 3.81 ms | median | 9 |
| <a id="in-bytes-later-t3-n5-f2-batch4-pack0-sealed1"></a>in-bytes-later | 777 kB | 777 kB | 777 kB | mean | 9 |
| <a id="in-bytes-offline-t3-n5-f2-batch4-pack0-sealed1"></a>in-bytes-offline | 771 kB | 771 kB | 771 kB | mean | 9 |
| <a id="in-bytes-online-t3-n5-f2-batch4-pack0-sealed1"></a>in-bytes-online | 6.18 kB | 6.18 kB | 6.18 kB | mean | 9 |
| <a id="rounds-offline-t3-n5-f2-batch4-pack0-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t3-n5-f2-batch4-pack0-sealed1"></a>rounds-online | 5.33 | 5.33 | 5.33 | mean | 9 |
| <a id="store-t3-n5-f2-batch4-pack0-sealed1"></a>store | 286 kB | 286 kB | 286 kB | mean | 3 |
| <a id="verify-bytes-t3-n5-f2-batch4-pack0-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-batch4-pack0-sealed1"></a>verify-time | 202 µs | 202 µs | 202 µs | median | 992 |
| <a id="void-t3-n5-f2-batch4-pack0-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t3-n5-f2-batch4-pack0-sealed1"></a>wall | 129 ms | 128 ms | 131 ms | median | 9 |
| <a id="wall-first-t3-n5-f2-batch4-pack0-sealed1"></a>wall-first | 369 ms | 367 ms | 376 ms | median | 3 |
| <a id="wall-offline-t3-n5-f2-batch4-pack0-sealed1"></a>wall-offline | 121 ms | 120 ms | 123 ms | median | 9 |
| <a id="wall-online-t3-n5-f2-batch4-pack0-sealed1"></a>wall-online | 7.8 ms | 7.78 ms | 7.86 ms | median | 9 |

<a id="t5-n9-f4-batch32-pack0-sealed1"></a>

## t = 5, n = 9, f = 4, batch = 32, pack = 0, sealed = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-batch32-pack0-sealed1"></a>accept | 0.51 | 0.375 | 0.594 | mean | 96 |
| <a id="bytes-first-t5-n9-f4-batch32-pack0-sealed1"></a>bytes-first | 22 MB | 22 MB | 22 MB | mean | 3 |
| <a id="bytes-keygen-t5-n9-f4-batch32-pack0-sealed1"></a>bytes-keygen | 562 kB | 562 kB | 562 kB | mean | 3 |
| <a id="bytes-later-t5-n9-f4-batch32-pack0-sealed1"></a>bytes-later | 1.35 MB | 1.16 MB | 1.83 MB | mean | 49 |
| <a id="bytes-offline-t5-n9-f4-batch32-pack0-sealed1"></a>bytes-offline | 1.35 MB | 1.16 MB | 1.83 MB | mean | 49 |
| <a id="bytes-online-t5-n9-f4-batch32-pack0-sealed1"></a>bytes-online | 22.8 kB | 19.6 kB | 31 kB | mean | 49 |
| <a id="bytes-reshare-t5-n9-f4-batch32-pack0-sealed1"></a>bytes-reshare | 221 kB | 221 kB | 221 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-batch32-pack0-sealed1"></a>coordinator-bytes-keygen | 5.38 MB | 5.38 MB | 5.38 MB | mean | 3 |
| <a id="coordinator-bytes-later-t5-n9-f4-batch32-pack0-sealed1"></a>coordinator-bytes-later | 11.7 MB | 10.1 MB | 15.9 MB | mean | 49 |
| <a id="coordinator-bytes-offline-t5-n9-f4-batch32-pack0-sealed1"></a>coordinator-bytes-offline | 11.6 MB | 10 MB | 15.9 MB | mean | 49 |
| <a id="coordinator-bytes-online-t5-n9-f4-batch32-pack0-sealed1"></a>coordinator-bytes-online | 45.8 kB | 39.4 kB | 62.4 kB | mean | 49 |
| <a id="coordinator-bytes-reshare-t5-n9-f4-batch32-pack0-sealed1"></a>coordinator-bytes-reshare | 1.81 MB | 1.81 MB | 1.81 MB | mean | 3 |
| <a id="cpu-coordinator-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-coordinator | 125 ms | 123 ms | 160 ms | median | 49 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-coordinator-keygen | 33.1 ms | 32.9 ms | 33.2 ms | median | 3 |
| <a id="cpu-coordinator-offline-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-coordinator-offline | 120 ms | 117 ms | 154 ms | median | 49 |
| <a id="cpu-coordinator-online-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-coordinator-online | 5.41 ms | 5.3 ms | 6.71 ms | median | 49 |
| <a id="cpu-coordinator-reshare-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-coordinator-reshare | 6.3 ms | 6.29 ms | 6.38 ms | median | 3 |
| <a id="cpu-party-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-party | 102 ms | 100 ms | 129 ms | median | 49 |
| <a id="cpu-party-keygen-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-party-keygen | 49.1 ms | 48.4 ms | 49.6 ms | median | 3 |
| <a id="cpu-party-mean-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-party-mean | 99.6 ms | 97.6 ms | 124 ms | median | 49 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-party-mean-keygen | 47.9 ms | 47.6 ms | 48.5 ms | median | 3 |
| <a id="cpu-party-mean-offline-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-party-mean-offline | 96.7 ms | 94.8 ms | 121 ms | median | 49 |
| <a id="cpu-party-mean-online-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-party-mean-online | 5.14 ms | 5.03 ms | 6.4 ms | median | 49 |
| <a id="cpu-party-mean-reshare-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-party-mean-reshare | 7.47 ms | 7.44 ms | 7.58 ms | median | 3 |
| <a id="cpu-party-offline-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-party-offline | 100 ms | 98.4 ms | 124 ms | median | 49 |
| <a id="cpu-party-online-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-party-online | 5.19 ms | 5.1 ms | 6.47 ms | median | 49 |
| <a id="cpu-party-reshare-t5-n9-f4-batch32-pack0-sealed1"></a>cpu-party-reshare | 8.5 ms | 8.45 ms | 8.51 ms | median | 3 |
| <a id="in-bytes-keygen-t5-n9-f4-batch32-pack0-sealed1"></a>in-bytes-keygen | 598 kB | 598 kB | 598 kB | mean | 3 |
| <a id="in-bytes-later-t5-n9-f4-batch32-pack0-sealed1"></a>in-bytes-later | 1.3 MB | 1.12 MB | 1.77 MB | mean | 49 |
| <a id="in-bytes-offline-t5-n9-f4-batch32-pack0-sealed1"></a>in-bytes-offline | 1.29 MB | 1.11 MB | 1.76 MB | mean | 49 |
| <a id="in-bytes-online-t5-n9-f4-batch32-pack0-sealed1"></a>in-bytes-online | 9.17 kB | 7.88 kB | 12.5 kB | mean | 49 |
| <a id="in-bytes-reshare-t5-n9-f4-batch32-pack0-sealed1"></a>in-bytes-reshare | 240 kB | 240 kB | 240 kB | mean | 3 |
| <a id="rounds-keygen-t5-n9-f4-batch32-pack0-sealed1"></a>rounds-keygen | 32 | 32 | 32 | mean | 3 |
| <a id="rounds-offline-t5-n9-f4-batch32-pack0-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t5-n9-f4-batch32-pack0-sealed1"></a>rounds-online | 7.84 | 6.74 | 10.7 | mean | 49 |
| <a id="rounds-reshare-t5-n9-f4-batch32-pack0-sealed1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t5-n9-f4-batch32-pack0-sealed1"></a>store | 1.77 MB | 1.77 MB | 1.77 MB | mean | 3 |
| <a id="verify-bytes-t5-n9-f4-batch32-pack0-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n9-f4-batch32-pack0-sealed1"></a>verify-time | 203 µs | 202 µs | 204 µs | median | 992 |
| <a id="void-t5-n9-f4-batch32-pack0-sealed1"></a>void | 0 | 0 | 0 | mean | 96 |
| <a id="wall-t5-n9-f4-batch32-pack0-sealed1"></a>wall | 234 ms | 229 ms | 296 ms | median | 49 |
| <a id="wall-first-t5-n9-f4-batch32-pack0-sealed1"></a>wall-first | 4.08 s | 4.06 s | 4.09 s | median | 3 |
| <a id="wall-keygen-t5-n9-f4-batch32-pack0-sealed1"></a>wall-keygen | 84.4 ms | 82.8 ms | 85.4 ms | median | 3 |
| <a id="wall-offline-t5-n9-f4-batch32-pack0-sealed1"></a>wall-offline | 223 ms | 219 ms | 283 ms | median | 49 |
| <a id="wall-online-t5-n9-f4-batch32-pack0-sealed1"></a>wall-online | 10.8 ms | 10.6 ms | 13.3 ms | median | 49 |
| <a id="wall-reshare-t5-n9-f4-batch32-pack0-sealed1"></a>wall-reshare | 15.7 ms | 15.7 ms | 16.1 ms | median | 3 |

<a id="t5-n9-f4-batch4-pack0-sealed1"></a>

## t = 5, n = 9, f = 4, batch = 4, pack = 0, sealed = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-batch4-pack0-sealed1"></a>accept | 0.667 | 0.25 | 1 | mean | 12 |
| <a id="bytes-first-t5-n9-f4-batch4-pack0-sealed1"></a>bytes-first | 2.88 MB | 2.88 MB | 2.88 MB | mean | 3 |
| <a id="bytes-later-t5-n9-f4-batch4-pack0-sealed1"></a>bytes-later | 1.08 MB | 721 kB | 2.88 MB | mean | 8 |
| <a id="bytes-offline-t5-n9-f4-batch4-pack0-sealed1"></a>bytes-offline | 1.08 MB | 721 kB | 2.88 MB | mean | 8 |
| <a id="bytes-online-t5-n9-f4-batch4-pack0-sealed1"></a>bytes-online | 17.4 kB | 11.6 kB | 46.5 kB | mean | 8 |
| <a id="coordinator-bytes-later-t5-n9-f4-batch4-pack0-sealed1"></a>coordinator-bytes-later | 9.52 MB | 6.35 MB | 25.4 MB | mean | 8 |
| <a id="coordinator-bytes-offline-t5-n9-f4-batch4-pack0-sealed1"></a>coordinator-bytes-offline | 9.48 MB | 6.32 MB | 25.3 MB | mean | 8 |
| <a id="coordinator-bytes-online-t5-n9-f4-batch4-pack0-sealed1"></a>coordinator-bytes-online | 35.1 kB | 23.4 kB | 93.6 kB | mean | 8 |
| <a id="cpu-coordinator-t5-n9-f4-batch4-pack0-sealed1"></a>cpu-coordinator | 90.2 ms | 80.3 ms | 183 ms | median | 8 |
| <a id="cpu-coordinator-offline-t5-n9-f4-batch4-pack0-sealed1"></a>cpu-coordinator-offline | 86 ms | 76.6 ms | 174 ms | median | 8 |
| <a id="cpu-coordinator-online-t5-n9-f4-batch4-pack0-sealed1"></a>cpu-coordinator-online | 4.2 ms | 3.67 ms | 8.06 ms | median | 8 |
| <a id="cpu-party-t5-n9-f4-batch4-pack0-sealed1"></a>cpu-party | 77.2 ms | 66.6 ms | 157 ms | median | 8 |
| <a id="cpu-party-mean-t5-n9-f4-batch4-pack0-sealed1"></a>cpu-party-mean | 75.2 ms | 64.9 ms | 149 ms | median | 8 |
| <a id="cpu-party-mean-offline-t5-n9-f4-batch4-pack0-sealed1"></a>cpu-party-mean-offline | 73.1 ms | 63 ms | 145 ms | median | 8 |
| <a id="cpu-party-mean-online-t5-n9-f4-batch4-pack0-sealed1"></a>cpu-party-mean-online | 3.92 ms | 3.4 ms | 7.69 ms | median | 8 |
| <a id="cpu-party-offline-t5-n9-f4-batch4-pack0-sealed1"></a>cpu-party-offline | 77.2 ms | 65.7 ms | 157 ms | median | 8 |
| <a id="cpu-party-online-t5-n9-f4-batch4-pack0-sealed1"></a>cpu-party-online | 4.06 ms | 3.49 ms | 7.84 ms | median | 8 |
| <a id="in-bytes-later-t5-n9-f4-batch4-pack0-sealed1"></a>in-bytes-later | 1.06 MB | 707 kB | 2.83 MB | mean | 8 |
| <a id="in-bytes-offline-t5-n9-f4-batch4-pack0-sealed1"></a>in-bytes-offline | 1.05 MB | 703 kB | 2.81 MB | mean | 8 |
| <a id="in-bytes-online-t5-n9-f4-batch4-pack0-sealed1"></a>in-bytes-online | 7.02 kB | 4.68 kB | 18.7 kB | mean | 8 |
| <a id="rounds-offline-t5-n9-f4-batch4-pack0-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t5-n9-f4-batch4-pack0-sealed1"></a>rounds-online | 6 | 4 | 16 | mean | 8 |
| <a id="store-t5-n9-f4-batch4-pack0-sealed1"></a>store | 293 kB | 293 kB | 293 kB | mean | 3 |
| <a id="verify-bytes-t5-n9-f4-batch4-pack0-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n9-f4-batch4-pack0-sealed1"></a>verify-time | 203 µs | 202 µs | 204 µs | median | 992 |
| <a id="void-t5-n9-f4-batch4-pack0-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t5-n9-f4-batch4-pack0-sealed1"></a>wall | 177 ms | 153 ms | 352 ms | median | 8 |
| <a id="wall-first-t5-n9-f4-batch4-pack0-sealed1"></a>wall-first | 512 ms | 504 ms | 516 ms | median | 3 |
| <a id="wall-offline-t5-n9-f4-batch4-pack0-sealed1"></a>wall-offline | 169 ms | 146 ms | 336 ms | median | 8 |
| <a id="wall-online-t5-n9-f4-batch4-pack0-sealed1"></a>wall-online | 8.39 ms | 7.24 ms | 16 ms | median | 8 |

<a id="t7-n10-f4-batch32-pack0-sealed1"></a>

## t = 7, n = 10, f = 4, batch = 32, pack = 0, sealed = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f4-batch32-pack0-sealed1"></a>accept | 0.51 | 0.406 | 0.625 | mean | 96 |
| <a id="bytes-first-t7-n10-f4-batch32-pack0-sealed1"></a>bytes-first | 22 MB | 22 MB | 22 MB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f4-batch32-pack0-sealed1"></a>bytes-keygen | 581 kB | 581 kB | 581 kB | mean | 3 |
| <a id="bytes-later-t7-n10-f4-batch32-pack0-sealed1"></a>bytes-later | 1.35 MB | 1.1 MB | 1.69 MB | mean | 49 |
| <a id="bytes-offline-t7-n10-f4-batch32-pack0-sealed1"></a>bytes-offline | 1.35 MB | 1.1 MB | 1.69 MB | mean | 49 |
| <a id="bytes-online-t7-n10-f4-batch32-pack0-sealed1"></a>bytes-online | 22.9 kB | 18.7 kB | 28.7 kB | mean | 49 |
| <a id="bytes-reshare-t7-n10-f4-batch32-pack0-sealed1"></a>bytes-reshare | 128 kB | 128 kB | 128 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t7-n10-f4-batch32-pack0-sealed1"></a>coordinator-bytes-keygen | 6.01 MB | 6.01 MB | 6.01 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f4-batch32-pack0-sealed1"></a>coordinator-bytes-later | 11.7 MB | 9.56 MB | 14.7 MB | mean | 49 |
| <a id="coordinator-bytes-offline-t7-n10-f4-batch32-pack0-sealed1"></a>coordinator-bytes-offline | 11.6 MB | 9.51 MB | 14.6 MB | mean | 49 |
| <a id="coordinator-bytes-online-t7-n10-f4-batch32-pack0-sealed1"></a>coordinator-bytes-online | 64.8 kB | 52.9 kB | 81.4 kB | mean | 49 |
| <a id="coordinator-bytes-reshare-t7-n10-f4-batch32-pack0-sealed1"></a>coordinator-bytes-reshare | 1.77 MB | 1.77 MB | 1.77 MB | mean | 3 |
| <a id="cpu-coordinator-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-coordinator | 140 ms | 126 ms | 158 ms | median | 49 |
| <a id="cpu-coordinator-keygen-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-coordinator-keygen | 34.5 ms | 34.2 ms | 34.6 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-coordinator-offline | 133 ms | 120 ms | 151 ms | median | 49 |
| <a id="cpu-coordinator-online-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-coordinator-online | 6.3 ms | 5.69 ms | 6.99 ms | median | 49 |
| <a id="cpu-coordinator-reshare-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-coordinator-reshare | 6.24 ms | 6.08 ms | 6.4 ms | median | 3 |
| <a id="cpu-party-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-party | 119 ms | 106 ms | 131 ms | median | 49 |
| <a id="cpu-party-keygen-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-party-keygen | 49.5 ms | 49.4 ms | 49.5 ms | median | 3 |
| <a id="cpu-party-mean-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-party-mean | 113 ms | 102 ms | 126 ms | median | 49 |
| <a id="cpu-party-mean-keygen-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-party-mean-keygen | 45.1 ms | 45 ms | 45.2 ms | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-party-mean-offline | 109 ms | 97.6 ms | 121 ms | median | 49 |
| <a id="cpu-party-mean-online-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-party-mean-online | 6.02 ms | 5.41 ms | 6.73 ms | median | 49 |
| <a id="cpu-party-mean-reshare-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-party-mean-reshare | 7.72 ms | 7.7 ms | 7.8 ms | median | 3 |
| <a id="cpu-party-offline-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-party-offline | 113 ms | 101 ms | 126 ms | median | 49 |
| <a id="cpu-party-online-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-party-online | 6.1 ms | 5.47 ms | 6.83 ms | median | 49 |
| <a id="cpu-party-reshare-t7-n10-f4-batch32-pack0-sealed1"></a>cpu-party-reshare | 9.03 ms | 8.99 ms | 9.08 ms | median | 3 |
| <a id="in-bytes-keygen-t7-n10-f4-batch32-pack0-sealed1"></a>in-bytes-keygen | 606 kB | 606 kB | 606 kB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f4-batch32-pack0-sealed1"></a>in-bytes-later | 1.3 MB | 1.06 MB | 1.64 MB | mean | 49 |
| <a id="in-bytes-offline-t7-n10-f4-batch32-pack0-sealed1"></a>in-bytes-offline | 1.29 MB | 1.06 MB | 1.63 MB | mean | 49 |
| <a id="in-bytes-online-t7-n10-f4-batch32-pack0-sealed1"></a>in-bytes-online | 9.26 kB | 7.56 kB | 11.6 kB | mean | 49 |
| <a id="in-bytes-reshare-t7-n10-f4-batch32-pack0-sealed1"></a>in-bytes-reshare | 152 kB | 152 kB | 152 kB | mean | 3 |
| <a id="rounds-keygen-t7-n10-f4-batch32-pack0-sealed1"></a>rounds-keygen | 32 | 32 | 32 | mean | 3 |
| <a id="rounds-offline-t7-n10-f4-batch32-pack0-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t7-n10-f4-batch32-pack0-sealed1"></a>rounds-online | 7.84 | 6.4 | 9.85 | mean | 49 |
| <a id="rounds-reshare-t7-n10-f4-batch32-pack0-sealed1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t7-n10-f4-batch32-pack0-sealed1"></a>store | 1.77 MB | 1.77 MB | 1.77 MB | mean | 3 |
| <a id="verify-bytes-t7-n10-f4-batch32-pack0-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f4-batch32-pack0-sealed1"></a>verify-time | 205 µs | 204 µs | 212 µs | median | 992 |
| <a id="void-t7-n10-f4-batch32-pack0-sealed1"></a>void | 0 | 0 | 0 | mean | 96 |
| <a id="wall-t7-n10-f4-batch32-pack0-sealed1"></a>wall | 264 ms | 236 ms | 296 ms | median | 49 |
| <a id="wall-first-t7-n10-f4-batch32-pack0-sealed1"></a>wall-first | 4.06 s | 4.01 s | 4.07 s | median | 3 |
| <a id="wall-keygen-t7-n10-f4-batch32-pack0-sealed1"></a>wall-keygen | 85.1 ms | 84.7 ms | 85.5 ms | median | 3 |
| <a id="wall-offline-t7-n10-f4-batch32-pack0-sealed1"></a>wall-offline | 251 ms | 225 ms | 282 ms | median | 49 |
| <a id="wall-online-t7-n10-f4-batch32-pack0-sealed1"></a>wall-online | 12.6 ms | 11.3 ms | 14.1 ms | median | 49 |
| <a id="wall-reshare-t7-n10-f4-batch32-pack0-sealed1"></a>wall-reshare | 15.9 ms | 15.8 ms | 16.4 ms | median | 3 |

<a id="t7-n10-f4-batch4-pack0-sealed1"></a>

## t = 7, n = 10, f = 4, batch = 4, pack = 0, sealed = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f4-batch4-pack0-sealed1"></a>accept | 0.75 | 0.5 | 1 | mean | 12 |
| <a id="bytes-first-t7-n10-f4-batch4-pack0-sealed1"></a>bytes-first | 2.88 MB | 2.88 MB | 2.88 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f4-batch4-pack0-sealed1"></a>bytes-later | 961 kB | 721 kB | 1.44 MB | mean | 9 |
| <a id="bytes-offline-t7-n10-f4-batch4-pack0-sealed1"></a>bytes-offline | 961 kB | 721 kB | 1.44 MB | mean | 9 |
| <a id="bytes-online-t7-n10-f4-batch4-pack0-sealed1"></a>bytes-online | 15.6 kB | 11.7 kB | 23.3 kB | mean | 9 |
| <a id="coordinator-bytes-later-t7-n10-f4-batch4-pack0-sealed1"></a>coordinator-bytes-later | 8.47 MB | 6.36 MB | 12.7 MB | mean | 9 |
| <a id="coordinator-bytes-offline-t7-n10-f4-batch4-pack0-sealed1"></a>coordinator-bytes-offline | 8.43 MB | 6.32 MB | 12.6 MB | mean | 9 |
| <a id="coordinator-bytes-online-t7-n10-f4-batch4-pack0-sealed1"></a>coordinator-bytes-online | 44.1 kB | 33.1 kB | 66.2 kB | mean | 9 |
| <a id="cpu-coordinator-t7-n10-f4-batch4-pack0-sealed1"></a>cpu-coordinator | 96.9 ms | 81.9 ms | 120 ms | median | 9 |
| <a id="cpu-coordinator-offline-t7-n10-f4-batch4-pack0-sealed1"></a>cpu-coordinator-offline | 92.7 ms | 78.1 ms | 115 ms | median | 9 |
| <a id="cpu-coordinator-online-t7-n10-f4-batch4-pack0-sealed1"></a>cpu-coordinator-online | 4.25 ms | 3.8 ms | 5.45 ms | median | 9 |
| <a id="cpu-party-t7-n10-f4-batch4-pack0-sealed1"></a>cpu-party | 77.5 ms | 69 ms | 96.8 ms | median | 9 |
| <a id="cpu-party-mean-t7-n10-f4-batch4-pack0-sealed1"></a>cpu-party-mean | 75.7 ms | 66.2 ms | 93.8 ms | median | 9 |
| <a id="cpu-party-mean-offline-t7-n10-f4-batch4-pack0-sealed1"></a>cpu-party-mean-offline | 72.6 ms | 63.4 ms | 89.9 ms | median | 9 |
| <a id="cpu-party-mean-online-t7-n10-f4-batch4-pack0-sealed1"></a>cpu-party-mean-online | 4.03 ms | 3.5 ms | 5.04 ms | median | 9 |
| <a id="cpu-party-offline-t7-n10-f4-batch4-pack0-sealed1"></a>cpu-party-offline | 74.9 ms | 66.3 ms | 92.5 ms | median | 9 |
| <a id="cpu-party-online-t7-n10-f4-batch4-pack0-sealed1"></a>cpu-party-online | 4.24 ms | 3.63 ms | 5.41 ms | median | 9 |
| <a id="in-bytes-later-t7-n10-f4-batch4-pack0-sealed1"></a>in-bytes-later | 943 kB | 707 kB | 1.41 MB | mean | 9 |
| <a id="in-bytes-offline-t7-n10-f4-batch4-pack0-sealed1"></a>in-bytes-offline | 937 kB | 703 kB | 1.41 MB | mean | 9 |
| <a id="in-bytes-online-t7-n10-f4-batch4-pack0-sealed1"></a>in-bytes-online | 6.3 kB | 4.73 kB | 9.45 kB | mean | 9 |
| <a id="rounds-offline-t7-n10-f4-batch4-pack0-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t7-n10-f4-batch4-pack0-sealed1"></a>rounds-online | 5.33 | 4 | 8 | mean | 9 |
| <a id="store-t7-n10-f4-batch4-pack0-sealed1"></a>store | 295 kB | 295 kB | 295 kB | mean | 3 |
| <a id="verify-bytes-t7-n10-f4-batch4-pack0-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f4-batch4-pack0-sealed1"></a>verify-time | 206 µs | 203 µs | 214 µs | median | 992 |
| <a id="void-t7-n10-f4-batch4-pack0-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t7-n10-f4-batch4-pack0-sealed1"></a>wall | 177 ms | 154 ms | 221 ms | median | 9 |
| <a id="wall-first-t7-n10-f4-batch4-pack0-sealed1"></a>wall-first | 507 ms | 505 ms | 510 ms | median | 3 |
| <a id="wall-offline-t7-n10-f4-batch4-pack0-sealed1"></a>wall-offline | 169 ms | 146 ms | 210 ms | median | 9 |
| <a id="wall-online-t7-n10-f4-batch4-pack0-sealed1"></a>wall-online | 8.57 ms | 7.48 ms | 11 ms | median | 9 |

<a id="t9-n25-f8-batch32-pack5-sealed1"></a>

## t = 9, n = 25, f = 8, batch = 32, pack = 5, sealed = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n25-f8-batch32-pack5-sealed1"></a>accept | 0.615 | 0.5 | 0.688 | mean | 96 |
| <a id="bytes-first-t9-n25-f8-batch32-pack5-sealed1"></a>bytes-first | 7.04 MB | 7.04 MB | 7.04 MB | mean | 3 |
| <a id="bytes-keygen-t9-n25-f8-batch32-pack5-sealed1"></a>bytes-keygen | 989 kB | 744 kB | 1.48 MB | mean | 3 |
| <a id="bytes-later-t9-n25-f8-batch32-pack5-sealed1"></a>bytes-later | 358 kB | 320 kB | 440 kB | mean | 59 |
| <a id="bytes-offline-t9-n25-f8-batch32-pack5-sealed1"></a>bytes-offline | 358 kB | 320 kB | 440 kB | mean | 59 |
| <a id="bytes-online-t9-n25-f8-batch32-pack5-sealed1"></a>bytes-online | 19.1 kB | 17 kB | 23.4 kB | mean | 59 |
| <a id="bytes-reshare-t9-n25-f8-batch32-pack5-sealed1"></a>bytes-reshare | 741 kB | 741 kB | 741 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t9-n25-f8-batch32-pack5-sealed1"></a>coordinator-bytes-keygen | 23.6 MB | 18 MB | 34.7 MB | mean | 3 |
| <a id="coordinator-bytes-later-t9-n25-f8-batch32-pack5-sealed1"></a>coordinator-bytes-later | 7.56 MB | 6.76 MB | 9.29 MB | mean | 59 |
| <a id="coordinator-bytes-offline-t9-n25-f8-batch32-pack5-sealed1"></a>coordinator-bytes-offline | 7.49 MB | 6.69 MB | 9.2 MB | mean | 59 |
| <a id="coordinator-bytes-online-t9-n25-f8-batch32-pack5-sealed1"></a>coordinator-bytes-online | 69.9 kB | 62.5 kB | 85.9 kB | mean | 59 |
| <a id="coordinator-bytes-reshare-t9-n25-f8-batch32-pack5-sealed1"></a>coordinator-bytes-reshare | 10.1 MB | 10.1 MB | 10.1 MB | mean | 3 |
| <a id="cpu-coordinator-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-coordinator | 137 ms | 131 ms | 157 ms | median | 59 |
| <a id="cpu-coordinator-keygen-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-coordinator-keygen | 75.1 ms | 74 ms | 112 ms | median | 3 |
| <a id="cpu-coordinator-offline-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-coordinator-offline | 132 ms | 126 ms | 151 ms | median | 59 |
| <a id="cpu-coordinator-online-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-coordinator-online | 4.92 ms | 4.86 ms | 5.65 ms | median | 59 |
| <a id="cpu-coordinator-reshare-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-coordinator-reshare | 34.1 ms | 34 ms | 34.4 ms | median | 3 |
| <a id="cpu-party-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-party | 52.9 ms | 52 ms | 61.8 ms | median | 59 |
| <a id="cpu-party-keygen-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-party-keygen | 68.1 ms | 66.6 ms | 98.1 ms | median | 3 |
| <a id="cpu-party-mean-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-party-mean | 44.7 ms | 43.6 ms | 51.6 ms | median | 59 |
| <a id="cpu-party-mean-keygen-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-party-mean-keygen | 52.2 ms | 51.9 ms | 76.3 ms | median | 3 |
| <a id="cpu-party-mean-offline-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-party-mean-offline | 43 ms | 41.9 ms | 49.7 ms | median | 59 |
| <a id="cpu-party-mean-online-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-party-mean-online | 4.65 ms | 4.55 ms | 5.35 ms | median | 59 |
| <a id="cpu-party-mean-reshare-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-party-mean-reshare | 18.1 ms | 18.1 ms | 18.2 ms | median | 3 |
| <a id="cpu-party-offline-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-party-offline | 49.5 ms | 48.4 ms | 57.3 ms | median | 59 |
| <a id="cpu-party-online-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-party-online | 4.85 ms | 4.75 ms | 5.49 ms | median | 59 |
| <a id="cpu-party-reshare-t9-n25-f8-batch32-pack5-sealed1"></a>cpu-party-reshare | 19.8 ms | 19.7 ms | 20.2 ms | median | 3 |
| <a id="in-bytes-keygen-t9-n25-f8-batch32-pack5-sealed1"></a>in-bytes-keygen | 985 kB | 752 kB | 1.45 MB | mean | 3 |
| <a id="in-bytes-later-t9-n25-f8-batch32-pack5-sealed1"></a>in-bytes-later | 324 kB | 290 kB | 399 kB | mean | 59 |
| <a id="in-bytes-offline-t9-n25-f8-batch32-pack5-sealed1"></a>in-bytes-offline | 317 kB | 283 kB | 389 kB | mean | 59 |
| <a id="in-bytes-online-t9-n25-f8-batch32-pack5-sealed1"></a>in-bytes-online | 7.76 kB | 6.94 kB | 9.54 kB | mean | 59 |
| <a id="in-bytes-reshare-t9-n25-f8-batch32-pack5-sealed1"></a>in-bytes-reshare | 499 kB | 499 kB | 499 kB | mean | 3 |
| <a id="rounds-keygen-t9-n25-f8-batch32-pack5-sealed1"></a>rounds-keygen | 41 | 32 | 59 | mean | 3 |
| <a id="rounds-offline-t9-n25-f8-batch32-pack5-sealed1"></a>rounds-offline | 21 | 21 | 21 | mean | 3 |
| <a id="rounds-online-t9-n25-f8-batch32-pack5-sealed1"></a>rounds-online | 6.51 | 5.82 | 8 | mean | 59 |
| <a id="rounds-online-p90-t9-n25-f8-batch32-pack5-sealed1"></a>rounds-online-p90 | 12 | 4 | 16 | p90 | 59 |
| <a id="rounds-reshare-t9-n25-f8-batch32-pack5-sealed1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t9-n25-f8-batch32-pack5-sealed1"></a>store | 1.8 MB | 1.8 MB | 1.8 MB | mean | 3 |
| <a id="verify-bytes-t9-n25-f8-batch32-pack5-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n25-f8-batch32-pack5-sealed1"></a>verify-time | 202 µs | 202 µs | 203 µs | median | 992 |
| <a id="void-t9-n25-f8-batch32-pack5-sealed1"></a>void | 0 | 0 | 0 | mean | 96 |
| <a id="wall-t9-n25-f8-batch32-pack5-sealed1"></a>wall | 193 ms | 186 ms | 224 ms | median | 59 |
| <a id="wall-first-t9-n25-f8-batch32-pack5-sealed1"></a>wall-first | 3.86 s | 3.79 s | 3.87 s | median | 3 |
| <a id="wall-keygen-t9-n25-f8-batch32-pack5-sealed1"></a>wall-keygen | 147 ms | 145 ms | 216 ms | median | 3 |
| <a id="wall-offline-t9-n25-f8-batch32-pack5-sealed1"></a>wall-offline | 184 ms | 176 ms | 213 ms | median | 59 |
| <a id="wall-online-t9-n25-f8-batch32-pack5-sealed1"></a>wall-online | 9.87 ms | 9.71 ms | 11.3 ms | median | 59 |
| <a id="wall-online-p90-t9-n25-f8-batch32-pack5-sealed1"></a>wall-online-p90 | 19.5 ms | 6.61 ms | 26.2 ms | p90 | 59 |
| <a id="wall-reshare-t9-n25-f8-batch32-pack5-sealed1"></a>wall-reshare | 57.8 ms | 57.6 ms | 58.6 ms | median | 3 |

<a id="t9-n25-f8-batch4-pack5-sealed1"></a>

## t = 9, n = 25, f = 8, batch = 4, pack = 5, sealed = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n25-f8-batch4-pack5-sealed1"></a>accept | 0.75 | 0.5 | 1 | mean | 12 |
| <a id="bytes-first-t9-n25-f8-batch4-pack5-sealed1"></a>bytes-first | 1.07 MB | 1.07 MB | 1.07 MB | mean | 3 |
| <a id="bytes-later-t9-n25-f8-batch4-pack5-sealed1"></a>bytes-later | 355 kB | 266 kB | 533 kB | mean | 9 |
| <a id="bytes-offline-t9-n25-f8-batch4-pack5-sealed1"></a>bytes-offline | 355 kB | 266 kB | 533 kB | mean | 9 |
| <a id="bytes-online-t9-n25-f8-batch4-pack5-sealed1"></a>bytes-online | 15.6 kB | 11.7 kB | 23.4 kB | mean | 9 |
| <a id="coordinator-bytes-later-t9-n25-f8-batch4-pack5-sealed1"></a>coordinator-bytes-later | 7.64 MB | 5.73 MB | 11.5 MB | mean | 9 |
| <a id="coordinator-bytes-offline-t9-n25-f8-batch4-pack5-sealed1"></a>coordinator-bytes-offline | 7.58 MB | 5.69 MB | 11.4 MB | mean | 9 |
| <a id="coordinator-bytes-online-t9-n25-f8-batch4-pack5-sealed1"></a>coordinator-bytes-online | 57.3 kB | 42.9 kB | 85.9 kB | mean | 9 |
| <a id="cpu-coordinator-t9-n25-f8-batch4-pack5-sealed1"></a>cpu-coordinator | 156 ms | 134 ms | 224 ms | median | 9 |
| <a id="cpu-coordinator-offline-t9-n25-f8-batch4-pack5-sealed1"></a>cpu-coordinator-offline | 152 ms | 130 ms | 219 ms | median | 9 |
| <a id="cpu-coordinator-online-t9-n25-f8-batch4-pack5-sealed1"></a>cpu-coordinator-online | 4.29 ms | 3.78 ms | 5.31 ms | median | 9 |
| <a id="cpu-party-t9-n25-f8-batch4-pack5-sealed1"></a>cpu-party | 62.5 ms | 54.1 ms | 76.3 ms | median | 9 |
| <a id="cpu-party-mean-t9-n25-f8-batch4-pack5-sealed1"></a>cpu-party-mean | 51.9 ms | 45.3 ms | 64.3 ms | median | 9 |
| <a id="cpu-party-mean-offline-t9-n25-f8-batch4-pack5-sealed1"></a>cpu-party-mean-offline | 50.4 ms | 44 ms | 62.4 ms | median | 9 |
| <a id="cpu-party-mean-online-t9-n25-f8-batch4-pack5-sealed1"></a>cpu-party-mean-online | 4.13 ms | 3.56 ms | 5.1 ms | median | 9 |
| <a id="cpu-party-offline-t9-n25-f8-batch4-pack5-sealed1"></a>cpu-party-offline | 60.5 ms | 51.7 ms | 72.9 ms | median | 9 |
| <a id="cpu-party-online-t9-n25-f8-batch4-pack5-sealed1"></a>cpu-party-online | 4.52 ms | 3.77 ms | 5.34 ms | median | 9 |
| <a id="in-bytes-later-t9-n25-f8-batch4-pack5-sealed1"></a>in-bytes-later | 337 kB | 253 kB | 505 kB | mean | 9 |
| <a id="in-bytes-offline-t9-n25-f8-batch4-pack5-sealed1"></a>in-bytes-offline | 331 kB | 248 kB | 496 kB | mean | 9 |
| <a id="in-bytes-online-t9-n25-f8-batch4-pack5-sealed1"></a>in-bytes-online | 6.36 kB | 4.77 kB | 9.54 kB | mean | 9 |
| <a id="rounds-offline-t9-n25-f8-batch4-pack5-sealed1"></a>rounds-offline | 21 | 21 | 21 | mean | 3 |
| <a id="rounds-online-t9-n25-f8-batch4-pack5-sealed1"></a>rounds-online | 5.33 | 4 | 8 | mean | 9 |
| <a id="store-t9-n25-f8-batch4-pack5-sealed1"></a>store | 320 kB | 320 kB | 320 kB | mean | 3 |
| <a id="verify-bytes-t9-n25-f8-batch4-pack5-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n25-f8-batch4-pack5-sealed1"></a>verify-time | 202 µs | 202 µs | 203 µs | median | 992 |
| <a id="void-t9-n25-f8-batch4-pack5-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t9-n25-f8-batch4-pack5-sealed1"></a>wall | 225 ms | 192 ms | 305 ms | median | 9 |
| <a id="wall-first-t9-n25-f8-batch4-pack5-sealed1"></a>wall-first | 656 ms | 636 ms | 707 ms | median | 3 |
| <a id="wall-offline-t9-n25-f8-batch4-pack5-sealed1"></a>wall-offline | 216 ms | 185 ms | 295 ms | median | 9 |
| <a id="wall-online-t9-n25-f8-batch4-pack5-sealed1"></a>wall-online | 8.88 ms | 7.61 ms | 10.7 ms | median | 9 |

<a id="t17-n25-f12-batch32-pack0-sealed1"></a>

## t = 17, n = 25, f = 12, batch = 32, pack = 0, sealed = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f12-batch32-pack0-sealed1"></a>accept | 0.604 | 0.531 | 0.688 | mean | 96 |
| <a id="bytes-first-t17-n25-f12-batch32-pack0-sealed1"></a>bytes-first | 25.4 MB | 25.4 MB | 25.4 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f12-batch32-pack0-sealed1"></a>bytes-keygen | 694 kB | 694 kB | 694 kB | mean | 3 |
| <a id="bytes-later-t17-n25-f12-batch32-pack0-sealed1"></a>bytes-later | 1.32 MB | 1.16 MB | 1.5 MB | mean | 58 |
| <a id="bytes-offline-t17-n25-f12-batch32-pack0-sealed1"></a>bytes-offline | 1.32 MB | 1.16 MB | 1.5 MB | mean | 58 |
| <a id="bytes-online-t17-n25-f12-batch32-pack0-sealed1"></a>bytes-online | 19.3 kB | 16.2 kB | 22.4 kB | mean | 58 |
| <a id="bytes-reshare-t17-n25-f12-batch32-pack0-sealed1"></a>bytes-reshare | 189 kB | 189 kB | 189 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t17-n25-f12-batch32-pack0-sealed1"></a>coordinator-bytes-keygen | 19.1 MB | 19.1 MB | 19.1 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f12-batch32-pack0-sealed1"></a>coordinator-bytes-later | 31.9 MB | 28.1 MB | 36.3 MB | mean | 58 |
| <a id="coordinator-bytes-offline-t17-n25-f12-batch32-pack0-sealed1"></a>coordinator-bytes-offline | 31.8 MB | 27.9 MB | 36.2 MB | mean | 58 |
| <a id="coordinator-bytes-online-t17-n25-f12-batch32-pack0-sealed1"></a>coordinator-bytes-online | 137 kB | 115 kB | 159 kB | mean | 58 |
| <a id="coordinator-bytes-reshare-t17-n25-f12-batch32-pack0-sealed1"></a>coordinator-bytes-reshare | 7.12 MB | 7.12 MB | 7.12 MB | mean | 3 |
| <a id="cpu-coordinator-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-coordinator | 297 ms | 279 ms | 309 ms | median | 58 |
| <a id="cpu-coordinator-keygen-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-coordinator-keygen | 87.7 ms | 87.5 ms | 89.2 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-coordinator-offline | 291 ms | 274 ms | 303 ms | median | 58 |
| <a id="cpu-coordinator-online-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-coordinator-online | 5.92 ms | 5.33 ms | 6.23 ms | median | 58 |
| <a id="cpu-coordinator-reshare-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-coordinator-reshare | 21 ms | 20.7 ms | 21.4 ms | median | 3 |
| <a id="cpu-party-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-party | 123 ms | 114 ms | 132 ms | median | 58 |
| <a id="cpu-party-keygen-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-party-keygen | 69.5 ms | 69.1 ms | 70.5 ms | median | 3 |
| <a id="cpu-party-mean-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-party-mean | 117 ms | 108 ms | 124 ms | median | 58 |
| <a id="cpu-party-mean-keygen-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-party-mean-keygen | 67.8 ms | 67.6 ms | 68.2 ms | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-party-mean-offline | 113 ms | 105 ms | 120 ms | median | 58 |
| <a id="cpu-party-mean-online-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-party-mean-online | 5.56 ms | 5.08 ms | 5.86 ms | median | 58 |
| <a id="cpu-party-mean-reshare-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-party-mean-reshare | 17.6 ms | 17.5 ms | 17.7 ms | median | 3 |
| <a id="cpu-party-offline-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-party-offline | 119 ms | 110 ms | 128 ms | median | 58 |
| <a id="cpu-party-online-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-party-online | 5.95 ms | 5.89 ms | 6.15 ms | median | 58 |
| <a id="cpu-party-reshare-t17-n25-f12-batch32-pack0-sealed1"></a>cpu-party-reshare | 21 ms | 20.9 ms | 21.1 ms | median | 3 |
| <a id="in-bytes-keygen-t17-n25-f12-batch32-pack0-sealed1"></a>in-bytes-keygen | 763 kB | 763 kB | 763 kB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f12-batch32-pack0-sealed1"></a>in-bytes-later | 1.28 MB | 1.12 MB | 1.46 MB | mean | 58 |
| <a id="in-bytes-offline-t17-n25-f12-batch32-pack0-sealed1"></a>in-bytes-offline | 1.27 MB | 1.12 MB | 1.45 MB | mean | 58 |
| <a id="in-bytes-online-t17-n25-f12-batch32-pack0-sealed1"></a>in-bytes-online | 8.03 kB | 6.76 kB | 9.33 kB | mean | 58 |
| <a id="in-bytes-reshare-t17-n25-f12-batch32-pack0-sealed1"></a>in-bytes-reshare | 249 kB | 249 kB | 249 kB | mean | 3 |
| <a id="rounds-keygen-t17-n25-f12-batch32-pack0-sealed1"></a>rounds-keygen | 32 | 32 | 32 | mean | 3 |
| <a id="rounds-offline-t17-n25-f12-batch32-pack0-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t17-n25-f12-batch32-pack0-sealed1"></a>rounds-online | 6.48 | 5.45 | 7.53 | mean | 58 |
| <a id="rounds-online-p90-t17-n25-f12-batch32-pack0-sealed1"></a>rounds-online-p90 | 9.2 | 4 | 28 | p90 | 58 |
| <a id="rounds-reshare-t17-n25-f12-batch32-pack0-sealed1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t17-n25-f12-batch32-pack0-sealed1"></a>store | 1.81 MB | 1.81 MB | 1.81 MB | mean | 3 |
| <a id="verify-bytes-t17-n25-f12-batch32-pack0-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f12-batch32-pack0-sealed1"></a>verify-time | 203 µs | 202 µs | 204 µs | median | 992 |
| <a id="void-t17-n25-f12-batch32-pack0-sealed1"></a>void | 0.0208 | 0 | 0.0625 | mean | 96 |
| <a id="wall-t17-n25-f12-batch32-pack0-sealed1"></a>wall | 428 ms | 401 ms | 453 ms | median | 58 |
| <a id="wall-first-t17-n25-f12-batch32-pack0-sealed1"></a>wall-first | 7.92 s | 7.91 s | 7.95 s | median | 3 |
| <a id="wall-keygen-t17-n25-f12-batch32-pack0-sealed1"></a>wall-keygen | 163 ms | 161 ms | 165 ms | median | 3 |
| <a id="wall-offline-t17-n25-f12-batch32-pack0-sealed1"></a>wall-offline | 417 ms | 389 ms | 440 ms | median | 58 |
| <a id="wall-online-t17-n25-f12-batch32-pack0-sealed1"></a>wall-online | 11.9 ms | 11.5 ms | 12.5 ms | median | 58 |
| <a id="wall-online-p90-t17-n25-f12-batch32-pack0-sealed1"></a>wall-online-p90 | 20.6 ms | 7.31 ms | 48.4 ms | p90 | 58 |
| <a id="wall-reshare-t17-n25-f12-batch32-pack0-sealed1"></a>wall-reshare | 43.9 ms | 43.4 ms | 44.6 ms | median | 3 |

<a id="t17-n25-f12-batch4-pack0-sealed1"></a>

## t = 17, n = 25, f = 12, batch = 4, pack = 0, sealed = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f12-batch4-pack0-sealed1"></a>accept | 0.667 | 0.5 | 1 | mean | 12 |
| <a id="bytes-first-t17-n25-f12-batch4-pack0-sealed1"></a>bytes-first | 3.35 MB | 3.35 MB | 3.35 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f12-batch4-pack0-sealed1"></a>bytes-later | 1.26 MB | 837 kB | 1.67 MB | mean | 8 |
| <a id="bytes-offline-t17-n25-f12-batch4-pack0-sealed1"></a>bytes-offline | 1.26 MB | 837 kB | 1.67 MB | mean | 8 |
| <a id="bytes-online-t17-n25-f12-batch4-pack0-sealed1"></a>bytes-online | 16.4 kB | 11.9 kB | 23.8 kB | mean | 8 |
| <a id="coordinator-bytes-later-t17-n25-f12-batch4-pack0-sealed1"></a>coordinator-bytes-later | 31 MB | 20.7 MB | 41.3 MB | mean | 8 |
| <a id="coordinator-bytes-offline-t17-n25-f12-batch4-pack0-sealed1"></a>coordinator-bytes-offline | 30.9 MB | 20.6 MB | 41.2 MB | mean | 8 |
| <a id="coordinator-bytes-online-t17-n25-f12-batch4-pack0-sealed1"></a>coordinator-bytes-online | 116 kB | 84.3 kB | 169 kB | mean | 8 |
| <a id="cpu-coordinator-t17-n25-f12-batch4-pack0-sealed1"></a>cpu-coordinator | 349 ms | 261 ms | 433 ms | median | 8 |
| <a id="cpu-coordinator-offline-t17-n25-f12-batch4-pack0-sealed1"></a>cpu-coordinator-offline | 342 ms | 255 ms | 427 ms | median | 8 |
| <a id="cpu-coordinator-online-t17-n25-f12-batch4-pack0-sealed1"></a>cpu-coordinator-online | 5.2 ms | 4.34 ms | 6.12 ms | median | 8 |
| <a id="cpu-party-t17-n25-f12-batch4-pack0-sealed1"></a>cpu-party | 145 ms | 109 ms | 146 ms | median | 8 |
| <a id="cpu-party-mean-t17-n25-f12-batch4-pack0-sealed1"></a>cpu-party-mean | 138 ms | 104 ms | 138 ms | median | 8 |
| <a id="cpu-party-mean-offline-t17-n25-f12-batch4-pack0-sealed1"></a>cpu-party-mean-offline | 133 ms | 100 ms | 134 ms | median | 8 |
| <a id="cpu-party-mean-online-t17-n25-f12-batch4-pack0-sealed1"></a>cpu-party-mean-online | 4.87 ms | 4.05 ms | 5.71 ms | median | 8 |
| <a id="cpu-party-offline-t17-n25-f12-batch4-pack0-sealed1"></a>cpu-party-offline | 138 ms | 104 ms | 140 ms | median | 8 |
| <a id="cpu-party-online-t17-n25-f12-batch4-pack0-sealed1"></a>cpu-party-online | 4.96 ms | 4.15 ms | 5.86 ms | median | 8 |
| <a id="in-bytes-later-t17-n25-f12-batch4-pack0-sealed1"></a>in-bytes-later | 1.24 MB | 828 kB | 1.66 MB | mean | 8 |
| <a id="in-bytes-offline-t17-n25-f12-batch4-pack0-sealed1"></a>in-bytes-offline | 1.23 MB | 823 kB | 1.65 MB | mean | 8 |
| <a id="in-bytes-online-t17-n25-f12-batch4-pack0-sealed1"></a>in-bytes-online | 6.81 kB | 4.96 kB | 9.91 kB | mean | 8 |
| <a id="rounds-offline-t17-n25-f12-batch4-pack0-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t17-n25-f12-batch4-pack0-sealed1"></a>rounds-online | 5.5 | 4 | 8 | mean | 8 |
| <a id="store-t17-n25-f12-batch4-pack0-sealed1"></a>store | 321 kB | 321 kB | 321 kB | mean | 3 |
| <a id="verify-bytes-t17-n25-f12-batch4-pack0-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f12-batch4-pack0-sealed1"></a>verify-time | 203 µs | 202 µs | 203 µs | median | 992 |
| <a id="void-t17-n25-f12-batch4-pack0-sealed1"></a>void | 0.0833 | 0 | 0.25 | mean | 12 |
| <a id="wall-t17-n25-f12-batch4-pack0-sealed1"></a>wall | 505 ms | 378 ms | 594 ms | median | 8 |
| <a id="wall-first-t17-n25-f12-batch4-pack0-sealed1"></a>wall-first | 997 ms | 989 ms | 1.17 s | median | 3 |
| <a id="wall-offline-t17-n25-f12-batch4-pack0-sealed1"></a>wall-offline | 491 ms | 367 ms | 582 ms | median | 8 |
| <a id="wall-online-t17-n25-f12-batch4-pack0-sealed1"></a>wall-online | 10.3 ms | 8.61 ms | 12.1 ms | median | 8 |

<a id="t34-n100-f33-batch32-pack16-sealed1"></a>

## t = 34, n = 100, f = 33, batch = 32, pack = 16, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t34-n100-f33-batch32-pack16-sealed1"></a>accept | 0.531 | 0.469 | 0.594 | mean | 96 |
| <a id="bytes-first-t34-n100-f33-batch32-pack16-sealed1"></a>bytes-first | 3.56 MB | 3.56 MB | 3.56 MB | mean | 3 |
| <a id="bytes-keygen-t34-n100-f33-batch32-pack16-sealed1"></a>bytes-keygen | 1.05 MB | 1.05 MB | 1.05 MB | mean | 3 |
| <a id="bytes-later-t34-n100-f33-batch32-pack16-sealed1"></a>bytes-later | 210 kB | 188 kB | 238 kB | mean | 51 |
| <a id="bytes-offline-t34-n100-f33-batch32-pack16-sealed1"></a>bytes-offline | 210 kB | 188 kB | 238 kB | mean | 51 |
| <a id="bytes-online-t34-n100-f33-batch32-pack16-sealed1"></a>bytes-online | 22.9 kB | 20.7 kB | 25.4 kB | mean | 51 |
| <a id="bytes-reshare-t34-n100-f33-batch32-pack16-sealed1"></a>bytes-reshare | 2.92 MB | 2.92 MB | 2.92 MB | mean | 3 |
| <a id="coordinator-bytes-keygen-t34-n100-f33-batch32-pack16-sealed1"></a>coordinator-bytes-keygen | 114 MB | 114 MB | 114 MB | mean | 3 |
| <a id="coordinator-bytes-later-t34-n100-f33-batch32-pack16-sealed1"></a>coordinator-bytes-later | 15.5 MB | 13.9 MB | 17.5 MB | mean | 51 |
| <a id="coordinator-bytes-offline-t34-n100-f33-batch32-pack16-sealed1"></a>coordinator-bytes-offline | 15.2 MB | 13.6 MB | 17.2 MB | mean | 51 |
| <a id="coordinator-bytes-online-t34-n100-f33-batch32-pack16-sealed1"></a>coordinator-bytes-online | 339 kB | 306 kB | 376 kB | mean | 51 |
| <a id="coordinator-bytes-reshare-t34-n100-f33-batch32-pack16-sealed1"></a>coordinator-bytes-reshare | 141 MB | 141 MB | 141 MB | mean | 3 |
| <a id="cpu-coordinator-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-coordinator | 355 ms | 328 ms | 371 ms | median | 51 |
| <a id="cpu-coordinator-keygen-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-coordinator-keygen | 360 ms | 358 ms | 372 ms | median | 3 |
| <a id="cpu-coordinator-offline-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-coordinator-offline | 347 ms | 321 ms | 362 ms | median | 51 |
| <a id="cpu-coordinator-online-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-coordinator-online | 7.9 ms | 7.45 ms | 8.26 ms | median | 51 |
| <a id="cpu-coordinator-reshare-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-coordinator-reshare | 486 ms | 485 ms | 486 ms | median | 3 |
| <a id="cpu-party-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-party | 45.7 ms | 42.4 ms | 48.5 ms | median | 51 |
| <a id="cpu-party-keygen-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-party-keygen | 170 ms | 169 ms | 171 ms | median | 3 |
| <a id="cpu-party-mean-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-party-mean | 32.5 ms | 30.5 ms | 34.3 ms | median | 51 |
| <a id="cpu-party-mean-keygen-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-party-mean-keygen | 143 ms | 143 ms | 144 ms | median | 3 |
| <a id="cpu-party-mean-offline-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-party-mean-offline | 29.9 ms | 28.1 ms | 31.6 ms | median | 51 |
| <a id="cpu-party-mean-online-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-party-mean-online | 7.4 ms | 6.97 ms | 7.7 ms | median | 51 |
| <a id="cpu-party-mean-reshare-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-party-mean-reshare | 79.8 ms | 79.8 ms | 79.8 ms | median | 3 |
| <a id="cpu-party-offline-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-party-offline | 38.4 ms | 35.9 ms | 40.7 ms | median | 51 |
| <a id="cpu-party-online-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-party-online | 8.05 ms | 7.46 ms | 8.23 ms | median | 51 |
| <a id="cpu-party-reshare-t34-n100-f33-batch32-pack16-sealed1"></a>cpu-party-reshare | 85.3 ms | 85.2 ms | 85.3 ms | median | 3 |
| <a id="in-bytes-keygen-t34-n100-f33-batch32-pack16-sealed1"></a>in-bytes-keygen | 1.19 MB | 1.19 MB | 1.19 MB | mean | 3 |
| <a id="in-bytes-later-t34-n100-f33-batch32-pack16-sealed1"></a>in-bytes-later | 186 kB | 166 kB | 210 kB | mean | 51 |
| <a id="in-bytes-offline-t34-n100-f33-batch32-pack16-sealed1"></a>in-bytes-offline | 176 kB | 157 kB | 199 kB | mean | 51 |
| <a id="in-bytes-online-t34-n100-f33-batch32-pack16-sealed1"></a>in-bytes-online | 9.96 kB | 9.01 kB | 11.1 kB | mean | 51 |
| <a id="in-bytes-reshare-t34-n100-f33-batch32-pack16-sealed1"></a>in-bytes-reshare | 1.79 MB | 1.79 MB | 1.79 MB | mean | 3 |
| <a id="rounds-keygen-t34-n100-f33-batch32-pack16-sealed1"></a>rounds-keygen | 32 | 32 | 32 | mean | 3 |
| <a id="rounds-offline-t34-n100-f33-batch32-pack16-sealed1"></a>rounds-offline | 21 | 21 | 21 | mean | 3 |
| <a id="rounds-online-t34-n100-f33-batch32-pack16-sealed1"></a>rounds-online | 7.45 | 6.74 | 8.27 | mean | 51 |
| <a id="rounds-online-p90-t34-n100-f33-batch32-pack16-sealed1"></a>rounds-online-p90 | 12 | 4 | 24 | p90 | 51 |
| <a id="rounds-reshare-t34-n100-f33-batch32-pack16-sealed1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t34-n100-f33-batch32-pack16-sealed1"></a>store | 1.96 MB | 1.96 MB | 1.96 MB | mean | 3 |
| <a id="verify-bytes-t34-n100-f33-batch32-pack16-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t34-n100-f33-batch32-pack16-sealed1"></a>verify-time | 202 µs | 202 µs | 202 µs | median | 992 |
| <a id="void-t34-n100-f33-batch32-pack16-sealed1"></a>void | 0.0104 | 0 | 0.0312 | mean | 96 |
| <a id="wall-t34-n100-f33-batch32-pack16-sealed1"></a>wall | 409 ms | 377 ms | 426 ms | median | 51 |
| <a id="wall-first-t34-n100-f33-batch32-pack16-sealed1"></a>wall-first | 6.4 s | 6.36 s | 6.55 s | median | 3 |
| <a id="wall-keygen-t34-n100-f33-batch32-pack16-sealed1"></a>wall-keygen | 538 ms | 535 ms | 555 ms | median | 3 |
| <a id="wall-offline-t34-n100-f33-batch32-pack16-sealed1"></a>wall-offline | 392 ms | 362 ms | 409 ms | median | 51 |
| <a id="wall-online-t34-n100-f33-batch32-pack16-sealed1"></a>wall-online | 16.8 ms | 15.4 ms | 17 ms | median | 51 |
| <a id="wall-online-p90-t34-n100-f33-batch32-pack16-sealed1"></a>wall-online-p90 | 25.2 ms | 9.03 ms | 49.3 ms | p90 | 51 |
| <a id="wall-reshare-t34-n100-f33-batch32-pack16-sealed1"></a>wall-reshare | 598 ms | 597 ms | 598 ms | median | 3 |

<a id="t34-n100-f33-batch4-pack16-sealed1"></a>

## t = 34, n = 100, f = 33, batch = 4, pack = 16, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t34-n100-f33-batch4-pack16-sealed1"></a>accept | 0.75 | 0.75 | 0.75 | mean | 12 |
| <a id="bytes-first-t34-n100-f33-batch4-pack16-sealed1"></a>bytes-first | 712 kB | 712 kB | 712 kB | mean | 3 |
| <a id="bytes-later-t34-n100-f33-batch4-pack16-sealed1"></a>bytes-later | 237 kB | 237 kB | 237 kB | mean | 9 |
| <a id="bytes-offline-t34-n100-f33-batch4-pack16-sealed1"></a>bytes-offline | 237 kB | 237 kB | 237 kB | mean | 9 |
| <a id="bytes-online-t34-n100-f33-batch4-pack16-sealed1"></a>bytes-online | 16.4 kB | 16.4 kB | 16.4 kB | mean | 9 |
| <a id="coordinator-bytes-later-t34-n100-f33-batch4-pack16-sealed1"></a>coordinator-bytes-later | 20.6 MB | 20.6 MB | 20.6 MB | mean | 9 |
| <a id="coordinator-bytes-offline-t34-n100-f33-batch4-pack16-sealed1"></a>coordinator-bytes-offline | 20.3 MB | 20.3 MB | 20.3 MB | mean | 9 |
| <a id="coordinator-bytes-online-t34-n100-f33-batch4-pack16-sealed1"></a>coordinator-bytes-online | 242 kB | 242 kB | 242 kB | mean | 9 |
| <a id="cpu-coordinator-t34-n100-f33-batch4-pack16-sealed1"></a>cpu-coordinator | 426 ms | 426 ms | 430 ms | median | 9 |
| <a id="cpu-coordinator-offline-t34-n100-f33-batch4-pack16-sealed1"></a>cpu-coordinator-offline | 421 ms | 420 ms | 425 ms | median | 9 |
| <a id="cpu-coordinator-online-t34-n100-f33-batch4-pack16-sealed1"></a>cpu-coordinator-online | 5.57 ms | 5.56 ms | 5.6 ms | median | 9 |
| <a id="cpu-party-t34-n100-f33-batch4-pack16-sealed1"></a>cpu-party | 56.1 ms | 55.9 ms | 56.8 ms | median | 9 |
| <a id="cpu-party-mean-t34-n100-f33-batch4-pack16-sealed1"></a>cpu-party-mean | 44 ms | 44 ms | 44 ms | median | 9 |
| <a id="cpu-party-mean-offline-t34-n100-f33-batch4-pack16-sealed1"></a>cpu-party-mean-offline | 42.2 ms | 42.1 ms | 42.2 ms | median | 9 |
| <a id="cpu-party-mean-online-t34-n100-f33-batch4-pack16-sealed1"></a>cpu-party-mean-online | 5.15 ms | 5.14 ms | 5.16 ms | median | 9 |
| <a id="cpu-party-offline-t34-n100-f33-batch4-pack16-sealed1"></a>cpu-party-offline | 52.2 ms | 51.5 ms | 52.4 ms | median | 9 |
| <a id="cpu-party-online-t34-n100-f33-batch4-pack16-sealed1"></a>cpu-party-online | 5.42 ms | 5.39 ms | 5.42 ms | median | 9 |
| <a id="in-bytes-later-t34-n100-f33-batch4-pack16-sealed1"></a>in-bytes-later | 247 kB | 247 kB | 247 kB | mean | 9 |
| <a id="in-bytes-offline-t34-n100-f33-batch4-pack16-sealed1"></a>in-bytes-offline | 240 kB | 240 kB | 240 kB | mean | 9 |
| <a id="in-bytes-online-t34-n100-f33-batch4-pack16-sealed1"></a>in-bytes-online | 7.13 kB | 7.13 kB | 7.13 kB | mean | 9 |
| <a id="rounds-offline-t34-n100-f33-batch4-pack16-sealed1"></a>rounds-offline | 21 | 21 | 21 | mean | 3 |
| <a id="rounds-online-t34-n100-f33-batch4-pack16-sealed1"></a>rounds-online | 5.33 | 5.33 | 5.33 | mean | 9 |
| <a id="store-t34-n100-f33-batch4-pack16-sealed1"></a>store | 447 kB | 447 kB | 447 kB | mean | 3 |
| <a id="verify-bytes-t34-n100-f33-batch4-pack16-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t34-n100-f33-batch4-pack16-sealed1"></a>verify-time | 202 µs | 201 µs | 203 µs | median | 992 |
| <a id="void-t34-n100-f33-batch4-pack16-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t34-n100-f33-batch4-pack16-sealed1"></a>wall | 492 ms | 491 ms | 496 ms | median | 9 |
| <a id="wall-first-t34-n100-f33-batch4-pack16-sealed1"></a>wall-first | 1.45 s | 1.45 s | 1.46 s | median | 3 |
| <a id="wall-offline-t34-n100-f33-batch4-pack16-sealed1"></a>wall-offline | 481 ms | 480 ms | 485 ms | median | 9 |
| <a id="wall-online-t34-n100-f33-batch4-pack16-sealed1"></a>wall-online | 11.1 ms | 11 ms | 11.1 ms | median | 9 |

<a id="t67-n100-f49-batch32-pack0-sealed1"></a>

## t = 67, n = 100, f = 49, batch = 32, pack = 0, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f49-batch32-pack0-sealed1"></a>accept | 0.604 | 0.594 | 0.625 | mean | 96 |
| <a id="bytes-first-t67-n100-f49-batch32-pack0-sealed1"></a>bytes-first | 27.2 MB | 27.2 MB | 27.2 MB | mean | 3 |
| <a id="bytes-keygen-t67-n100-f49-batch32-pack0-sealed1"></a>bytes-keygen | 984 kB | 984 kB | 984 kB | mean | 3 |
| <a id="bytes-later-t67-n100-f49-batch32-pack0-sealed1"></a>bytes-later | 1.41 MB | 1.36 MB | 1.43 MB | mean | 58 |
| <a id="bytes-offline-t67-n100-f49-batch32-pack0-sealed1"></a>bytes-offline | 1.41 MB | 1.36 MB | 1.43 MB | mean | 58 |
| <a id="bytes-online-t67-n100-f49-batch32-pack0-sealed1"></a>bytes-online | 21.6 kB | 20.9 kB | 22 kB | mean | 58 |
| <a id="bytes-reshare-t67-n100-f49-batch32-pack0-sealed1"></a>bytes-reshare | 358 kB | 358 kB | 358 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t67-n100-f49-batch32-pack0-sealed1"></a>coordinator-bytes-keygen | 119 MB | 119 MB | 119 MB | mean | 3 |
| <a id="coordinator-bytes-later-t67-n100-f49-batch32-pack0-sealed1"></a>coordinator-bytes-later | 136 MB | 131 MB | 138 MB | mean | 58 |
| <a id="coordinator-bytes-offline-t67-n100-f49-batch32-pack0-sealed1"></a>coordinator-bytes-offline | 135 MB | 130 MB | 137 MB | mean | 58 |
| <a id="coordinator-bytes-online-t67-n100-f49-batch32-pack0-sealed1"></a>coordinator-bytes-online | 677 kB | 655 kB | 689 kB | mean | 58 |
| <a id="coordinator-bytes-reshare-t67-n100-f49-batch32-pack0-sealed1"></a>coordinator-bytes-reshare | 74.4 MB | 74.4 MB | 74.4 MB | mean | 3 |
| <a id="cpu-coordinator-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-coordinator | 1.17 s | 1.14 s | 1.17 s | median | 58 |
| <a id="cpu-coordinator-keygen-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-coordinator-keygen | 446 ms | 442 ms | 448 ms | median | 3 |
| <a id="cpu-coordinator-offline-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-coordinator-offline | 1.16 s | 1.14 s | 1.16 s | median | 58 |
| <a id="cpu-coordinator-online-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-coordinator-online | 9.58 ms | 9.45 ms | 9.61 ms | median | 58 |
| <a id="cpu-coordinator-reshare-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-coordinator-reshare | 196 ms | 195 ms | 197 ms | median | 3 |
| <a id="cpu-party-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-party | 258 ms | 243 ms | 272 ms | median | 58 |
| <a id="cpu-party-keygen-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-party-keygen | 212 ms | 209 ms | 220 ms | median | 3 |
| <a id="cpu-party-mean-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-party-mean | 214 ms | 209 ms | 214 ms | median | 58 |
| <a id="cpu-party-mean-keygen-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-party-mean-keygen | 199 ms | 198 ms | 200 ms | median | 3 |
| <a id="cpu-party-mean-offline-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-party-mean-offline | 208 ms | 204 ms | 209 ms | median | 58 |
| <a id="cpu-party-mean-online-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-party-mean-online | 8.29 ms | 8.12 ms | 8.29 ms | median | 58 |
| <a id="cpu-party-mean-reshare-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-party-mean-reshare | 77.1 ms | 77.1 ms | 77.3 ms | median | 3 |
| <a id="cpu-party-offline-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-party-offline | 258 ms | 239 ms | 268 ms | median | 58 |
| <a id="cpu-party-online-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-party-online | 8.68 ms | 8.5 ms | 8.7 ms | median | 58 |
| <a id="cpu-party-reshare-t67-n100-f49-batch32-pack0-sealed1"></a>cpu-party-reshare | 96.1 ms | 95.4 ms | 97.2 ms | median | 3 |
| <a id="in-bytes-keygen-t67-n100-f49-batch32-pack0-sealed1"></a>in-bytes-keygen | 1.19 MB | 1.19 MB | 1.19 MB | mean | 3 |
| <a id="in-bytes-later-t67-n100-f49-batch32-pack0-sealed1"></a>in-bytes-later | 1.37 MB | 1.33 MB | 1.4 MB | mean | 58 |
| <a id="in-bytes-offline-t67-n100-f49-batch32-pack0-sealed1"></a>in-bytes-offline | 1.36 MB | 1.32 MB | 1.39 MB | mean | 58 |
| <a id="in-bytes-online-t67-n100-f49-batch32-pack0-sealed1"></a>in-bytes-online | 10.1 kB | 9.77 kB | 10.3 kB | mean | 58 |
| <a id="in-bytes-reshare-t67-n100-f49-batch32-pack0-sealed1"></a>in-bytes-reshare | 596 kB | 596 kB | 596 kB | mean | 3 |
| <a id="rounds-keygen-t67-n100-f49-batch32-pack0-sealed1"></a>rounds-keygen | 32 | 32 | 32 | mean | 3 |
| <a id="rounds-offline-t67-n100-f49-batch32-pack0-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t67-n100-f49-batch32-pack0-sealed1"></a>rounds-online | 6.62 | 6.4 | 6.74 | mean | 58 |
| <a id="rounds-online-p90-t67-n100-f49-batch32-pack0-sealed1"></a>rounds-online-p90 | 12 | 4 | 16 | p90 | 58 |
| <a id="rounds-reshare-t67-n100-f49-batch32-pack0-sealed1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t67-n100-f49-batch32-pack0-sealed1"></a>store | 2.01 MB | 2.01 MB | 2.01 MB | mean | 3 |
| <a id="verify-bytes-t67-n100-f49-batch32-pack0-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f49-batch32-pack0-sealed1"></a>verify-time | 202 µs | 202 µs | 202 µs | median | 992 |
| <a id="void-t67-n100-f49-batch32-pack0-sealed1"></a>void | 0 | 0 | 0 | mean | 96 |
| <a id="wall-t67-n100-f49-batch32-pack0-sealed1"></a>wall | 1.44 s | 1.44 s | 1.45 s | median | 58 |
| <a id="wall-first-t67-n100-f49-batch32-pack0-sealed1"></a>wall-first | 27.5 s | 27.2 s | 28 s | median | 3 |
| <a id="wall-keygen-t67-n100-f49-batch32-pack0-sealed1"></a>wall-keygen | 670 ms | 666 ms | 682 ms | median | 3 |
| <a id="wall-offline-t67-n100-f49-batch32-pack0-sealed1"></a>wall-offline | 1.42 s | 1.42 s | 1.43 s | median | 58 |
| <a id="wall-online-t67-n100-f49-batch32-pack0-sealed1"></a>wall-online | 18.5 ms | 18.4 ms | 18.6 ms | median | 58 |
| <a id="wall-online-p90-t67-n100-f49-batch32-pack0-sealed1"></a>wall-online-p90 | 33.9 ms | 11.5 ms | 43.7 ms | p90 | 58 |
| <a id="wall-reshare-t67-n100-f49-batch32-pack0-sealed1"></a>wall-reshare | 300 ms | 299 ms | 303 ms | median | 3 |

<a id="t67-n100-f49-batch4-pack0-sealed1"></a>

## t = 67, n = 100, f = 49, batch = 4, pack = 0, sealed = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f49-batch4-pack0-sealed1"></a>accept | 0.583 | 0.5 | 0.75 | mean | 12 |
| <a id="bytes-first-t67-n100-f49-batch4-pack0-sealed1"></a>bytes-first | 3.66 MB | 3.66 MB | 3.66 MB | mean | 3 |
| <a id="bytes-later-t67-n100-f49-batch4-pack0-sealed1"></a>bytes-later | 1.57 MB | 1.22 MB | 1.83 MB | mean | 7 |
| <a id="bytes-offline-t67-n100-f49-batch4-pack0-sealed1"></a>bytes-offline | 1.57 MB | 1.22 MB | 1.83 MB | mean | 7 |
| <a id="bytes-online-t67-n100-f49-batch4-pack0-sealed1"></a>bytes-online | 22.4 kB | 17.4 kB | 26.1 kB | mean | 7 |
| <a id="coordinator-bytes-later-t67-n100-f49-batch4-pack0-sealed1"></a>coordinator-bytes-later | 155 MB | 121 MB | 181 MB | mean | 7 |
| <a id="coordinator-bytes-offline-t67-n100-f49-batch4-pack0-sealed1"></a>coordinator-bytes-offline | 155 MB | 120 MB | 181 MB | mean | 7 |
| <a id="coordinator-bytes-online-t67-n100-f49-batch4-pack0-sealed1"></a>coordinator-bytes-online | 701 kB | 545 kB | 818 kB | mean | 7 |
| <a id="cpu-coordinator-t67-n100-f49-batch4-pack0-sealed1"></a>cpu-coordinator | 1.4 s | 1.16 s | 1.4 s | median | 7 |
| <a id="cpu-coordinator-offline-t67-n100-f49-batch4-pack0-sealed1"></a>cpu-coordinator-offline | 1.37 s | 1.14 s | 1.38 s | median | 7 |
| <a id="cpu-coordinator-online-t67-n100-f49-batch4-pack0-sealed1"></a>cpu-coordinator-online | 11.8 ms | 9.74 ms | 19.6 ms | median | 7 |
| <a id="cpu-party-t67-n100-f49-batch4-pack0-sealed1"></a>cpu-party | 334 ms | 299 ms | 335 ms | median | 7 |
| <a id="cpu-party-mean-t67-n100-f49-batch4-pack0-sealed1"></a>cpu-party-mean | 275 ms | 229 ms | 276 ms | median | 7 |
| <a id="cpu-party-mean-offline-t67-n100-f49-batch4-pack0-sealed1"></a>cpu-party-mean-offline | 268 ms | 224 ms | 270 ms | median | 7 |
| <a id="cpu-party-mean-online-t67-n100-f49-batch4-pack0-sealed1"></a>cpu-party-mean-online | 9.85 ms | 8.23 ms | 9.92 ms | median | 7 |
| <a id="cpu-party-offline-t67-n100-f49-batch4-pack0-sealed1"></a>cpu-party-offline | 325 ms | 291 ms | 330 ms | median | 7 |
| <a id="cpu-party-online-t67-n100-f49-batch4-pack0-sealed1"></a>cpu-party-online | 10.3 ms | 8.6 ms | 10.3 ms | median | 7 |
| <a id="in-bytes-later-t67-n100-f49-batch4-pack0-sealed1"></a>in-bytes-later | 1.57 MB | 1.22 MB | 1.84 MB | mean | 7 |
| <a id="in-bytes-offline-t67-n100-f49-batch4-pack0-sealed1"></a>in-bytes-offline | 1.56 MB | 1.22 MB | 1.82 MB | mean | 7 |
| <a id="in-bytes-online-t67-n100-f49-batch4-pack0-sealed1"></a>in-bytes-online | 10.5 kB | 8.14 kB | 12.2 kB | mean | 7 |
| <a id="rounds-offline-t67-n100-f49-batch4-pack0-sealed1"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t67-n100-f49-batch4-pack0-sealed1"></a>rounds-online | 6.86 | 5.33 | 8 | mean | 7 |
| <a id="store-t67-n100-f49-batch4-pack0-sealed1"></a>store | 453 kB | 453 kB | 453 kB | mean | 3 |
| <a id="verify-bytes-t67-n100-f49-batch4-pack0-sealed1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f49-batch4-pack0-sealed1"></a>verify-time | 202 µs | 201 µs | 202 µs | median | 992 |
| <a id="void-t67-n100-f49-batch4-pack0-sealed1"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t67-n100-f49-batch4-pack0-sealed1"></a>wall | 1.8 s | 1.53 s | 1.81 s | median | 7 |
| <a id="wall-first-t67-n100-f49-batch4-pack0-sealed1"></a>wall-first | 3.57 s | 3.57 s | 3.66 s | median | 3 |
| <a id="wall-offline-t67-n100-f49-batch4-pack0-sealed1"></a>wall-offline | 1.78 s | 1.51 s | 1.78 s | median | 7 |
| <a id="wall-online-t67-n100-f49-batch4-pack0-sealed1"></a>wall-online | 23.5 ms | 19.1 ms | 30.6 ms | median | 7 |
