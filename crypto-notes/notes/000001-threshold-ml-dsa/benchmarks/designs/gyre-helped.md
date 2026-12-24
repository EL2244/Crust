# Measured costs: Helped Gyre

The bound on corrupt parties is that of the signers, and the helpers need an honest majority. The row store counts one copy of key and guard, where a party keeps two, and omits the names of past tasks (32 bytes per batch at a helper). With outside helpers it is a helper's store, about 3% above a signer's, and only a signer holds the pool. There the busiest party is a helper offline and in total, and a signer online. See the [page](../../ideas/test-opened/gyre-helped.md), [specification](../../specs/gyre-helped.md), [gyre-helped](../../code/gyre-helped).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *m*: helpers; *h*: the bound on corrupt helpers; *k*: values on each polynomial; *groups*: groups of k attempts in a batch; *keyless*: the helpers hold no key.

Costs of this design: *store-pool*: the attempts of one batch in a signer's memory, summed from their fields at four bytes a value; *void*: the share of prepared attempts that were void and met no message.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh gyre-helped 2-of-3` | measured, 8 | `3d6a7305fd70` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh gyre-helped 3-of-5` | measured, 8 | `3d6a7305fd70` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh gyre-helped 7-of-13` | measured, 8 | `3d6a7305fd70` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh gyre-helped 9-of-25` | measured, 8 | `3d6a7305fd70` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh gyre-helped 13-of-25` | measured, 8 | `3d6a7305fd70` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh gyre-helped 17-of-25` | measured, 8 | `3d6a7305fd70` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh gyre-helped 34-of-100` | measured, 8 | `3d6a7305fd70` |

<a id="t2-n3-f1-m3-h1-k1-groups32"></a>

## t = 2, n = 3, f = 1, m = 3, h = 1, k = 1, groups = 32

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-m3-h1-k1-groups32"></a>accept | 0.179 | 0.172 | 0.198 | mean | 352 |
| <a id="bytes-first-t2-n3-f1-m3-h1-k1-groups32"></a>bytes-first | 11.5 MB | 11.5 MB | 11.6 MB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-m3-h1-k1-groups32"></a>bytes-keygen | 102 kB | 102 kB | 102 kB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-m3-h1-k1-groups32"></a>bytes-later | 2.05 MB | 1.86 MB | 2.14 MB | mean | 63 |
| <a id="bytes-offline-t2-n3-f1-m3-h1-k1-groups32"></a>bytes-offline | 2 MB | 1.81 MB | 2.09 MB | mean | 63 |
| <a id="bytes-online-t2-n3-f1-m3-h1-k1-groups32"></a>bytes-online | 51.3 kB | 46.4 kB | 53.8 kB | mean | 63 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-m3-h1-k1-groups32"></a>coordinator-bytes-keygen | 345 kB | 345 kB | 345 kB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-m3-h1-k1-groups32"></a>coordinator-bytes-later | 5.95 MB | 5.38 MB | 6.19 MB | mean | 63 |
| <a id="coordinator-bytes-offline-t2-n3-f1-m3-h1-k1-groups32"></a>coordinator-bytes-offline | 5.85 MB | 5.29 MB | 6.09 MB | mean | 63 |
| <a id="coordinator-bytes-online-t2-n3-f1-m3-h1-k1-groups32"></a>coordinator-bytes-online | 101 kB | 91.3 kB | 107 kB | mean | 63 |
| <a id="cpu-coordinator-t2-n3-f1-m3-h1-k1-groups32"></a>cpu-coordinator | 26.9 ms | 25.2 ms | 27.3 ms | median | 63 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-m3-h1-k1-groups32"></a>cpu-coordinator-keygen | 1.46 ms | 1.43 ms | 1.46 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-m3-h1-k1-groups32"></a>cpu-coordinator-offline | 26.2 ms | 24.6 ms | 26.6 ms | median | 63 |
| <a id="cpu-coordinator-online-t2-n3-f1-m3-h1-k1-groups32"></a>cpu-coordinator-online | 671 µs | 631 µs | 674 µs | median | 63 |
| <a id="cpu-party-t2-n3-f1-m3-h1-k1-groups32"></a>cpu-party | 1.29 s | 1.21 s | 1.3 s | median | 63 |
| <a id="cpu-party-keygen-t2-n3-f1-m3-h1-k1-groups32"></a>cpu-party-keygen | 82.9 ms | 82.6 ms | 83.3 ms | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-m3-h1-k1-groups32"></a>cpu-party-mean | 1.28 s | 1.2 s | 1.29 s | median | 63 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-m3-h1-k1-groups32"></a>cpu-party-mean-keygen | 71.9 ms | 71.6 ms | 72.1 ms | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-m3-h1-k1-groups32"></a>cpu-party-mean-offline | 1.28 s | 1.2 s | 1.29 s | median | 63 |
| <a id="cpu-party-mean-online-t2-n3-f1-m3-h1-k1-groups32"></a>cpu-party-mean-online | 860 µs | 811 µs | 866 µs | median | 63 |
| <a id="cpu-party-offline-t2-n3-f1-m3-h1-k1-groups32"></a>cpu-party-offline | 1.29 s | 1.21 s | 1.3 s | median | 63 |
| <a id="cpu-party-online-t2-n3-f1-m3-h1-k1-groups32"></a>cpu-party-online | 878 µs | 827 µs | 885 µs | median | 63 |
| <a id="in-bytes-keygen-t2-n3-f1-m3-h1-k1-groups32"></a>in-bytes-keygen | 115 kB | 115 kB | 115 kB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-m3-h1-k1-groups32"></a>in-bytes-later | 2.01 MB | 1.81 MB | 2.09 MB | mean | 63 |
| <a id="in-bytes-offline-t2-n3-f1-m3-h1-k1-groups32"></a>in-bytes-offline | 1.95 MB | 1.77 MB | 2.04 MB | mean | 63 |
| <a id="in-bytes-online-t2-n3-f1-m3-h1-k1-groups32"></a>in-bytes-online | 50.7 kB | 45.6 kB | 53.3 kB | mean | 63 |
| <a id="rounds-keygen-t2-n3-f1-m3-h1-k1-groups32"></a>rounds-keygen | 55 | 55 | 55 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-m3-h1-k1-groups32"></a>rounds-offline | 36 | 36 | 36 | mean | 11 |
| <a id="rounds-online-t2-n3-f1-m3-h1-k1-groups32"></a>rounds-online | 12 | 10.9 | 12.5 | mean | 63 |
| <a id="rounds-online-p90-t2-n3-f1-m3-h1-k1-groups32"></a>rounds-online-p90 | 22.6 | 9 | 65 | p90 | 63 |
| <a id="store-t2-n3-f1-m3-h1-k1-groups32"></a>store | 81.4 kB | 81.4 kB | 81.4 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-m3-h1-k1-groups32"></a>store-pool | 723 kB | 723 kB | 723 kB | mean | 3 |
| <a id="verify-bytes-t2-n3-f1-m3-h1-k1-groups32"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-m3-h1-k1-groups32"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 992 |
| <a id="void-t2-n3-f1-m3-h1-k1-groups32"></a>void | 0.017 | 0.00781 | 0.0234 | mean | 352 |
| <a id="wall-t2-n3-f1-m3-h1-k1-groups32"></a>wall | 1.33 s | 1.24 s | 1.34 s | median | 63 |
| <a id="wall-first-t2-n3-f1-m3-h1-k1-groups32"></a>wall-first | 7.37 s | 7.37 s | 7.48 s | median | 3 |
| <a id="wall-keygen-t2-n3-f1-m3-h1-k1-groups32"></a>wall-keygen | 85.9 ms | 85.1 ms | 86 ms | median | 3 |
| <a id="wall-offline-t2-n3-f1-m3-h1-k1-groups32"></a>wall-offline | 1.33 s | 1.24 s | 1.34 s | median | 63 |
| <a id="wall-online-t2-n3-f1-m3-h1-k1-groups32"></a>wall-online | 1.56 ms | 1.47 ms | 1.57 ms | median | 63 |
| <a id="wall-online-p90-t2-n3-f1-m3-h1-k1-groups32"></a>wall-online-p90 | 2.76 ms | 1.11 ms | 7.9 ms | p90 | 63 |

<a id="t3-n5-f2-m5-h2-k1-groups32"></a>

## t = 3, n = 5, f = 2, m = 5, h = 2, k = 1, groups = 32

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-m5-h2-k1-groups32"></a>accept | 0.188 | 0.148 | 0.266 | mean | 288 |
| <a id="bytes-first-t3-n5-f2-m5-h2-k1-groups32"></a>bytes-first | 15.1 MB | 15.1 MB | 15.2 MB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-m5-h2-k1-groups32"></a>bytes-keygen | 172 kB | 172 kB | 172 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-m5-h2-k1-groups32"></a>bytes-later | 2.57 MB | 1.81 MB | 3.24 MB | mean | 54 |
| <a id="bytes-offline-t3-n5-f2-m5-h2-k1-groups32"></a>bytes-offline | 2.52 MB | 1.78 MB | 3.18 MB | mean | 54 |
| <a id="bytes-online-t3-n5-f2-m5-h2-k1-groups32"></a>bytes-online | 49.2 kB | 35.8 kB | 62 kB | mean | 54 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-m5-h2-k1-groups32"></a>coordinator-bytes-keygen | 1 MB | 1 MB | 1 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-m5-h2-k1-groups32"></a>coordinator-bytes-later | 12.5 MB | 8.81 MB | 15.8 MB | mean | 54 |
| <a id="coordinator-bytes-offline-t3-n5-f2-m5-h2-k1-groups32"></a>coordinator-bytes-offline | 12.3 MB | 8.71 MB | 15.6 MB | mean | 54 |
| <a id="coordinator-bytes-online-t3-n5-f2-m5-h2-k1-groups32"></a>coordinator-bytes-online | 146 kB | 104 kB | 185 kB | mean | 54 |
| <a id="cpu-coordinator-t3-n5-f2-m5-h2-k1-groups32"></a>cpu-coordinator | 37.5 ms | 32.1 ms | 43.1 ms | median | 54 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-m5-h2-k1-groups32"></a>cpu-coordinator-keygen | 2.73 ms | 2.72 ms | 2.98 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-m5-h2-k1-groups32"></a>cpu-coordinator-offline | 36.8 ms | 31.5 ms | 42.4 ms | median | 54 |
| <a id="cpu-coordinator-online-t3-n5-f2-m5-h2-k1-groups32"></a>cpu-coordinator-online | 677 µs | 596 µs | 768 µs | median | 54 |
| <a id="cpu-party-t3-n5-f2-m5-h2-k1-groups32"></a>cpu-party | 1.2 s | 1.02 s | 1.37 s | median | 54 |
| <a id="cpu-party-keygen-t3-n5-f2-m5-h2-k1-groups32"></a>cpu-party-keygen | 101 ms | 99.9 ms | 102 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-m5-h2-k1-groups32"></a>cpu-party-mean | 1.19 s | 1.01 s | 1.36 s | median | 54 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-m5-h2-k1-groups32"></a>cpu-party-mean-keygen | 99.5 ms | 99.3 ms | 101 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-m5-h2-k1-groups32"></a>cpu-party-mean-offline | 1.19 s | 1.01 s | 1.36 s | median | 54 |
| <a id="cpu-party-mean-online-t3-n5-f2-m5-h2-k1-groups32"></a>cpu-party-mean-online | 1.04 ms | 915 µs | 1.18 ms | median | 54 |
| <a id="cpu-party-offline-t3-n5-f2-m5-h2-k1-groups32"></a>cpu-party-offline | 1.2 s | 1.02 s | 1.37 s | median | 54 |
| <a id="cpu-party-online-t3-n5-f2-m5-h2-k1-groups32"></a>cpu-party-online | 1.07 ms | 937 µs | 1.21 ms | median | 54 |
| <a id="in-bytes-keygen-t3-n5-f2-m5-h2-k1-groups32"></a>in-bytes-keygen | 200 kB | 200 kB | 200 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-m5-h2-k1-groups32"></a>in-bytes-later | 2.52 MB | 1.78 MB | 3.19 MB | mean | 54 |
| <a id="in-bytes-offline-t3-n5-f2-m5-h2-k1-groups32"></a>in-bytes-offline | 2.47 MB | 1.75 MB | 3.13 MB | mean | 54 |
| <a id="in-bytes-online-t3-n5-f2-m5-h2-k1-groups32"></a>in-bytes-online | 48.5 kB | 34.7 kB | 61.7 kB | mean | 54 |
| <a id="rounds-keygen-t3-n5-f2-m5-h2-k1-groups32"></a>rounds-keygen | 55 | 55 | 55 | mean | 3 |
| <a id="rounds-offline-t3-n5-f2-m5-h2-k1-groups32"></a>rounds-offline | 36 | 36 | 36 | mean | 9 |
| <a id="rounds-online-t3-n5-f2-m5-h2-k1-groups32"></a>rounds-online | 11.5 | 8.53 | 14.4 | mean | 54 |
| <a id="rounds-online-p90-t3-n5-f2-m5-h2-k1-groups32"></a>rounds-online-p90 | 20.4 | 8 | 33 | p90 | 54 |
| <a id="store-t3-n5-f2-m5-h2-k1-groups32"></a>store | 120 kB | 120 kB | 120 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-m5-h2-k1-groups32"></a>store-pool | 717 kB | 702 kB | 724 kB | mean | 3 |
| <a id="verify-bytes-t3-n5-f2-m5-h2-k1-groups32"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-m5-h2-k1-groups32"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="void-t3-n5-f2-m5-h2-k1-groups32"></a>void | 0.0139 | 0 | 0.0312 | mean | 288 |
| <a id="wall-t3-n5-f2-m5-h2-k1-groups32"></a>wall | 1.26 s | 1.07 s | 1.44 s | median | 54 |
| <a id="wall-first-t3-n5-f2-m5-h2-k1-groups32"></a>wall-first | 7.65 s | 7.61 s | 7.76 s | median | 3 |
| <a id="wall-keygen-t3-n5-f2-m5-h2-k1-groups32"></a>wall-keygen | 105 ms | 104 ms | 107 ms | median | 3 |
| <a id="wall-offline-t3-n5-f2-m5-h2-k1-groups32"></a>wall-offline | 1.26 s | 1.07 s | 1.44 s | median | 54 |
| <a id="wall-online-t3-n5-f2-m5-h2-k1-groups32"></a>wall-online | 1.77 ms | 1.56 ms | 2.01 ms | median | 54 |
| <a id="wall-online-p90-t3-n5-f2-m5-h2-k1-groups32"></a>wall-online-p90 | 3.15 ms | 1.33 ms | 5.07 ms | p90 | 54 |

<a id="t7-n13-f6-m13-h6-k1-groups32"></a>

## t = 7, n = 13, f = 6, m = 13, h = 6, k = 1, groups = 32

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n13-f6-m13-h6-k1-groups32"></a>accept | 0.165 | 0.133 | 0.297 | mean | 352 |
| <a id="bytes-first-t7-n13-f6-m13-h6-k1-groups32"></a>bytes-first | 19.3 MB | 19.3 MB | 19.3 MB | mean | 3 |
| <a id="bytes-keygen-t7-n13-f6-m13-h6-k1-groups32"></a>bytes-keygen | 421 kB | 421 kB | 421 kB | mean | 3 |
| <a id="bytes-later-t7-n13-f6-m13-h6-k1-groups32"></a>bytes-later | 3.71 MB | 2.06 MB | 4.61 MB | mean | 58 |
| <a id="bytes-offline-t7-n13-f6-m13-h6-k1-groups32"></a>bytes-offline | 3.66 MB | 2.03 MB | 4.54 MB | mean | 58 |
| <a id="bytes-online-t7-n13-f6-m13-h6-k1-groups32"></a>bytes-online | 56.2 kB | 32.3 kB | 69.2 kB | mean | 58 |
| <a id="coordinator-bytes-keygen-t7-n13-f6-m13-h6-k1-groups32"></a>coordinator-bytes-keygen | 6.58 MB | 6.58 MB | 6.58 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n13-f6-m13-h6-k1-groups32"></a>coordinator-bytes-later | 47.2 MB | 26.2 MB | 58.5 MB | mean | 58 |
| <a id="coordinator-bytes-offline-t7-n13-f6-m13-h6-k1-groups32"></a>coordinator-bytes-offline | 46.8 MB | 26 MB | 58.1 MB | mean | 58 |
| <a id="coordinator-bytes-online-t7-n13-f6-m13-h6-k1-groups32"></a>coordinator-bytes-online | 389 kB | 218 kB | 482 kB | mean | 58 |
| <a id="cpu-coordinator-t7-n13-f6-m13-h6-k1-groups32"></a>cpu-coordinator | 141 ms | 103 ms | 142 ms | median | 58 |
| <a id="cpu-coordinator-keygen-t7-n13-f6-m13-h6-k1-groups32"></a>cpu-coordinator-keygen | 15 ms | 14.1 ms | 16.2 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n13-f6-m13-h6-k1-groups32"></a>cpu-coordinator-offline | 140 ms | 102 ms | 141 ms | median | 58 |
| <a id="cpu-coordinator-online-t7-n13-f6-m13-h6-k1-groups32"></a>cpu-coordinator-online | 1.27 ms | 964 µs | 1.28 ms | median | 58 |
| <a id="cpu-party-t7-n13-f6-m13-h6-k1-groups32"></a>cpu-party | 1.74 s | 1.3 s | 1.78 s | median | 58 |
| <a id="cpu-party-keygen-t7-n13-f6-m13-h6-k1-groups32"></a>cpu-party-keygen | 253 ms | 253 ms | 256 ms | median | 3 |
| <a id="cpu-party-mean-t7-n13-f6-m13-h6-k1-groups32"></a>cpu-party-mean | 1.71 s | 1.25 s | 1.73 s | median | 58 |
| <a id="cpu-party-mean-keygen-t7-n13-f6-m13-h6-k1-groups32"></a>cpu-party-mean-keygen | 237 ms | 236 ms | 241 ms | median | 3 |
| <a id="cpu-party-mean-offline-t7-n13-f6-m13-h6-k1-groups32"></a>cpu-party-mean-offline | 1.71 s | 1.25 s | 1.73 s | median | 58 |
| <a id="cpu-party-mean-online-t7-n13-f6-m13-h6-k1-groups32"></a>cpu-party-mean-online | 2.83 ms | 2.12 ms | 2.91 ms | median | 58 |
| <a id="cpu-party-offline-t7-n13-f6-m13-h6-k1-groups32"></a>cpu-party-offline | 1.74 s | 1.3 s | 1.78 s | median | 58 |
| <a id="cpu-party-online-t7-n13-f6-m13-h6-k1-groups32"></a>cpu-party-online | 2.92 ms | 2.19 ms | 3.13 ms | median | 58 |
| <a id="in-bytes-keygen-t7-n13-f6-m13-h6-k1-groups32"></a>in-bytes-keygen | 506 kB | 506 kB | 506 kB | mean | 3 |
| <a id="in-bytes-later-t7-n13-f6-m13-h6-k1-groups32"></a>in-bytes-later | 3.66 MB | 2.03 MB | 4.55 MB | mean | 58 |
| <a id="in-bytes-offline-t7-n13-f6-m13-h6-k1-groups32"></a>in-bytes-offline | 3.61 MB | 2 MB | 4.48 MB | mean | 58 |
| <a id="in-bytes-online-t7-n13-f6-m13-h6-k1-groups32"></a>in-bytes-online | 55.5 kB | 31.1 kB | 68.9 kB | mean | 58 |
| <a id="rounds-keygen-t7-n13-f6-m13-h6-k1-groups32"></a>rounds-keygen | 55 | 55 | 55 | mean | 3 |
| <a id="rounds-offline-t7-n13-f6-m13-h6-k1-groups32"></a>rounds-offline | 36 | 36 | 36 | mean | 11 |
| <a id="rounds-online-t7-n13-f6-m13-h6-k1-groups32"></a>rounds-online | 13 | 7.74 | 15.9 | mean | 58 |
| <a id="rounds-online-p90-t7-n13-f6-m13-h6-k1-groups32"></a>rounds-online-p90 | 25 | 9 | 53 | p90 | 58 |
| <a id="store-t7-n13-f6-m13-h6-k1-groups32"></a>store | 277 kB | 277 kB | 277 kB | mean | 3 |
| <a id="store-pool-t7-n13-f6-m13-h6-k1-groups32"></a>store-pool | 730 kB | 730 kB | 730 kB | mean | 3 |
| <a id="verify-bytes-t7-n13-f6-m13-h6-k1-groups32"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n13-f6-m13-h6-k1-groups32"></a>verify-time | 202 µs | 201 µs | 203 µs | median | 992 |
| <a id="void-t7-n13-f6-m13-h6-k1-groups32"></a>void | 0.00852 | 0 | 0.0125 | mean | 352 |
| <a id="wall-t7-n13-f6-m13-h6-k1-groups32"></a>wall | 2.01 s | 1.48 s | 2.03 s | median | 58 |
| <a id="wall-first-t7-n13-f6-m13-h6-k1-groups32"></a>wall-first | 8.83 s | 8.74 s | 8.87 s | median | 3 |
| <a id="wall-keygen-t7-n13-f6-m13-h6-k1-groups32"></a>wall-keygen | 272 ms | 271 ms | 281 ms | median | 3 |
| <a id="wall-offline-t7-n13-f6-m13-h6-k1-groups32"></a>wall-offline | 2 s | 1.48 s | 2.02 s | median | 58 |
| <a id="wall-online-t7-n13-f6-m13-h6-k1-groups32"></a>wall-online | 4.28 ms | 3.23 ms | 4.56 ms | median | 58 |
| <a id="wall-online-p90-t7-n13-f6-m13-h6-k1-groups32"></a>wall-online-p90 | 6.81 ms | 2.78 ms | 19.6 ms | p90 | 58 |

<a id="t9-n25-f8-m25-h8-k5-groups7"></a>

## t = 9, n = 25, f = 8, m = 25, h = 8, k = 5, groups = 7

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n25-f8-m25-h8-k5-groups7"></a>accept | 0.157 | 0.114 | 0.243 | mean | 350 |
| <a id="bytes-first-t9-n25-f8-m25-h8-k5-groups7"></a>bytes-first | 5.29 MB | 5.28 MB | 5.3 MB | mean | 3 |
| <a id="bytes-keygen-t9-n25-f8-m25-h8-k5-groups7"></a>bytes-keygen | 858 kB | 858 kB | 858 kB | mean | 3 |
| <a id="bytes-later-t9-n25-f8-m25-h8-k5-groups7"></a>bytes-later | 1.01 MB | 656 kB | 1.39 MB | mean | 55 |
| <a id="bytes-offline-t9-n25-f8-m25-h8-k5-groups7"></a>bytes-offline | 955 kB | 618 kB | 1.31 MB | mean | 55 |
| <a id="bytes-online-t9-n25-f8-m25-h8-k5-groups7"></a>bytes-online | 57.9 kB | 38.1 kB | 79 kB | mean | 55 |
| <a id="coordinator-bytes-keygen-t9-n25-f8-m25-h8-k5-groups7"></a>coordinator-bytes-keygen | 25.8 MB | 25.8 MB | 25.8 MB | mean | 3 |
| <a id="coordinator-bytes-later-t9-n25-f8-m25-h8-k5-groups7"></a>coordinator-bytes-later | 74.3 MB | 48.1 MB | 102 MB | mean | 55 |
| <a id="coordinator-bytes-offline-t9-n25-f8-m25-h8-k5-groups7"></a>coordinator-bytes-offline | 73.8 MB | 47.7 MB | 101 MB | mean | 55 |
| <a id="coordinator-bytes-online-t9-n25-f8-m25-h8-k5-groups7"></a>coordinator-bytes-online | 515 kB | 332 kB | 710 kB | mean | 55 |
| <a id="cpu-coordinator-t9-n25-f8-m25-h8-k5-groups7"></a>cpu-coordinator | 64.5 ms | 53.5 ms | 77.9 ms | median | 55 |
| <a id="cpu-coordinator-keygen-t9-n25-f8-m25-h8-k5-groups7"></a>cpu-coordinator-keygen | 54.5 ms | 52.7 ms | 61.3 ms | median | 3 |
| <a id="cpu-coordinator-offline-t9-n25-f8-m25-h8-k5-groups7"></a>cpu-coordinator-offline | 63.3 ms | 52.5 ms | 76.5 ms | median | 55 |
| <a id="cpu-coordinator-online-t9-n25-f8-m25-h8-k5-groups7"></a>cpu-coordinator-online | 1.21 ms | 1.05 ms | 1.45 ms | median | 55 |
| <a id="cpu-party-t9-n25-f8-m25-h8-k5-groups7"></a>cpu-party | 796 ms | 683 ms | 1.03 s | median | 55 |
| <a id="cpu-party-keygen-t9-n25-f8-m25-h8-k5-groups7"></a>cpu-party-keygen | 478 ms | 476 ms | 487 ms | median | 3 |
| <a id="cpu-party-mean-t9-n25-f8-m25-h8-k5-groups7"></a>cpu-party-mean | 758 ms | 645 ms | 946 ms | median | 55 |
| <a id="cpu-party-mean-keygen-t9-n25-f8-m25-h8-k5-groups7"></a>cpu-party-mean-keygen | 447 ms | 446 ms | 454 ms | median | 3 |
| <a id="cpu-party-mean-offline-t9-n25-f8-m25-h8-k5-groups7"></a>cpu-party-mean-offline | 757 ms | 644 ms | 945 ms | median | 55 |
| <a id="cpu-party-mean-online-t9-n25-f8-m25-h8-k5-groups7"></a>cpu-party-mean-online | 2.85 ms | 2.45 ms | 3.52 ms | median | 55 |
| <a id="cpu-party-offline-t9-n25-f8-m25-h8-k5-groups7"></a>cpu-party-offline | 796 ms | 682 ms | 1.03 s | median | 55 |
| <a id="cpu-party-online-t9-n25-f8-m25-h8-k5-groups7"></a>cpu-party-online | 2.92 ms | 2.51 ms | 3.6 ms | median | 55 |
| <a id="in-bytes-keygen-t9-n25-f8-m25-h8-k5-groups7"></a>in-bytes-keygen | 1.03 MB | 1.03 MB | 1.03 MB | mean | 3 |
| <a id="in-bytes-later-t9-n25-f8-m25-h8-k5-groups7"></a>in-bytes-later | 3.02 MB | 1.95 MB | 4.15 MB | mean | 55 |
| <a id="in-bytes-offline-t9-n25-f8-m25-h8-k5-groups7"></a>in-bytes-offline | 2.96 MB | 1.92 MB | 4.07 MB | mean | 55 |
| <a id="in-bytes-online-t9-n25-f8-m25-h8-k5-groups7"></a>in-bytes-online | 57.2 kB | 36.9 kB | 78.9 kB | mean | 55 |
| <a id="rounds-keygen-t9-n25-f8-m25-h8-k5-groups7"></a>rounds-keygen | 55 | 55 | 55 | mean | 3 |
| <a id="rounds-offline-t9-n25-f8-m25-h8-k5-groups7"></a>rounds-offline | 41 | 41 | 41 | mean | 10 |
| <a id="rounds-online-t9-n25-f8-m25-h8-k5-groups7"></a>rounds-online | 13.4 | 9 | 18.1 | mean | 55 |
| <a id="rounds-online-p90-t9-n25-f8-m25-h8-k5-groups7"></a>rounds-online-p90 | 24.2 | 11 | 67 | p90 | 55 |
| <a id="store-t9-n25-f8-m25-h8-k5-groups7"></a>store | 511 kB | 511 kB | 511 kB | mean | 3 |
| <a id="store-pool-t9-n25-f8-m25-h8-k5-groups7"></a>store-pool | 795 kB | 779 kB | 802 kB | mean | 3 |
| <a id="verify-bytes-t9-n25-f8-m25-h8-k5-groups7"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n25-f8-m25-h8-k5-groups7"></a>verify-time | 202 µs | 201 µs | 202 µs | median | 992 |
| <a id="void-t9-n25-f8-m25-h8-k5-groups7"></a>void | 0.0257 | 0.0229 | 0.0286 | mean | 350 |
| <a id="wall-t9-n25-f8-m25-h8-k5-groups7"></a>wall | 959 ms | 822 ms | 1.21 s | median | 55 |
| <a id="wall-first-t9-n25-f8-m25-h8-k5-groups7"></a>wall-first | 5.79 s | 5.73 s | 5.86 s | median | 3 |
| <a id="wall-keygen-t9-n25-f8-m25-h8-k5-groups7"></a>wall-keygen | 550 ms | 549 ms | 573 ms | median | 3 |
| <a id="wall-offline-t9-n25-f8-m25-h8-k5-groups7"></a>wall-offline | 955 ms | 818 ms | 1.21 s | median | 55 |
| <a id="wall-online-t9-n25-f8-m25-h8-k5-groups7"></a>wall-online | 4.25 ms | 3.66 ms | 5.2 ms | median | 55 |
| <a id="wall-online-p90-t9-n25-f8-m25-h8-k5-groups7"></a>wall-online-p90 | 8.11 ms | 3.68 ms | 22.5 ms | p90 | 55 |

<a id="t13-n25-f12-m25-h12-k1-groups32"></a>

## t = 13, n = 25, f = 12, m = 25, h = 12, k = 1, groups = 32

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n25-f12-m25-h12-k1-groups32"></a>accept | 0.184 | 0.156 | 0.281 | mean | 320 |
| <a id="bytes-first-t13-n25-f12-m25-h12-k1-groups32"></a>bytes-first | 20.8 MB | 20.8 MB | 20.8 MB | mean | 3 |
| <a id="bytes-keygen-t13-n25-f12-m25-h12-k1-groups32"></a>bytes-keygen | 777 kB | 777 kB | 777 kB | mean | 3 |
| <a id="bytes-later-t13-n25-f12-m25-h12-k1-groups32"></a>bytes-later | 3.56 MB | 2.34 MB | 4.21 MB | mean | 59 |
| <a id="bytes-offline-t13-n25-f12-m25-h12-k1-groups32"></a>bytes-offline | 3.51 MB | 2.3 MB | 4.15 MB | mean | 59 |
| <a id="bytes-online-t13-n25-f12-m25-h12-k1-groups32"></a>bytes-online | 50.4 kB | 33.7 kB | 59.3 kB | mean | 59 |
| <a id="coordinator-bytes-keygen-t13-n25-f12-m25-h12-k1-groups32"></a>coordinator-bytes-keygen | 23.7 MB | 23.7 MB | 23.7 MB | mean | 3 |
| <a id="coordinator-bytes-later-t13-n25-f12-m25-h12-k1-groups32"></a>coordinator-bytes-later | 87.2 MB | 57.2 MB | 103 MB | mean | 59 |
| <a id="coordinator-bytes-offline-t13-n25-f12-m25-h12-k1-groups32"></a>coordinator-bytes-offline | 86.6 MB | 56.8 MB | 102 MB | mean | 59 |
| <a id="coordinator-bytes-online-t13-n25-f12-m25-h12-k1-groups32"></a>coordinator-bytes-online | 642 kB | 420 kB | 762 kB | mean | 59 |
| <a id="cpu-coordinator-t13-n25-f12-m25-h12-k1-groups32"></a>cpu-coordinator | 211 ms | 171 ms | 221 ms | median | 59 |
| <a id="cpu-coordinator-keygen-t13-n25-f12-m25-h12-k1-groups32"></a>cpu-coordinator-keygen | 55.1 ms | 54.9 ms | 62.2 ms | median | 3 |
| <a id="cpu-coordinator-offline-t13-n25-f12-m25-h12-k1-groups32"></a>cpu-coordinator-offline | 209 ms | 170 ms | 220 ms | median | 59 |
| <a id="cpu-coordinator-online-t13-n25-f12-m25-h12-k1-groups32"></a>cpu-coordinator-online | 1.61 ms | 1.3 ms | 1.63 ms | median | 59 |
| <a id="cpu-party-t13-n25-f12-m25-h12-k1-groups32"></a>cpu-party | 1.55 s | 1.24 s | 1.61 s | median | 59 |
| <a id="cpu-party-keygen-t13-n25-f12-m25-h12-k1-groups32"></a>cpu-party-keygen | 572 ms | 546 ms | 639 ms | median | 3 |
| <a id="cpu-party-mean-t13-n25-f12-m25-h12-k1-groups32"></a>cpu-party-mean | 1.47 s | 1.17 s | 1.51 s | median | 59 |
| <a id="cpu-party-mean-keygen-t13-n25-f12-m25-h12-k1-groups32"></a>cpu-party-mean-keygen | 479 ms | 470 ms | 479 ms | median | 3 |
| <a id="cpu-party-mean-offline-t13-n25-f12-m25-h12-k1-groups32"></a>cpu-party-mean-offline | 1.47 s | 1.16 s | 1.5 s | median | 59 |
| <a id="cpu-party-mean-online-t13-n25-f12-m25-h12-k1-groups32"></a>cpu-party-mean-online | 4.25 ms | 3.46 ms | 4.37 ms | median | 59 |
| <a id="cpu-party-offline-t13-n25-f12-m25-h12-k1-groups32"></a>cpu-party-offline | 1.55 s | 1.23 s | 1.61 s | median | 59 |
| <a id="cpu-party-online-t13-n25-f12-m25-h12-k1-groups32"></a>cpu-party-online | 4.43 ms | 4.1 ms | 4.54 ms | median | 59 |
| <a id="in-bytes-keygen-t13-n25-f12-m25-h12-k1-groups32"></a>in-bytes-keygen | 950 kB | 950 kB | 950 kB | mean | 3 |
| <a id="in-bytes-later-t13-n25-f12-m25-h12-k1-groups32"></a>in-bytes-later | 3.52 MB | 2.31 MB | 4.16 MB | mean | 59 |
| <a id="in-bytes-offline-t13-n25-f12-m25-h12-k1-groups32"></a>in-bytes-offline | 3.47 MB | 2.28 MB | 4.1 MB | mean | 59 |
| <a id="in-bytes-online-t13-n25-f12-m25-h12-k1-groups32"></a>in-bytes-online | 49.4 kB | 32.3 kB | 58.6 kB | mean | 59 |
| <a id="rounds-keygen-t13-n25-f12-m25-h12-k1-groups32"></a>rounds-keygen | 55 | 55 | 55 | mean | 3 |
| <a id="rounds-offline-t13-n25-f12-m25-h12-k1-groups32"></a>rounds-offline | 36 | 36 | 36 | mean | 10 |
| <a id="rounds-online-t13-n25-f12-m25-h12-k1-groups32"></a>rounds-online | 11.7 | 8 | 13.7 | mean | 59 |
| <a id="rounds-online-p90-t13-n25-f12-m25-h12-k1-groups32"></a>rounds-online-p90 | 19.4 | 9 | 37 | p90 | 59 |
| <a id="store-t13-n25-f12-m25-h12-k1-groups32"></a>store | 511 kB | 511 kB | 511 kB | mean | 3 |
| <a id="store-pool-t13-n25-f12-m25-h12-k1-groups32"></a>store-pool | 740 kB | 740 kB | 740 kB | mean | 3 |
| <a id="verify-bytes-t13-n25-f12-m25-h12-k1-groups32"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n25-f12-m25-h12-k1-groups32"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="void-t13-n25-f12-m25-h12-k1-groups32"></a>void | 0.0125 | 0.00781 | 0.0156 | mean | 320 |
| <a id="wall-t13-n25-f12-m25-h12-k1-groups32"></a>wall | 1.98 s | 1.58 s | 2.04 s | median | 59 |
| <a id="wall-first-t13-n25-f12-m25-h12-k1-groups32"></a>wall-first | 10.7 s | 10.6 s | 10.8 s | median | 3 |
| <a id="wall-keygen-t13-n25-f12-m25-h12-k1-groups32"></a>wall-keygen | 678 ms | 670 ms | 751 ms | median | 3 |
| <a id="wall-offline-t13-n25-f12-m25-h12-k1-groups32"></a>wall-offline | 1.97 s | 1.57 s | 2.03 s | median | 59 |
| <a id="wall-online-t13-n25-f12-m25-h12-k1-groups32"></a>wall-online | 6.16 ms | 5.57 ms | 6.34 ms | median | 59 |
| <a id="wall-online-p90-t13-n25-f12-m25-h12-k1-groups32"></a>wall-online-p90 | 9.69 ms | 4.28 ms | 17.5 ms | p90 | 59 |

<a id="t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>

## t = 17, n = 25, f = 16, m = 25, h = 8, k = 5, groups = 7, helpers = keyless

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>accept | 0.211 | 0.181 | 0.271 | mean | 280 |
| <a id="bytes-first-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>bytes-first | 5.26 MB | 5.26 MB | 5.26 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>bytes-keygen | 2.51 MB | 2.51 MB | 2.51 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>bytes-later | 713 kB | 553 kB | 830 kB | mean | 59 |
| <a id="bytes-offline-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>bytes-offline | 713 kB | 553 kB | 830 kB | mean | 59 |
| <a id="bytes-online-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>bytes-online | 44.9 kB | 35.5 kB | 51.6 kB | mean | 59 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>coordinator-bytes-keygen | 205 MB | 205 MB | 205 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>coordinator-bytes-later | 55.9 MB | 43.4 MB | 65.1 MB | mean | 59 |
| <a id="coordinator-bytes-offline-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>coordinator-bytes-offline | 55.1 MB | 42.8 MB | 64.2 MB | mean | 59 |
| <a id="coordinator-bytes-online-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>coordinator-bytes-online | 742 kB | 578 kB | 858 kB | mean | 59 |
| <a id="cpu-coordinator-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>cpu-coordinator | 53.6 ms | 46.9 ms | 57 ms | median | 59 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>cpu-coordinator-keygen | 349 ms | 343 ms | 372 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>cpu-coordinator-offline | 52 ms | 45.4 ms | 55.3 ms | median | 59 |
| <a id="cpu-coordinator-online-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>cpu-coordinator-online | 1.63 ms | 1.45 ms | 1.69 ms | median | 59 |
| <a id="cpu-party-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>cpu-party | 702 ms | 614 ms | 747 ms | median | 59 |
| <a id="cpu-party-keygen-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>cpu-party-keygen | 552 ms | 550 ms | 672 ms | median | 3 |
| <a id="cpu-party-mean-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>cpu-party-mean | 384 ms | 337 ms | 408 ms | median | 59 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>cpu-party-mean-keygen | 309 ms | 308 ms | 317 ms | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>cpu-party-mean-offline | 382 ms | 336 ms | 406 ms | median | 59 |
| <a id="cpu-party-mean-online-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>cpu-party-mean-online | 4.62 ms | 4.07 ms | 4.85 ms | median | 59 |
| <a id="cpu-party-offline-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>cpu-party-offline | 702 ms | 614 ms | 747 ms | median | 59 |
| <a id="cpu-party-online-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>cpu-party-online | 4.75 ms | 4.46 ms | 5.24 ms | median | 59 |
| <a id="in-bytes-keygen-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>in-bytes-keygen | 7.04 MB | 7.04 MB | 7.04 MB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>in-bytes-later | 2.2 MB | 1.7 MB | 2.56 MB | mean | 59 |
| <a id="in-bytes-offline-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>in-bytes-offline | 2.2 MB | 1.7 MB | 2.56 MB | mean | 59 |
| <a id="in-bytes-online-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>in-bytes-online | 43.6 kB | 34 kB | 50.5 kB | mean | 59 |
| <a id="rounds-keygen-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>rounds-keygen | 55 | 55 | 55 | mean | 3 |
| <a id="rounds-offline-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>rounds-offline | 41 | 41 | 41 | mean | 8 |
| <a id="rounds-online-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>rounds-online | 10.5 | 8.37 | 11.9 | mean | 59 |
| <a id="rounds-online-p90-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>rounds-online-p90 | 21.4 | 9 | 37 | p90 | 59 |
| <a id="store-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>store | 319 kB | 319 kB | 319 kB | mean | 3 |
| <a id="store-pool-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>store-pool | 816 kB | 816 kB | 816 kB | mean | 3 |
| <a id="verify-bytes-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>verify-time | 202 µs | 201 µs | 203 µs | median | 992 |
| <a id="void-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>void | 0.00357 | 0 | 0.00952 | mean | 280 |
| <a id="wall-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>wall | 812 ms | 721 ms | 877 ms | median | 59 |
| <a id="wall-first-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>wall-first | 5.92 s | 5.52 s | 5.95 s | median | 3 |
| <a id="wall-keygen-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>wall-keygen | 983 ms | 980 ms | 1.15 s | median | 3 |
| <a id="wall-offline-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>wall-offline | 805 ms | 715 ms | 870 ms | median | 59 |
| <a id="wall-online-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>wall-online | 6.48 ms | 6.04 ms | 7.11 ms | median | 59 |
| <a id="wall-online-p90-t17-n25-f16-m25-h8-k5-groups7-helpers-keyless"></a>wall-online-p90 | 14.6 ms | 5.34 ms | 21.6 ms | p90 | 59 |

<a id="t34-n100-f33-m100-h33-k17-groups2"></a>

## t = 34, n = 100, f = 33, m = 100, h = 33, k = 17, groups = 2

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t34-n100-f33-m100-h33-k17-groups2"></a>accept | 0.19 | 0.176 | 0.196 | mean | 306 |
| <a id="bytes-first-t34-n100-f33-m100-h33-k17-groups2"></a>bytes-first | 1.67 MB | 1.65 MB | 1.69 MB | mean | 3 |
| <a id="bytes-keygen-t34-n100-f33-m100-h33-k17-groups2"></a>bytes-keygen | 3.28 MB | 3.28 MB | 3.28 MB | mean | 3 |
| <a id="bytes-later-t34-n100-f33-m100-h33-k17-groups2"></a>bytes-later | 301 kB | 291 kB | 322 kB | mean | 58 |
| <a id="bytes-offline-t34-n100-f33-m100-h33-k17-groups2"></a>bytes-offline | 251 kB | 243 kB | 270 kB | mean | 58 |
| <a id="bytes-online-t34-n100-f33-m100-h33-k17-groups2"></a>bytes-online | 49.4 kB | 48.3 kB | 51.9 kB | mean | 58 |
| <a id="coordinator-bytes-keygen-t34-n100-f33-m100-h33-k17-groups2"></a>coordinator-bytes-keygen | 401 MB | 401 MB | 401 MB | mean | 3 |
| <a id="coordinator-bytes-later-t34-n100-f33-m100-h33-k17-groups2"></a>coordinator-bytes-later | 224 MB | 216 MB | 240 MB | mean | 58 |
| <a id="coordinator-bytes-offline-t34-n100-f33-m100-h33-k17-groups2"></a>coordinator-bytes-offline | 222 MB | 215 MB | 239 MB | mean | 58 |
| <a id="coordinator-bytes-online-t34-n100-f33-m100-h33-k17-groups2"></a>coordinator-bytes-online | 1.62 MB | 1.58 MB | 1.71 MB | mean | 58 |
| <a id="cpu-coordinator-t34-n100-f33-m100-h33-k17-groups2"></a>cpu-coordinator | 112 ms | 112 ms | 117 ms | median | 58 |
| <a id="cpu-coordinator-keygen-t34-n100-f33-m100-h33-k17-groups2"></a>cpu-coordinator-keygen | 2.49 s | 2.49 s | 2.52 s | median | 3 |
| <a id="cpu-coordinator-offline-t34-n100-f33-m100-h33-k17-groups2"></a>cpu-coordinator-offline | 109 ms | 109 ms | 114 ms | median | 58 |
| <a id="cpu-coordinator-online-t34-n100-f33-m100-h33-k17-groups2"></a>cpu-coordinator-online | 2.71 ms | 2.7 ms | 2.76 ms | median | 58 |
| <a id="cpu-party-t34-n100-f33-m100-h33-k17-groups2"></a>cpu-party | 460 ms | 455 ms | 481 ms | median | 58 |
| <a id="cpu-party-keygen-t34-n100-f33-m100-h33-k17-groups2"></a>cpu-party-keygen | 2.92 s | 2.71 s | 3.15 s | median | 3 |
| <a id="cpu-party-mean-t34-n100-f33-m100-h33-k17-groups2"></a>cpu-party-mean | 419 ms | 419 ms | 442 ms | median | 58 |
| <a id="cpu-party-mean-keygen-t34-n100-f33-m100-h33-k17-groups2"></a>cpu-party-mean-keygen | 2.38 s | 2.38 s | 2.41 s | median | 3 |
| <a id="cpu-party-mean-offline-t34-n100-f33-m100-h33-k17-groups2"></a>cpu-party-mean-offline | 416 ms | 415 ms | 439 ms | median | 58 |
| <a id="cpu-party-mean-online-t34-n100-f33-m100-h33-k17-groups2"></a>cpu-party-mean-online | 9.13 ms | 9.13 ms | 9.44 ms | median | 58 |
| <a id="cpu-party-offline-t34-n100-f33-m100-h33-k17-groups2"></a>cpu-party-offline | 451 ms | 446 ms | 471 ms | median | 58 |
| <a id="cpu-party-online-t34-n100-f33-m100-h33-k17-groups2"></a>cpu-party-online | 9.97 ms | 9.7 ms | 10.1 ms | median | 58 |
| <a id="in-bytes-keygen-t34-n100-f33-m100-h33-k17-groups2"></a>in-bytes-keygen | 4.01 MB | 4.01 MB | 4.01 MB | mean | 3 |
| <a id="in-bytes-later-t34-n100-f33-m100-h33-k17-groups2"></a>in-bytes-later | 2.28 MB | 2.21 MB | 2.45 MB | mean | 58 |
| <a id="in-bytes-offline-t34-n100-f33-m100-h33-k17-groups2"></a>in-bytes-offline | 2.23 MB | 2.16 MB | 2.4 MB | mean | 58 |
| <a id="in-bytes-online-t34-n100-f33-m100-h33-k17-groups2"></a>in-bytes-online | 47.7 kB | 46.6 kB | 50.2 kB | mean | 58 |
| <a id="rounds-keygen-t34-n100-f33-m100-h33-k17-groups2"></a>rounds-keygen | 58 | 58 | 58 | mean | 3 |
| <a id="rounds-offline-t34-n100-f33-m100-h33-k17-groups2"></a>rounds-offline | 41 | 41 | 41 | mean | 9 |
| <a id="rounds-online-t34-n100-f33-m100-h33-k17-groups2"></a>rounds-online | 11.3 | 11.1 | 11.9 | mean | 58 |
| <a id="rounds-online-p90-t34-n100-f33-m100-h33-k17-groups2"></a>rounds-online-p90 | 21 | 9 | 35 | p90 | 58 |
| <a id="store-t34-n100-f33-m100-h33-k17-groups2"></a>store | 1.97 MB | 1.97 MB | 1.97 MB | mean | 3 |
| <a id="store-pool-t34-n100-f33-m100-h33-k17-groups2"></a>store-pool | 820 kB | 820 kB | 820 kB | mean | 3 |
| <a id="verify-bytes-t34-n100-f33-m100-h33-k17-groups2"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t34-n100-f33-m100-h33-k17-groups2"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="void-t34-n100-f33-m100-h33-k17-groups2"></a>void | 0.0196 | 0.0098 | 0.0392 | mean | 306 |
| <a id="wall-t34-n100-f33-m100-h33-k17-groups2"></a>wall | 599 ms | 599 ms | 631 ms | median | 58 |
| <a id="wall-first-t34-n100-f33-m100-h33-k17-groups2"></a>wall-first | 3.95 s | 3.95 s | 3.97 s | median | 3 |
| <a id="wall-keygen-t34-n100-f33-m100-h33-k17-groups2"></a>wall-keygen | 5.71 s | 5.51 s | 6 s | median | 3 |
| <a id="wall-offline-t34-n100-f33-m100-h33-k17-groups2"></a>wall-offline | 586 ms | 586 ms | 618 ms | median | 58 |
| <a id="wall-online-t34-n100-f33-m100-h33-k17-groups2"></a>wall-online | 13.1 ms | 13 ms | 13.3 ms | median | 58 |
| <a id="wall-online-p90-t34-n100-f33-m100-h33-k17-groups2"></a>wall-online-p90 | 22.8 ms | 9.85 ms | 52.5 ms | p90 | 58 |
