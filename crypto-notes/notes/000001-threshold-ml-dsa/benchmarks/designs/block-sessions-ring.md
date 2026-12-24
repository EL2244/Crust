# Measured costs: Moulin in blocks

Stored is the share with its records and a key file (the public key counted once), a ready block and the public tables. A run spends one block. See the [page](../../ideas/test-hidden/block-sessions.md), [specification](../../specs/moulin-block.md), [moulin-block](../../code/moulin/block).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Costs of this design: *store-pool*: a ready block at one signer, were it written out (in memory 52 MB, 1.45 times as much); *table-bytes*: the memory of a signer's public tables: reference string, layout and mixer.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh moulin-block 2-of-3` | measured, 8 | `257af12ef0ba` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh moulin-block 17-of-25` | measured, 8 | `257af12ef0ba` |

<a id="t2-n3-f1-batch238"></a>

## t = 2, n = 3, f = 1, batch = 238

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch238"></a>accept | 0.592 | 0.563 | 0.647 | mean | 714 |
| <a id="bytes-first-t2-n3-f1-batch238"></a>bytes-first | 245 MB | 245 MB | 245 MB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-batch238"></a>bytes-keygen | 4.9 MB | 4.9 MB | 4.9 MB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-batch238"></a>bytes-later | 1.76 MB | 1.61 MB | 1.85 MB | mean | 423 |
| <a id="bytes-offline-t2-n3-f1-batch238"></a>bytes-offline | 1.74 MB | 1.59 MB | 1.83 MB | mean | 423 |
| <a id="bytes-online-t2-n3-f1-batch238"></a>bytes-online | 19 kB | 17.4 kB | 20 kB | mean | 423 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-batch238"></a>coordinator-bytes-keygen | 13.9 MB | 13.9 MB | 13.9 MB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch238"></a>coordinator-bytes-later | 3.23 MB | 2.96 MB | 3.4 MB | mean | 423 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch238"></a>coordinator-bytes-offline | 3.22 MB | 2.95 MB | 3.39 MB | mean | 423 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch238"></a>coordinator-bytes-online | 14.6 kB | 13.3 kB | 15.3 kB | mean | 423 |
| <a id="cpu-coordinator-t2-n3-f1-batch238"></a>cpu-coordinator | 39.4 ms | 36.5 ms | 39.8 ms | median | 423 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-batch238"></a>cpu-coordinator-keygen | 81.4 ms | 81 ms | 87.7 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch238"></a>cpu-coordinator-offline | 34 ms | 31.5 ms | 34.4 ms | median | 423 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch238"></a>cpu-coordinator-online | 5.28 ms | 4.94 ms | 5.33 ms | median | 423 |
| <a id="cpu-party-t2-n3-f1-batch238"></a>cpu-party | 612 ms | 573 ms | 615 ms | median | 423 |
| <a id="cpu-party-keygen-t2-n3-f1-batch238"></a>cpu-party-keygen | 1.57 s | 1.56 s | 1.62 s | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-batch238"></a>cpu-party-mean | 612 ms | 573 ms | 615 ms | median | 423 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-batch238"></a>cpu-party-mean-keygen | 1.53 s | 1.53 s | 1.58 s | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch238"></a>cpu-party-mean-offline | 601 ms | 563 ms | 604 ms | median | 423 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch238"></a>cpu-party-mean-online | 11.1 ms | 10.3 ms | 11.1 ms | median | 423 |
| <a id="cpu-party-offline-t2-n3-f1-batch238"></a>cpu-party-offline | 601 ms | 563 ms | 604 ms | median | 423 |
| <a id="cpu-party-online-t2-n3-f1-batch238"></a>cpu-party-online | 11.1 ms | 10.4 ms | 11.2 ms | median | 423 |
| <a id="in-bytes-keygen-t2-n3-f1-batch238"></a>in-bytes-keygen | 4.62 MB | 4.62 MB | 4.62 MB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-batch238"></a>in-bytes-later | 1.62 MB | 1.48 MB | 1.7 MB | mean | 423 |
| <a id="in-bytes-offline-t2-n3-f1-batch238"></a>in-bytes-offline | 1.61 MB | 1.47 MB | 1.69 MB | mean | 423 |
| <a id="in-bytes-online-t2-n3-f1-batch238"></a>in-bytes-online | 7.28 kB | 6.66 kB | 7.66 kB | mean | 423 |
| <a id="rounds-keygen-t2-n3-f1-batch238"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-batch238"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t2-n3-f1-batch238"></a>rounds-online | 6.72 | 6.16 | 7.07 | mean | 423 |
| <a id="rounds-online-p90-t2-n3-f1-batch238"></a>rounds-online-p90 | 12 | 4 | 32 | p90 | 423 |
| <a id="store-t2-n3-f1-batch238"></a>store | 49.6 kB | 49.6 kB | 49.6 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-batch238"></a>store-pool | 36.1 MB | 36.1 MB | 36.1 MB | mean | 1 |
| <a id="table-bytes-t2-n3-f1-batch238"></a>table-bytes | 419 MB | 419 MB | 419 MB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-batch238"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-batch238"></a>verify-time | 190 µs | 189 µs | 191 µs | median | 992 |
| <a id="wall-t2-n3-f1-batch238"></a>wall | 654 ms | 612 ms | 656 ms | median | 423 |
| <a id="wall-first-t2-n3-f1-batch238"></a>wall-first | 86 s | 85.9 s | 86.1 s | median | 3 |
| <a id="wall-keygen-t2-n3-f1-batch238"></a>wall-keygen | 1.66 s | 1.64 s | 1.71 s | median | 3 |
| <a id="wall-offline-t2-n3-f1-batch238"></a>wall-offline | 637 ms | 597 ms | 640 ms | median | 423 |
| <a id="wall-online-t2-n3-f1-batch238"></a>wall-online | 16.5 ms | 15.4 ms | 16.5 ms | median | 423 |
| <a id="wall-online-p90-t2-n3-f1-batch238"></a>wall-online-p90 | 27.8 ms | 9.51 ms | 73.9 ms | p90 | 423 |

<a id="t17-n25-f16-batch238"></a>

## t = 17, n = 25, f = 16, batch = 238

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-batch238"></a>accept | 0.578 | 0.55 | 0.592 | mean | 714 |
| <a id="bytes-first-t17-n25-f16-batch238"></a>bytes-first | 249 MB | 249 MB | 249 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f16-batch238"></a>bytes-keygen | 5.8 MB | 5.8 MB | 5.8 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-batch238"></a>bytes-later | 1.83 MB | 1.79 MB | 1.92 MB | mean | 413 |
| <a id="bytes-offline-t17-n25-f16-batch238"></a>bytes-offline | 1.81 MB | 1.77 MB | 1.9 MB | mean | 413 |
| <a id="bytes-online-t17-n25-f16-batch238"></a>bytes-online | 19.3 kB | 18.8 kB | 20.3 kB | mean | 413 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-batch238"></a>coordinator-bytes-keygen | 196 MB | 196 MB | 196 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-batch238"></a>coordinator-bytes-later | 26.5 MB | 25.9 MB | 27.9 MB | mean | 413 |
| <a id="coordinator-bytes-offline-t17-n25-f16-batch238"></a>coordinator-bytes-offline | 26.4 MB | 25.8 MB | 27.8 MB | mean | 413 |
| <a id="coordinator-bytes-online-t17-n25-f16-batch238"></a>coordinator-bytes-online | 126 kB | 123 kB | 133 kB | mean | 413 |
| <a id="cpu-coordinator-t17-n25-f16-batch238"></a>cpu-coordinator | 95 ms | 91 ms | 96 ms | median | 413 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-batch238"></a>cpu-coordinator-keygen | 357 ms | 355 ms | 381 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f16-batch238"></a>cpu-coordinator-offline | 89 ms | 85.2 ms | 90.3 ms | median | 413 |
| <a id="cpu-coordinator-online-t17-n25-f16-batch238"></a>cpu-coordinator-online | 5.6 ms | 5.55 ms | 5.76 ms | median | 413 |
| <a id="cpu-party-t17-n25-f16-batch238"></a>cpu-party | 619 ms | 618 ms | 646 ms | median | 413 |
| <a id="cpu-party-keygen-t17-n25-f16-batch238"></a>cpu-party-keygen | 2.29 s | 2.28 s | 2.34 s | median | 3 |
| <a id="cpu-party-mean-t17-n25-f16-batch238"></a>cpu-party-mean | 612 ms | 611 ms | 635 ms | median | 413 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-batch238"></a>cpu-party-mean-keygen | 2.18 s | 2.17 s | 2.25 s | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f16-batch238"></a>cpu-party-mean-offline | 600 ms | 600 ms | 623 ms | median | 413 |
| <a id="cpu-party-mean-online-t17-n25-f16-batch238"></a>cpu-party-mean-online | 11.2 ms | 11.2 ms | 11.6 ms | median | 413 |
| <a id="cpu-party-offline-t17-n25-f16-batch238"></a>cpu-party-offline | 608 ms | 607 ms | 634 ms | median | 413 |
| <a id="cpu-party-online-t17-n25-f16-batch238"></a>cpu-party-online | 11.9 ms | 11.7 ms | 12 ms | median | 413 |
| <a id="in-bytes-keygen-t17-n25-f16-batch238"></a>in-bytes-keygen | 7.88 MB | 7.88 MB | 7.88 MB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f16-batch238"></a>in-bytes-later | 1.56 MB | 1.52 MB | 1.64 MB | mean | 413 |
| <a id="in-bytes-offline-t17-n25-f16-batch238"></a>in-bytes-offline | 1.55 MB | 1.52 MB | 1.63 MB | mean | 413 |
| <a id="in-bytes-online-t17-n25-f16-batch238"></a>in-bytes-online | 7.41 kB | 7.22 kB | 7.8 kB | mean | 413 |
| <a id="rounds-keygen-t17-n25-f16-batch238"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t17-n25-f16-batch238"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t17-n25-f16-batch238"></a>rounds-online | 6.85 | 6.67 | 7.21 | mean | 413 |
| <a id="rounds-online-p90-t17-n25-f16-batch238"></a>rounds-online-p90 | 12 | 4 | 24 | p90 | 413 |
| <a id="store-t17-n25-f16-batch238"></a>store | 84.8 kB | 84.8 kB | 84.8 kB | mean | 3 |
| <a id="store-pool-t17-n25-f16-batch238"></a>store-pool | 36.1 MB | 36.1 MB | 36.1 MB | mean | 1 |
| <a id="table-bytes-t17-n25-f16-batch238"></a>table-bytes | 466 MB | 466 MB | 466 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-batch238"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-batch238"></a>verify-time | 187 µs | 186 µs | 187 µs | median | 992 |
| <a id="wall-t17-n25-f16-batch238"></a>wall | 728 ms | 722 ms | 750 ms | median | 413 |
| <a id="wall-first-t17-n25-f16-batch238"></a>wall-first | 98.9 s | 98.8 s | 99.4 s | median | 3 |
| <a id="wall-keygen-t17-n25-f16-batch238"></a>wall-keygen | 2.73 s | 2.69 s | 2.78 s | median | 3 |
| <a id="wall-offline-t17-n25-f16-batch238"></a>wall-offline | 709 ms | 704 ms | 732 ms | median | 413 |
| <a id="wall-online-t17-n25-f16-batch238"></a>wall-online | 18.5 ms | 18.1 ms | 18.6 ms | median | 413 |
| <a id="wall-online-p90-t17-n25-f16-batch238"></a>wall-online-p90 | 30.7 ms | 10.6 ms | 136 ms | p90 | 413 |
