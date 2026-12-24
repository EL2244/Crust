# Measured costs: Nunatak

One signer hosts the coordinator of batches and signing, so the coordinator rows for these phases count this signer again. Key generation uses a relay separate from the parties, and each party signs its reply of round 1. The row accept counts the attempts up to the one that is released. See the [page](../../ideas/test-opened/nunatak.md), [specification](../../specs/nunatak.md), [nunatak](../../code/nunatak).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *parallel*: attempts signed at once; *stock*: the least number of ready attempts before each message but the first; *direct*: the dealer reaches the second signer itself (not built, and computed from the same runs).

Costs of this design: *store-pool*: the most that a signer's ready attempts, unspent nonces and their tags would take packed, which is over half their size in memory.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh nunatak` | computed from the counts of a run, 4 | `bd66e36258f1` |
| <a id="run-2"></a>2 | `taskset -c 0-3 bash code/bench.sh nunatak` | measured, 4 | `bd66e36258f1` |

<a id="t2-n3-f1-batch16-parallel1-stock28-coordinator-signer-link-direct"></a>

## t = 2, n = 3, f = 1, batch = 16, parallel = 1, stock = 28, coordinator = signer, link = direct

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="all-bytes-later-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer-link-direct"></a>all-bytes-later | 168 kB | 166 kB | 171 kB | mean | 600 |
| <a id="all-bytes-offline-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer-link-direct"></a>all-bytes-offline | 113 kB | 112 kB | 117 kB | mean | 600 |
| <a id="all-bytes-online-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer-link-direct"></a>all-bytes-online | 54.2 kB | 53.1 kB | 55.5 kB | mean | 600 |
| <a id="bytes-later-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer-link-direct"></a>bytes-later | 61.3 kB | 60.6 kB | 62.8 kB | mean | 600 |
| <a id="bytes-offline-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer-link-direct"></a>bytes-offline | 60.3 kB | 59.6 kB | 62 kB | mean | 600 |
| <a id="bytes-online-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer-link-direct"></a>bytes-online | 33 kB | 32.4 kB | 33.7 kB | mean | 600 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer-link-direct"></a>coordinator-bytes-later | 47.1 kB | 46.6 kB | 47.6 kB | mean | 600 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer-link-direct"></a>coordinator-bytes-offline | 26.9 kB | 26.6 kB | 27.7 kB | mean | 600 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer-link-direct"></a>coordinator-bytes-online | 20.2 kB | 19.9 kB | 21.1 kB | mean | 600 |

<a id="t2-n3-f1-batch16-parallel12-stock36-coordinator-signer-link-direct"></a>

## t = 2, n = 3, f = 1, batch = 16, parallel = 12, stock = 36, coordinator = signer, link = direct

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="all-bytes-later-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer-link-direct"></a>all-bytes-later | 337 kB | 333 kB | 345 kB | mean | 600 |
| <a id="all-bytes-offline-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer-link-direct"></a>all-bytes-offline | 235 kB | 232 kB | 241 kB | mean | 600 |
| <a id="all-bytes-online-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer-link-direct"></a>all-bytes-online | 102 kB | 101 kB | 104 kB | mean | 600 |
| <a id="bytes-later-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer-link-direct"></a>bytes-later | 125 kB | 123 kB | 128 kB | mean | 600 |
| <a id="bytes-offline-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer-link-direct"></a>bytes-offline | 125 kB | 123 kB | 128 kB | mean | 600 |
| <a id="bytes-online-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer-link-direct"></a>bytes-online | 60 kB | 58.8 kB | 61.3 kB | mean | 600 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer-link-direct"></a>coordinator-bytes-later | 98 kB | 96.7 kB | 99.9 kB | mean | 600 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer-link-direct"></a>coordinator-bytes-offline | 55.7 kB | 55 kB | 57.3 kB | mean | 600 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer-link-direct"></a>coordinator-bytes-online | 42.2 kB | 41.8 kB | 42.6 kB | mean | 600 |

<a id="t2-n3-f1-batch16-parallel4-stock28-coordinator-signer-link-direct"></a>

## t = 2, n = 3, f = 1, batch = 16, parallel = 4, stock = 28, coordinator = signer, link = direct

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="all-bytes-later-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer-link-direct"></a>all-bytes-later | 209 kB | 206 kB | 215 kB | mean | 600 |
| <a id="all-bytes-offline-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer-link-direct"></a>all-bytes-offline | 144 kB | 141 kB | 147 kB | mean | 600 |
| <a id="all-bytes-online-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer-link-direct"></a>all-bytes-online | 65.6 kB | 63.4 kB | 68 kB | mean | 600 |
| <a id="bytes-later-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer-link-direct"></a>bytes-later | 77 kB | 75.7 kB | 79.1 kB | mean | 600 |
| <a id="bytes-offline-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer-link-direct"></a>bytes-offline | 76.4 kB | 74.9 kB | 78.2 kB | mean | 600 |
| <a id="bytes-online-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer-link-direct"></a>bytes-online | 39.7 kB | 38.9 kB | 40.6 kB | mean | 600 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer-link-direct"></a>coordinator-bytes-later | 59.4 kB | 58.3 kB | 61.4 kB | mean | 600 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer-link-direct"></a>coordinator-bytes-offline | 34.1 kB | 33.4 kB | 34.9 kB | mean | 600 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer-link-direct"></a>coordinator-bytes-online | 25.3 kB | 24.5 kB | 26.5 kB | mean | 600 |

<a id="t2-n3-f1-batch16-parallel6-stock30-coordinator-signer-link-direct"></a>

## t = 2, n = 3, f = 1, batch = 16, parallel = 6, stock = 30, coordinator = signer, link = direct

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="all-bytes-later-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer-link-direct"></a>all-bytes-later | 244 kB | 227 kB | 252 kB | mean | 600 |
| <a id="all-bytes-offline-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer-link-direct"></a>all-bytes-offline | 168 kB | 154 kB | 175 kB | mean | 600 |
| <a id="all-bytes-online-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer-link-direct"></a>all-bytes-online | 76.1 kB | 72.9 kB | 78.4 kB | mean | 600 |
| <a id="bytes-later-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer-link-direct"></a>bytes-later | 90.2 kB | 83.8 kB | 93.2 kB | mean | 600 |
| <a id="bytes-offline-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer-link-direct"></a>bytes-offline | 89.1 kB | 82 kB | 93.2 kB | mean | 600 |
| <a id="bytes-online-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer-link-direct"></a>bytes-online | 46 kB | 42.9 kB | 47.2 kB | mean | 600 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer-link-direct"></a>coordinator-bytes-later | 68.8 kB | 64.9 kB | 71.2 kB | mean | 600 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer-link-direct"></a>coordinator-bytes-offline | 39.8 kB | 36.6 kB | 41.6 kB | mean | 600 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer-link-direct"></a>coordinator-bytes-online | 29.1 kB | 28.3 kB | 29.6 kB | mean | 600 |

<a id="t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>

## t = 2, n = 3, f = 1, batch = 16, parallel = 1, stock = 28, coordinator = signer

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>accept | 0.154 | 0.149 | 0.157 | mean | 3903 |
| <a id="bytes-first-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>bytes-first | 362 kB | 305 kB | 498 kB | mean | 4 |
| <a id="bytes-keygen-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>bytes-keygen | 48 kB | 48 kB | 48 kB | mean | 4 |
| <a id="bytes-later-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>bytes-later | 105 kB | 104 kB | 107 kB | mean | 600 |
| <a id="bytes-offline-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>bytes-offline | 83.6 kB | 82.6 kB | 85.9 kB | mean | 600 |
| <a id="bytes-online-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>bytes-online | 33 kB | 32.4 kB | 33.7 kB | mean | 600 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>coordinator-bytes-keygen | 118 kB | 118 kB | 118 kB | mean | 4 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>coordinator-bytes-later | 105 kB | 104 kB | 107 kB | mean | 600 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>coordinator-bytes-offline | 83.6 kB | 82.6 kB | 85.9 kB | mean | 600 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>coordinator-bytes-online | 21.1 kB | 20.6 kB | 22.6 kB | mean | 600 |
| <a id="cpu-coordinator-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>cpu-coordinator | 80.4 ms | 80 ms | 81 ms | median | 600 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>cpu-coordinator-keygen | 87.5 µs | 81.9 µs | 96.4 µs | median | 4 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>cpu-coordinator-offline | 75.3 ms | 75 ms | 76 ms | median | 600 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>cpu-coordinator-online | 4.7 ms | 4.64 ms | 4.96 ms | median | 600 |
| <a id="cpu-party-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>cpu-party | 87.3 ms | 87.2 ms | 87.9 ms | median | 600 |
| <a id="cpu-party-keygen-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>cpu-party-keygen | 11.7 ms | 11.6 ms | 11.8 ms | median | 4 |
| <a id="cpu-party-mean-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>cpu-party-mean | 79.1 ms | 78.9 ms | 79.7 ms | median | 600 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>cpu-party-mean-keygen | 9.5 ms | 9.44 ms | 9.55 ms | median | 4 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>cpu-party-mean-offline | 75.4 ms | 75.2 ms | 76.1 ms | median | 600 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>cpu-party-mean-online | 3.42 ms | 3.38 ms | 3.68 ms | median | 600 |
| <a id="cpu-party-offline-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>cpu-party-offline | 85.9 ms | 85.5 ms | 86.6 ms | median | 600 |
| <a id="cpu-party-online-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>cpu-party-online | 4.7 ms | 4.64 ms | 4.96 ms | median | 600 |
| <a id="in-bytes-keygen-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>in-bytes-keygen | 65.4 kB | 65.4 kB | 65.4 kB | mean | 4 |
| <a id="in-bytes-later-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>in-bytes-later | 120 kB | 119 kB | 123 kB | mean | 600 |
| <a id="in-bytes-offline-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>in-bytes-offline | 86.5 kB | 85.4 kB | 88.9 kB | mean | 600 |
| <a id="in-bytes-online-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>in-bytes-online | 34 kB | 33.2 kB | 34.5 kB | mean | 600 |
| <a id="rounds-keygen-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>rounds-keygen | 9 | 9 | 9 | mean | 4 |
| <a id="rounds-offline-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>rounds-offline | 21.1 | 20.9 | 21.7 | mean | 246 |
| <a id="rounds-online-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>rounds-online | 8.3 | 8.15 | 8.45 | mean | 600 |
| <a id="rounds-online-p90-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>rounds-online-p90 | 16 | 6 | 67 | p90 | 600 |
| <a id="store-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>store | 27.7 kB | 27.6 kB | 27.8 kB | mean | 4 |
| <a id="store-pool-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>store-pool | 81.6 kB | 81.6 kB | 81.6 kB | mean | 4 |
| <a id="wall-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>wall | 237 ms | 237 ms | 239 ms | median | 600 |
| <a id="wall-first-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>wall-first | 849 ms | 829 ms | 972 ms | median | 4 |
| <a id="wall-keygen-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>wall-keygen | 18.4 ms | 18.4 ms | 18.4 ms | median | 4 |
| <a id="wall-offline-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>wall-offline | 226 ms | 226 ms | 228 ms | median | 600 |
| <a id="wall-online-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>wall-online | 10.3 ms | 10.2 ms | 11 ms | median | 600 |
| <a id="wall-online-p90-t2-n3-f1-batch16-parallel1-stock28-coordinator-signer"></a>wall-online-p90 | 13.7 ms | 5.67 ms | 482 ms | p90 | 600 |

<a id="t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>

## t = 2, n = 3, f = 1, batch = 16, parallel = 12, stock = 36, coordinator = signer

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>accept | 0.167 | 0.159 | 0.181 | mean | 3594 |
| <a id="bytes-first-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>bytes-first | 386 kB | 323 kB | 541 kB | mean | 4 |
| <a id="bytes-keygen-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>bytes-keygen | 48 kB | 48 kB | 48 kB | mean | 4 |
| <a id="bytes-later-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>bytes-later | 216 kB | 213 kB | 220 kB | mean | 600 |
| <a id="bytes-offline-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>bytes-offline | 173 kB | 171 kB | 178 kB | mean | 600 |
| <a id="bytes-online-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>bytes-online | 60 kB | 58.8 kB | 61.3 kB | mean | 600 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>coordinator-bytes-keygen | 118 kB | 118 kB | 118 kB | mean | 4 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>coordinator-bytes-later | 216 kB | 213 kB | 220 kB | mean | 600 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>coordinator-bytes-offline | 173 kB | 171 kB | 178 kB | mean | 600 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>coordinator-bytes-online | 42.4 kB | 41.8 kB | 43.3 kB | mean | 600 |
| <a id="cpu-coordinator-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>cpu-coordinator | 164 ms | 162 ms | 167 ms | median | 600 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>cpu-coordinator-keygen | 86.1 µs | 84.4 µs | 87.4 µs | median | 4 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>cpu-coordinator-offline | 157 ms | 156 ms | 159 ms | median | 600 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>cpu-coordinator-online | 6.91 ms | 6.77 ms | 7.33 ms | median | 600 |
| <a id="cpu-party-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>cpu-party | 178 ms | 177 ms | 181 ms | median | 600 |
| <a id="cpu-party-keygen-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>cpu-party-keygen | 11.4 ms | 11.3 ms | 11.4 ms | median | 4 |
| <a id="cpu-party-mean-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>cpu-party-mean | 162 ms | 160 ms | 164 ms | median | 600 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>cpu-party-mean-keygen | 9.38 ms | 9.3 ms | 9.45 ms | median | 4 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>cpu-party-mean-offline | 156 ms | 155 ms | 158 ms | median | 600 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>cpu-party-mean-online | 6.66 ms | 6.42 ms | 6.75 ms | median | 600 |
| <a id="cpu-party-offline-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>cpu-party-offline | 178 ms | 177 ms | 180 ms | median | 600 |
| <a id="cpu-party-online-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>cpu-party-online | 6.91 ms | 6.77 ms | 7.33 ms | median | 600 |
| <a id="in-bytes-keygen-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>in-bytes-keygen | 65.4 kB | 65.4 kB | 65.4 kB | mean | 4 |
| <a id="in-bytes-later-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>in-bytes-later | 239 kB | 236 kB | 245 kB | mean | 600 |
| <a id="in-bytes-offline-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>in-bytes-offline | 179 kB | 177 kB | 184 kB | mean | 600 |
| <a id="in-bytes-online-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>in-bytes-online | 60.2 kB | 58.8 kB | 61.7 kB | mean | 600 |
| <a id="rounds-keygen-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>rounds-keygen | 9 | 9 | 9 | mean | 4 |
| <a id="rounds-offline-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>rounds-offline | 20.6 | 20.4 | 20.8 | mean | 512 |
| <a id="rounds-online-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>rounds-online | 2.26 | 2.19 | 2.37 | mean | 600 |
| <a id="rounds-online-p90-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>rounds-online-p90 | 3 | 2 | 27 | p90 | 600 |
| <a id="store-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>store | 31.9 kB | 31.7 kB | 32.1 kB | mean | 4 |
| <a id="store-pool-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>store-pool | 88.7 kB | 88.7 kB | 88.7 kB | mean | 4 |
| <a id="wall-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>wall | 484 ms | 480 ms | 492 ms | median | 600 |
| <a id="wall-first-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>wall-first | 838 ms | 837 ms | 976 ms | median | 4 |
| <a id="wall-keygen-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>wall-keygen | 18.1 ms | 17.8 ms | 18.3 ms | median | 4 |
| <a id="wall-offline-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>wall-offline | 469 ms | 466 ms | 475 ms | median | 600 |
| <a id="wall-online-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>wall-online | 13.6 ms | 13.3 ms | 14.7 ms | median | 600 |
| <a id="wall-online-p90-t2-n3-f1-batch16-parallel12-stock36-coordinator-signer"></a>wall-online-p90 | 22.6 ms | 12.4 ms | 565 ms | p90 | 600 |

<a id="t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>

## t = 2, n = 3, f = 1, batch = 16, parallel = 4, stock = 28, coordinator = signer

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>accept | 0.152 | 0.149 | 0.157 | mean | 3942 |
| <a id="bytes-first-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>bytes-first | 366 kB | 308 kB | 500 kB | mean | 4 |
| <a id="bytes-keygen-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>bytes-keygen | 48 kB | 48 kB | 48 kB | mean | 4 |
| <a id="bytes-later-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>bytes-later | 132 kB | 129 kB | 136 kB | mean | 600 |
| <a id="bytes-offline-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>bytes-offline | 106 kB | 104 kB | 108 kB | mean | 600 |
| <a id="bytes-online-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>bytes-online | 39.7 kB | 38.9 kB | 40.6 kB | mean | 600 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>coordinator-bytes-keygen | 118 kB | 118 kB | 118 kB | mean | 4 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>coordinator-bytes-later | 132 kB | 129 kB | 136 kB | mean | 600 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>coordinator-bytes-offline | 106 kB | 104 kB | 108 kB | mean | 600 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>coordinator-bytes-online | 25.8 kB | 24.5 kB | 27.3 kB | mean | 600 |
| <a id="cpu-coordinator-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>cpu-coordinator | 99.9 ms | 99.5 ms | 101 ms | median | 600 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>cpu-coordinator-keygen | 85.1 µs | 84.1 µs | 87.7 µs | median | 4 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>cpu-coordinator-offline | 95.4 ms | 94.6 ms | 96.4 ms | median | 600 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>cpu-coordinator-online | 4.94 ms | 4.4 ms | 5.66 ms | median | 600 |
| <a id="cpu-party-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>cpu-party | 110 ms | 109 ms | 112 ms | median | 600 |
| <a id="cpu-party-keygen-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>cpu-party-keygen | 11.4 ms | 11.3 ms | 11.4 ms | median | 4 |
| <a id="cpu-party-mean-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>cpu-party-mean | 99.4 ms | 98.3 ms | 101 ms | median | 600 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>cpu-party-mean-keygen | 9.37 ms | 9.34 ms | 9.38 ms | median | 4 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>cpu-party-mean-offline | 96.3 ms | 94.7 ms | 97.7 ms | median | 600 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>cpu-party-mean-online | 4.31 ms | 4.19 ms | 4.46 ms | median | 600 |
| <a id="cpu-party-offline-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>cpu-party-offline | 110 ms | 108 ms | 112 ms | median | 600 |
| <a id="cpu-party-online-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>cpu-party-online | 4.94 ms | 4.4 ms | 5.66 ms | median | 600 |
| <a id="in-bytes-keygen-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>in-bytes-keygen | 65.4 kB | 65.4 kB | 65.4 kB | mean | 4 |
| <a id="in-bytes-later-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>in-bytes-later | 150 kB | 147 kB | 154 kB | mean | 600 |
| <a id="in-bytes-offline-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>in-bytes-offline | 110 kB | 107 kB | 112 kB | mean | 600 |
| <a id="in-bytes-online-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>in-bytes-online | 40.3 kB | 38.9 kB | 41.5 kB | mean | 600 |
| <a id="rounds-keygen-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>rounds-keygen | 9 | 9 | 9 | mean | 4 |
| <a id="rounds-offline-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>rounds-offline | 20.7 | 20.5 | 20.8 | mean | 314 |
| <a id="rounds-online-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>rounds-online | 3.58 | 3.47 | 3.71 | mean | 600 |
| <a id="rounds-online-p90-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>rounds-online-p90 | 7 | 2 | 31 | p90 | 600 |
| <a id="store-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>store | 28.8 kB | 28.7 kB | 28.9 kB | mean | 4 |
| <a id="store-pool-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>store-pool | 77.4 kB | 77.4 kB | 77.4 kB | mean | 4 |
| <a id="wall-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>wall | 298 ms | 295 ms | 303 ms | median | 600 |
| <a id="wall-first-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>wall-first | 834 ms | 831 ms | 950 ms | median | 4 |
| <a id="wall-keygen-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>wall-keygen | 18 ms | 17.9 ms | 18.1 ms | median | 4 |
| <a id="wall-offline-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>wall-offline | 289 ms | 284 ms | 293 ms | median | 600 |
| <a id="wall-online-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>wall-online | 10.2 ms | 8.66 ms | 12.4 ms | median | 600 |
| <a id="wall-online-p90-t2-n3-f1-batch16-parallel4-stock28-coordinator-signer"></a>wall-online-p90 | 16 ms | 5.12 ms | 482 ms | p90 | 600 |

<a id="t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>

## t = 2, n = 3, f = 1, batch = 16, parallel = 6, stock = 30, coordinator = signer

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>accept | 0.143 | 0.131 | 0.166 | mean | 4191 |
| <a id="bytes-first-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>bytes-first | 374 kB | 310 kB | 519 kB | mean | 4 |
| <a id="bytes-keygen-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>bytes-keygen | 48 kB | 48 kB | 48 kB | mean | 4 |
| <a id="bytes-later-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>bytes-later | 153 kB | 144 kB | 159 kB | mean | 600 |
| <a id="bytes-offline-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>bytes-offline | 123 kB | 114 kB | 129 kB | mean | 600 |
| <a id="bytes-online-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>bytes-online | 46 kB | 42.9 kB | 47.2 kB | mean | 600 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>coordinator-bytes-keygen | 118 kB | 118 kB | 118 kB | mean | 4 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>coordinator-bytes-later | 153 kB | 144 kB | 159 kB | mean | 600 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>coordinator-bytes-offline | 123 kB | 114 kB | 129 kB | mean | 600 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>coordinator-bytes-online | 30 kB | 29.5 kB | 31 kB | mean | 600 |
| <a id="cpu-coordinator-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>cpu-coordinator | 121 ms | 118 ms | 121 ms | median | 600 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>cpu-coordinator-keygen | 82.5 µs | 82.1 µs | 84.7 µs | median | 4 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>cpu-coordinator-offline | 114 ms | 111 ms | 115 ms | median | 600 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>cpu-coordinator-online | 6.62 ms | 6.05 ms | 7.02 ms | median | 600 |
| <a id="cpu-party-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>cpu-party | 131 ms | 128 ms | 132 ms | median | 600 |
| <a id="cpu-party-keygen-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>cpu-party-keygen | 11.4 ms | 11.3 ms | 11.5 ms | median | 4 |
| <a id="cpu-party-mean-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>cpu-party-mean | 119 ms | 116 ms | 119 ms | median | 600 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>cpu-party-mean-keygen | 9.37 ms | 9.32 ms | 9.63 ms | median | 4 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>cpu-party-mean-offline | 114 ms | 111 ms | 115 ms | median | 600 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>cpu-party-mean-online | 5.29 ms | 5.06 ms | 5.35 ms | median | 600 |
| <a id="cpu-party-offline-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>cpu-party-offline | 130 ms | 126 ms | 131 ms | median | 600 |
| <a id="cpu-party-online-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>cpu-party-online | 6.62 ms | 6.05 ms | 7.02 ms | median | 600 |
| <a id="in-bytes-keygen-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>in-bytes-keygen | 65.4 kB | 65.4 kB | 65.4 kB | mean | 4 |
| <a id="in-bytes-later-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>in-bytes-later | 175 kB | 162 kB | 181 kB | mean | 600 |
| <a id="in-bytes-offline-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>in-bytes-offline | 128 kB | 118 kB | 134 kB | mean | 600 |
| <a id="in-bytes-online-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>in-bytes-online | 47 kB | 44.7 kB | 48.8 kB | mean | 600 |
| <a id="rounds-keygen-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>rounds-keygen | 9 | 9 | 9 | mean | 4 |
| <a id="rounds-offline-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>rounds-offline | 20.8 | 20.3 | 21.4 | mean | 370 |
| <a id="rounds-online-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>rounds-online | 3.1 | 3.03 | 3.2 | mean | 600 |
| <a id="rounds-online-p90-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>rounds-online-p90 | 5 | 2 | 30 | p90 | 600 |
| <a id="store-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>store | 29.7 kB | 29.2 kB | 29.9 kB | mean | 4 |
| <a id="store-pool-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>store-pool | 83 kB | 83 kB | 83 kB | mean | 4 |
| <a id="wall-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>wall | 357 ms | 348 ms | 358 ms | median | 600 |
| <a id="wall-first-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>wall-first | 842 ms | 835 ms | 983 ms | median | 4 |
| <a id="wall-keygen-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>wall-keygen | 18.1 ms | 18 ms | 18.8 ms | median | 4 |
| <a id="wall-offline-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>wall-offline | 342 ms | 333 ms | 344 ms | median | 600 |
| <a id="wall-online-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>wall-online | 14.7 ms | 12.7 ms | 16 ms | median | 600 |
| <a id="wall-online-p90-t2-n3-f1-batch16-parallel6-stock30-coordinator-signer"></a>wall-online-p90 | 17.7 ms | 7.21 ms | 557 ms | p90 | 600 |

<a id="t2-n3-f1"></a>

## t = 2, n = 3, f = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-t2-n3-f1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1"></a>verify-time | 99.1 µs | 99 µs | 99.2 µs | median | 1984 |
