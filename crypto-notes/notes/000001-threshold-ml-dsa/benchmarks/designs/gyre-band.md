# Measured costs: Majority Gyre with band opening

At 3 of 5 the rows cpu-party-mean-keygen and cpu-party-mean-reshare omit the party that the batch does not list, which acts there as a newcomer. See the [page](../../ideas/test-opened/band-opening.md), [specification](../../specs/gyre.md), [gyre](../../code/gyre).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *at once*: attempts signed in the same rounds (above 1, accept counts signatures over all attempts spent).

Costs of this design: *store-pool*: the ready attempts of one batch, which a member keeps in memory, at 4 bytes a value; *store-proof*: the proof of a move with its task, which holds both records; parties keep it after a resharing, and at 3 of 5 also after key generation; *bytes-attempt*: bytes sent for one attempt.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh gyre 3-of-4 3-of-5 7-of-10` | measured, 8 | `749216375a63` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh gyre 17-of-25` | measured, 8 | `749216375a63` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh gyre 67-of-100` | measured, 8 | `749216375a63` |

<a id="t3-n4-f1-batch32-at-once1"></a>

## t = 3, n = 4, f = 1, batch = 32, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-batch32-at-once1"></a>accept | 0.233 | 0.219 | 0.25 | mean | 288 |
| <a id="bytes-attempt-t3-n4-f1-batch32-at-once1"></a>bytes-attempt | 489 kB | 489 kB | 489 kB | mean | 288 |
| <a id="bytes-first-t3-n4-f1-batch32-at-once1"></a>bytes-first | 15.7 MB | 15.7 MB | 15.7 MB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-batch32-at-once1"></a>bytes-keygen | 84.8 kB | 84.8 kB | 84.8 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-batch32-at-once1"></a>bytes-later | 2.15 MB | 2 MB | 2.28 MB | mean | 67 |
| <a id="bytes-offline-t3-n4-f1-batch32-at-once1"></a>bytes-offline | 2.1 MB | 1.96 MB | 2.24 MB | mean | 67 |
| <a id="bytes-online-t3-n4-f1-batch32-at-once1"></a>bytes-online | 44.7 kB | 41.8 kB | 47.3 kB | mean | 67 |
| <a id="bytes-reshare-t3-n4-f1-batch32-at-once1"></a>bytes-reshare | 57.7 kB | 57.7 kB | 57.7 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-batch32-at-once1"></a>coordinator-bytes-keygen | 601 kB | 601 kB | 601 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-batch32-at-once1"></a>coordinator-bytes-later | 10.5 MB | 9.81 MB | 11.2 MB | mean | 67 |
| <a id="coordinator-bytes-offline-t3-n4-f1-batch32-at-once1"></a>coordinator-bytes-offline | 10.4 MB | 9.65 MB | 11 MB | mean | 67 |
| <a id="coordinator-bytes-online-t3-n4-f1-batch32-at-once1"></a>coordinator-bytes-online | 165 kB | 153 kB | 175 kB | mean | 67 |
| <a id="coordinator-bytes-reshare-t3-n4-f1-batch32-at-once1"></a>coordinator-bytes-reshare | 626 kB | 626 kB | 626 kB | mean | 3 |
| <a id="cpu-coordinator-t3-n4-f1-batch32-at-once1"></a>cpu-coordinator | 112 ms | 107 ms | 114 ms | median | 67 |
| <a id="cpu-coordinator-attempt-t3-n4-f1-batch32-at-once1"></a>cpu-coordinator-attempt | 25.1 ms | 25.1 ms | 25.2 ms | median | 288 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-batch32-at-once1"></a>cpu-coordinator-keygen | 6.07 ms | 6.05 ms | 6.11 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-batch32-at-once1"></a>cpu-coordinator-offline | 110 ms | 105 ms | 113 ms | median | 67 |
| <a id="cpu-coordinator-online-t3-n4-f1-batch32-at-once1"></a>cpu-coordinator-online | 1.76 ms | 1.7 ms | 1.81 ms | median | 67 |
| <a id="cpu-coordinator-reshare-t3-n4-f1-batch32-at-once1"></a>cpu-coordinator-reshare | 5.45 ms | 5.43 ms | 5.45 ms | median | 3 |
| <a id="cpu-party-t3-n4-f1-batch32-at-once1"></a>cpu-party | 194 ms | 185 ms | 199 ms | median | 67 |
| <a id="cpu-party-attempt-t3-n4-f1-batch32-at-once1"></a>cpu-party-attempt | 44.1 ms | 43.8 ms | 44.2 ms | median | 288 |
| <a id="cpu-party-keygen-t3-n4-f1-batch32-at-once1"></a>cpu-party-keygen | 10.5 ms | 10.4 ms | 10.5 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-batch32-at-once1"></a>cpu-party-mean | 192 ms | 183 ms | 196 ms | median | 67 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-batch32-at-once1"></a>cpu-party-mean-keygen | 9.9 ms | 9.88 ms | 9.99 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-batch32-at-once1"></a>cpu-party-mean-offline | 191 ms | 182 ms | 195 ms | median | 67 |
| <a id="cpu-party-mean-online-t3-n4-f1-batch32-at-once1"></a>cpu-party-mean-online | 1.36 ms | 1.36 ms | 1.44 ms | median | 67 |
| <a id="cpu-party-mean-reshare-t3-n4-f1-batch32-at-once1"></a>cpu-party-mean-reshare | 14.5 ms | 14.4 ms | 14.5 ms | median | 3 |
| <a id="cpu-party-offline-t3-n4-f1-batch32-at-once1"></a>cpu-party-offline | 193 ms | 184 ms | 197 ms | median | 67 |
| <a id="cpu-party-online-t3-n4-f1-batch32-at-once1"></a>cpu-party-online | 1.62 ms | 1.5 ms | 1.72 ms | median | 67 |
| <a id="cpu-party-reshare-t3-n4-f1-batch32-at-once1"></a>cpu-party-reshare | 14.9 ms | 14.7 ms | 15.1 ms | median | 3 |
| <a id="in-bytes-keygen-t3-n4-f1-batch32-at-once1"></a>in-bytes-keygen | 150 kB | 150 kB | 150 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-batch32-at-once1"></a>in-bytes-later | 2.64 MB | 2.45 MB | 2.8 MB | mean | 67 |
| <a id="in-bytes-offline-t3-n4-f1-batch32-at-once1"></a>in-bytes-offline | 2.59 MB | 2.41 MB | 2.76 MB | mean | 67 |
| <a id="in-bytes-online-t3-n4-f1-batch32-at-once1"></a>in-bytes-online | 41.2 kB | 38.4 kB | 43.8 kB | mean | 67 |
| <a id="in-bytes-reshare-t3-n4-f1-batch32-at-once1"></a>in-bytes-reshare | 157 kB | 157 kB | 157 kB | mean | 3 |
| <a id="rounds-keygen-t3-n4-f1-batch32-at-once1"></a>rounds-keygen | 18 | 18 | 18 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-batch32-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 9 |
| <a id="rounds-online-t3-n4-f1-batch32-at-once1"></a>rounds-online | 15 | 14.1 | 15.9 | mean | 67 |
| <a id="rounds-online-p90-t3-n4-f1-batch32-at-once1"></a>rounds-online-p90 | 27.8 | 11 | 35 | p90 | 67 |
| <a id="rounds-reshare-t3-n4-f1-batch32-at-once1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t3-n4-f1-batch32-at-once1"></a>store | 48.4 kB | 48.4 kB | 48.4 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-batch32-at-once1"></a>store-pool | 1.11 MB | 1.11 MB | 1.11 MB | mean | 1 |
| <a id="store-proof-t3-n4-f1-batch32-at-once1"></a>store-proof | 104 kB | 104 kB | 104 kB | mean | 3 |
| <a id="wall-t3-n4-f1-batch32-at-once1"></a>wall | 311 ms | 296 ms | 318 ms | median | 67 |
| <a id="wall-first-t3-n4-f1-batch32-at-once1"></a>wall-first | 2.24 s | 2.24 s | 2.25 s | median | 3 |
| <a id="wall-keygen-t3-n4-f1-batch32-at-once1"></a>wall-keygen | 17.2 ms | 17.1 ms | 17.2 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-batch32-at-once1"></a>wall-offline | 308 ms | 293 ms | 314 ms | median | 67 |
| <a id="wall-online-t3-n4-f1-batch32-at-once1"></a>wall-online | 3.36 ms | 3.29 ms | 3.57 ms | median | 67 |
| <a id="wall-online-p90-t3-n4-f1-batch32-at-once1"></a>wall-online-p90 | 6.06 ms | 2.3 ms | 16.1 ms | p90 | 67 |
| <a id="wall-reshare-t3-n4-f1-batch32-at-once1"></a>wall-reshare | 21.6 ms | 21.3 ms | 21.6 ms | median | 3 |

<a id="t3-n4-f1-batch32-at-once4"></a>

## t = 3, n = 4, f = 1, batch = 32, at once = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-batch32-at-once4"></a>accept | 0.172 | 0.172 | 0.172 | mean | 128 |
| <a id="bytes-attempt-t3-n4-f1-batch32-at-once4"></a>bytes-attempt | 489 kB | 489 kB | 489 kB | mean | 128 |
| <a id="bytes-first-t3-n4-f1-batch32-at-once4"></a>bytes-first | 15.8 MB | 15.8 MB | 15.8 MB | mean | 1 |
| <a id="bytes-keygen-t3-n4-f1-batch32-at-once4"></a>bytes-keygen | 84.8 kB | 84.8 kB | 84.8 kB | mean | 1 |
| <a id="bytes-later-t3-n4-f1-batch32-at-once4"></a>bytes-later | 2.9 MB | 2.9 MB | 2.9 MB | mean | 22 |
| <a id="bytes-offline-t3-n4-f1-batch32-at-once4"></a>bytes-offline | 2.85 MB | 2.85 MB | 2.85 MB | mean | 22 |
| <a id="bytes-online-t3-n4-f1-batch32-at-once4"></a>bytes-online | 57.9 kB | 57.9 kB | 57.9 kB | mean | 22 |
| <a id="bytes-reshare-t3-n4-f1-batch32-at-once4"></a>bytes-reshare | 57.7 kB | 57.7 kB | 57.7 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-batch32-at-once4"></a>coordinator-bytes-keygen | 601 kB | 601 kB | 601 kB | mean | 1 |
| <a id="coordinator-bytes-later-t3-n4-f1-batch32-at-once4"></a>coordinator-bytes-later | 14.3 MB | 14.3 MB | 14.3 MB | mean | 22 |
| <a id="coordinator-bytes-offline-t3-n4-f1-batch32-at-once4"></a>coordinator-bytes-offline | 14 MB | 14 MB | 14 MB | mean | 22 |
| <a id="coordinator-bytes-online-t3-n4-f1-batch32-at-once4"></a>coordinator-bytes-online | 217 kB | 217 kB | 217 kB | mean | 22 |
| <a id="coordinator-bytes-reshare-t3-n4-f1-batch32-at-once4"></a>coordinator-bytes-reshare | 626 kB | 626 kB | 626 kB | mean | 1 |
| <a id="cpu-coordinator-t3-n4-f1-batch32-at-once4"></a>cpu-coordinator | 149 ms | 149 ms | 149 ms | median | 22 |
| <a id="cpu-coordinator-attempt-t3-n4-f1-batch32-at-once4"></a>cpu-coordinator-attempt | 25.2 ms | 25.2 ms | 25.2 ms | median | 128 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-batch32-at-once4"></a>cpu-coordinator-keygen | 6.04 ms | 6.04 ms | 6.04 ms | median | 1 |
| <a id="cpu-coordinator-offline-t3-n4-f1-batch32-at-once4"></a>cpu-coordinator-offline | 147 ms | 147 ms | 147 ms | median | 22 |
| <a id="cpu-coordinator-online-t3-n4-f1-batch32-at-once4"></a>cpu-coordinator-online | 2.06 ms | 2.06 ms | 2.06 ms | median | 22 |
| <a id="cpu-coordinator-reshare-t3-n4-f1-batch32-at-once4"></a>cpu-coordinator-reshare | 5.42 ms | 5.42 ms | 5.42 ms | median | 1 |
| <a id="cpu-party-t3-n4-f1-batch32-at-once4"></a>cpu-party | 257 ms | 257 ms | 257 ms | median | 22 |
| <a id="cpu-party-attempt-t3-n4-f1-batch32-at-once4"></a>cpu-party-attempt | 44 ms | 44 ms | 44 ms | median | 128 |
| <a id="cpu-party-keygen-t3-n4-f1-batch32-at-once4"></a>cpu-party-keygen | 10.8 ms | 10.8 ms | 10.8 ms | median | 1 |
| <a id="cpu-party-mean-t3-n4-f1-batch32-at-once4"></a>cpu-party-mean | 255 ms | 255 ms | 255 ms | median | 22 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-batch32-at-once4"></a>cpu-party-mean-keygen | 9.89 ms | 9.89 ms | 9.89 ms | median | 1 |
| <a id="cpu-party-mean-offline-t3-n4-f1-batch32-at-once4"></a>cpu-party-mean-offline | 253 ms | 253 ms | 253 ms | median | 22 |
| <a id="cpu-party-mean-online-t3-n4-f1-batch32-at-once4"></a>cpu-party-mean-online | 1.63 ms | 1.63 ms | 1.63 ms | median | 22 |
| <a id="cpu-party-mean-reshare-t3-n4-f1-batch32-at-once4"></a>cpu-party-mean-reshare | 14.2 ms | 14.2 ms | 14.2 ms | median | 1 |
| <a id="cpu-party-offline-t3-n4-f1-batch32-at-once4"></a>cpu-party-offline | 256 ms | 256 ms | 256 ms | median | 22 |
| <a id="cpu-party-online-t3-n4-f1-batch32-at-once4"></a>cpu-party-online | 2.02 ms | 2.02 ms | 2.02 ms | median | 22 |
| <a id="cpu-party-reshare-t3-n4-f1-batch32-at-once4"></a>cpu-party-reshare | 14.5 ms | 14.5 ms | 14.5 ms | median | 1 |
| <a id="in-bytes-keygen-t3-n4-f1-batch32-at-once4"></a>in-bytes-keygen | 150 kB | 150 kB | 150 kB | mean | 1 |
| <a id="in-bytes-later-t3-n4-f1-batch32-at-once4"></a>in-bytes-later | 3.57 MB | 3.57 MB | 3.57 MB | mean | 22 |
| <a id="in-bytes-offline-t3-n4-f1-batch32-at-once4"></a>in-bytes-offline | 3.51 MB | 3.51 MB | 3.51 MB | mean | 22 |
| <a id="in-bytes-online-t3-n4-f1-batch32-at-once4"></a>in-bytes-online | 54.2 kB | 54.2 kB | 54.2 kB | mean | 22 |
| <a id="in-bytes-reshare-t3-n4-f1-batch32-at-once4"></a>in-bytes-reshare | 157 kB | 157 kB | 157 kB | mean | 1 |
| <a id="rounds-keygen-t3-n4-f1-batch32-at-once4"></a>rounds-keygen | 18 | 18 | 18 | mean | 1 |
| <a id="rounds-offline-t3-n4-f1-batch32-at-once4"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t3-n4-f1-batch32-at-once4"></a>rounds-online | 6.45 | 6.45 | 6.45 | mean | 22 |
| <a id="rounds-reshare-t3-n4-f1-batch32-at-once4"></a>rounds-reshare | 9 | 9 | 9 | mean | 1 |
| <a id="store-t3-n4-f1-batch32-at-once4"></a>store | 48.4 kB | 48.4 kB | 48.4 kB | mean | 1 |
| <a id="store-pool-t3-n4-f1-batch32-at-once4"></a>store-pool | 1.11 MB | 1.11 MB | 1.11 MB | mean | 1 |
| <a id="store-proof-t3-n4-f1-batch32-at-once4"></a>store-proof | 104 kB | 104 kB | 104 kB | mean | 1 |
| <a id="wall-t3-n4-f1-batch32-at-once4"></a>wall | 411 ms | 411 ms | 411 ms | median | 22 |
| <a id="wall-first-t3-n4-f1-batch32-at-once4"></a>wall-first | 2.25 s | 2.25 s | 2.25 s | median | 1 |
| <a id="wall-keygen-t3-n4-f1-batch32-at-once4"></a>wall-keygen | 17.1 ms | 17.1 ms | 17.1 ms | median | 1 |
| <a id="wall-offline-t3-n4-f1-batch32-at-once4"></a>wall-offline | 407 ms | 407 ms | 407 ms | median | 22 |
| <a id="wall-online-t3-n4-f1-batch32-at-once4"></a>wall-online | 4.16 ms | 4.16 ms | 4.16 ms | median | 22 |
| <a id="wall-reshare-t3-n4-f1-batch32-at-once4"></a>wall-reshare | 20.6 ms | 20.6 ms | 20.6 ms | median | 1 |

<a id="t3-n5-f1-batch32-at-once1"></a>

## t = 3, n = 5, f = 1, batch = 32, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-batch32-at-once1"></a>accept | 0.207 | 0.195 | 0.24 | mean | 352 |
| <a id="bytes-attempt-t3-n5-f1-batch32-at-once1"></a>bytes-attempt | 489 kB | 489 kB | 489 kB | mean | 352 |
| <a id="bytes-first-t3-n5-f1-batch32-at-once1"></a>bytes-first | 15.7 MB | 15.7 MB | 15.8 MB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f1-batch32-at-once1"></a>bytes-keygen | 148 kB | 148 kB | 148 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f1-batch32-at-once1"></a>bytes-later | 2.41 MB | 2.09 MB | 2.56 MB | mean | 73 |
| <a id="bytes-offline-t3-n5-f1-batch32-at-once1"></a>bytes-offline | 2.36 MB | 2.04 MB | 2.5 MB | mean | 73 |
| <a id="bytes-online-t3-n5-f1-batch32-at-once1"></a>bytes-online | 49.7 kB | 43.5 kB | 52.5 kB | mean | 73 |
| <a id="bytes-reshare-t3-n5-f1-batch32-at-once1"></a>bytes-reshare | 63 kB | 63 kB | 63 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-batch32-at-once1"></a>coordinator-bytes-keygen | 1.48 MB | 1.48 MB | 1.48 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f1-batch32-at-once1"></a>coordinator-bytes-later | 11.8 MB | 10.2 MB | 12.6 MB | mean | 73 |
| <a id="coordinator-bytes-offline-t3-n5-f1-batch32-at-once1"></a>coordinator-bytes-offline | 11.6 MB | 10.1 MB | 12.4 MB | mean | 73 |
| <a id="coordinator-bytes-online-t3-n5-f1-batch32-at-once1"></a>coordinator-bytes-online | 185 kB | 160 kB | 196 kB | mean | 73 |
| <a id="coordinator-bytes-reshare-t3-n5-f1-batch32-at-once1"></a>coordinator-bytes-reshare | 800 kB | 800 kB | 800 kB | mean | 3 |
| <a id="cpu-coordinator-t3-n5-f1-batch32-at-once1"></a>cpu-coordinator | 134 ms | 122 ms | 134 ms | median | 73 |
| <a id="cpu-coordinator-attempt-t3-n5-f1-batch32-at-once1"></a>cpu-coordinator-attempt | 25.7 ms | 25.7 ms | 25.8 ms | median | 352 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-batch32-at-once1"></a>cpu-coordinator-keygen | 12.3 ms | 12.3 ms | 12.3 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f1-batch32-at-once1"></a>cpu-coordinator-offline | 131 ms | 120 ms | 132 ms | median | 73 |
| <a id="cpu-coordinator-online-t3-n5-f1-batch32-at-once1"></a>cpu-coordinator-online | 2.05 ms | 1.91 ms | 2.06 ms | median | 73 |
| <a id="cpu-coordinator-reshare-t3-n5-f1-batch32-at-once1"></a>cpu-coordinator-reshare | 6.04 ms | 6.04 ms | 6.05 ms | median | 3 |
| <a id="cpu-party-t3-n5-f1-batch32-at-once1"></a>cpu-party | 226 ms | 205 ms | 227 ms | median | 73 |
| <a id="cpu-party-attempt-t3-n5-f1-batch32-at-once1"></a>cpu-party-attempt | 43.9 ms | 43.8 ms | 44 ms | median | 352 |
| <a id="cpu-party-keygen-t3-n5-f1-batch32-at-once1"></a>cpu-party-keygen | 27.3 ms | 27 ms | 27.9 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f1-batch32-at-once1"></a>cpu-party-mean | 224 ms | 203 ms | 224 ms | median | 73 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-batch32-at-once1"></a>cpu-party-mean-keygen | 26.2 ms | 26.1 ms | 26.6 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f1-batch32-at-once1"></a>cpu-party-mean-offline | 222 ms | 202 ms | 222 ms | median | 73 |
| <a id="cpu-party-mean-online-t3-n5-f1-batch32-at-once1"></a>cpu-party-mean-online | 1.59 ms | 1.45 ms | 1.59 ms | median | 73 |
| <a id="cpu-party-mean-reshare-t3-n5-f1-batch32-at-once1"></a>cpu-party-mean-reshare | 16.2 ms | 16.1 ms | 16.2 ms | median | 3 |
| <a id="cpu-party-offline-t3-n5-f1-batch32-at-once1"></a>cpu-party-offline | 225 ms | 204 ms | 225 ms | median | 73 |
| <a id="cpu-party-online-t3-n5-f1-batch32-at-once1"></a>cpu-party-online | 1.64 ms | 1.5 ms | 1.64 ms | median | 73 |
| <a id="cpu-party-reshare-t3-n5-f1-batch32-at-once1"></a>cpu-party-reshare | 16.6 ms | 16.5 ms | 16.8 ms | median | 3 |
| <a id="in-bytes-keygen-t3-n5-f1-batch32-at-once1"></a>in-bytes-keygen | 330 kB | 330 kB | 330 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f1-batch32-at-once1"></a>in-bytes-later | 2.96 MB | 2.56 MB | 3.14 MB | mean | 73 |
| <a id="in-bytes-offline-t3-n5-f1-batch32-at-once1"></a>in-bytes-offline | 2.91 MB | 2.52 MB | 3.09 MB | mean | 73 |
| <a id="in-bytes-online-t3-n5-f1-batch32-at-once1"></a>in-bytes-online | 46.2 kB | 40 kB | 49.1 kB | mean | 73 |
| <a id="in-bytes-reshare-t3-n5-f1-batch32-at-once1"></a>in-bytes-reshare | 170 kB | 170 kB | 170 kB | mean | 3 |
| <a id="rounds-keygen-t3-n5-f1-batch32-at-once1"></a>rounds-keygen | 27 | 27 | 27 | mean | 3 |
| <a id="rounds-offline-t3-n5-f1-batch32-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 11 |
| <a id="rounds-online-t3-n5-f1-batch32-at-once1"></a>rounds-online | 16.6 | 14.7 | 17.5 | mean | 73 |
| <a id="rounds-online-p90-t3-n5-f1-batch32-at-once1"></a>rounds-online-p90 | 35 | 12 | 44 | p90 | 73 |
| <a id="rounds-reshare-t3-n5-f1-batch32-at-once1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t3-n5-f1-batch32-at-once1"></a>store | 57.2 kB | 57.2 kB | 57.2 kB | mean | 3 |
| <a id="store-pool-t3-n5-f1-batch32-at-once1"></a>store-pool | 1.11 MB | 1.11 MB | 1.11 MB | mean | 1 |
| <a id="store-proof-t3-n5-f1-batch32-at-once1"></a>store-proof | 126 kB | 126 kB | 126 kB | mean | 3 |
| <a id="wall-t3-n5-f1-batch32-at-once1"></a>wall | 364 ms | 330 ms | 364 ms | median | 73 |
| <a id="wall-first-t3-n5-f1-batch32-at-once1"></a>wall-first | 2.28 s | 2.26 s | 2.28 s | median | 3 |
| <a id="wall-keygen-t3-n5-f1-batch32-at-once1"></a>wall-keygen | 41.5 ms | 40.9 ms | 42.3 ms | median | 3 |
| <a id="wall-offline-t3-n5-f1-batch32-at-once1"></a>wall-offline | 360 ms | 326 ms | 361 ms | median | 73 |
| <a id="wall-online-t3-n5-f1-batch32-at-once1"></a>wall-online | 3.75 ms | 3.46 ms | 3.76 ms | median | 73 |
| <a id="wall-online-p90-t3-n5-f1-batch32-at-once1"></a>wall-online-p90 | 7.82 ms | 2.46 ms | 9.86 ms | p90 | 73 |
| <a id="wall-reshare-t3-n5-f1-batch32-at-once1"></a>wall-reshare | 23.7 ms | 23.7 ms | 23.9 ms | median | 3 |

<a id="t3-n5-f1-batch32-at-once4"></a>

## t = 3, n = 5, f = 1, batch = 32, at once = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-batch32-at-once4"></a>accept | 0.172 | 0.172 | 0.172 | mean | 128 |
| <a id="bytes-attempt-t3-n5-f1-batch32-at-once4"></a>bytes-attempt | 489 kB | 489 kB | 489 kB | mean | 128 |
| <a id="bytes-first-t3-n5-f1-batch32-at-once4"></a>bytes-first | 15.7 MB | 15.7 MB | 15.7 MB | mean | 1 |
| <a id="bytes-keygen-t3-n5-f1-batch32-at-once4"></a>bytes-keygen | 148 kB | 148 kB | 148 kB | mean | 1 |
| <a id="bytes-later-t3-n5-f1-batch32-at-once4"></a>bytes-later | 2.9 MB | 2.9 MB | 2.9 MB | mean | 22 |
| <a id="bytes-offline-t3-n5-f1-batch32-at-once4"></a>bytes-offline | 2.85 MB | 2.85 MB | 2.85 MB | mean | 22 |
| <a id="bytes-online-t3-n5-f1-batch32-at-once4"></a>bytes-online | 57.9 kB | 57.9 kB | 57.9 kB | mean | 22 |
| <a id="bytes-reshare-t3-n5-f1-batch32-at-once4"></a>bytes-reshare | 63 kB | 63 kB | 63 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-batch32-at-once4"></a>coordinator-bytes-keygen | 1.48 MB | 1.48 MB | 1.48 MB | mean | 1 |
| <a id="coordinator-bytes-later-t3-n5-f1-batch32-at-once4"></a>coordinator-bytes-later | 14.3 MB | 14.3 MB | 14.3 MB | mean | 22 |
| <a id="coordinator-bytes-offline-t3-n5-f1-batch32-at-once4"></a>coordinator-bytes-offline | 14 MB | 14 MB | 14 MB | mean | 22 |
| <a id="coordinator-bytes-online-t3-n5-f1-batch32-at-once4"></a>coordinator-bytes-online | 217 kB | 217 kB | 217 kB | mean | 22 |
| <a id="coordinator-bytes-reshare-t3-n5-f1-batch32-at-once4"></a>coordinator-bytes-reshare | 800 kB | 800 kB | 800 kB | mean | 1 |
| <a id="cpu-coordinator-t3-n5-f1-batch32-at-once4"></a>cpu-coordinator | 152 ms | 152 ms | 152 ms | median | 22 |
| <a id="cpu-coordinator-attempt-t3-n5-f1-batch32-at-once4"></a>cpu-coordinator-attempt | 25.7 ms | 25.7 ms | 25.7 ms | median | 128 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-batch32-at-once4"></a>cpu-coordinator-keygen | 12.5 ms | 12.5 ms | 12.5 ms | median | 1 |
| <a id="cpu-coordinator-offline-t3-n5-f1-batch32-at-once4"></a>cpu-coordinator-offline | 150 ms | 150 ms | 150 ms | median | 22 |
| <a id="cpu-coordinator-online-t3-n5-f1-batch32-at-once4"></a>cpu-coordinator-online | 2.07 ms | 2.07 ms | 2.07 ms | median | 22 |
| <a id="cpu-coordinator-reshare-t3-n5-f1-batch32-at-once4"></a>cpu-coordinator-reshare | 6.03 ms | 6.03 ms | 6.03 ms | median | 1 |
| <a id="cpu-party-t3-n5-f1-batch32-at-once4"></a>cpu-party | 257 ms | 257 ms | 257 ms | median | 22 |
| <a id="cpu-party-attempt-t3-n5-f1-batch32-at-once4"></a>cpu-party-attempt | 43.9 ms | 43.9 ms | 43.9 ms | median | 128 |
| <a id="cpu-party-keygen-t3-n5-f1-batch32-at-once4"></a>cpu-party-keygen | 27.2 ms | 27.2 ms | 27.2 ms | median | 1 |
| <a id="cpu-party-mean-t3-n5-f1-batch32-at-once4"></a>cpu-party-mean | 254 ms | 254 ms | 254 ms | median | 22 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-batch32-at-once4"></a>cpu-party-mean-keygen | 26.4 ms | 26.4 ms | 26.4 ms | median | 1 |
| <a id="cpu-party-mean-offline-t3-n5-f1-batch32-at-once4"></a>cpu-party-mean-offline | 252 ms | 252 ms | 252 ms | median | 22 |
| <a id="cpu-party-mean-online-t3-n5-f1-batch32-at-once4"></a>cpu-party-mean-online | 1.51 ms | 1.51 ms | 1.51 ms | median | 22 |
| <a id="cpu-party-mean-reshare-t3-n5-f1-batch32-at-once4"></a>cpu-party-mean-reshare | 16 ms | 16 ms | 16 ms | median | 1 |
| <a id="cpu-party-offline-t3-n5-f1-batch32-at-once4"></a>cpu-party-offline | 256 ms | 256 ms | 256 ms | median | 22 |
| <a id="cpu-party-online-t3-n5-f1-batch32-at-once4"></a>cpu-party-online | 1.55 ms | 1.55 ms | 1.55 ms | median | 22 |
| <a id="cpu-party-reshare-t3-n5-f1-batch32-at-once4"></a>cpu-party-reshare | 16.6 ms | 16.6 ms | 16.6 ms | median | 1 |
| <a id="in-bytes-keygen-t3-n5-f1-batch32-at-once4"></a>in-bytes-keygen | 330 kB | 330 kB | 330 kB | mean | 1 |
| <a id="in-bytes-later-t3-n5-f1-batch32-at-once4"></a>in-bytes-later | 3.57 MB | 3.57 MB | 3.57 MB | mean | 22 |
| <a id="in-bytes-offline-t3-n5-f1-batch32-at-once4"></a>in-bytes-offline | 3.51 MB | 3.51 MB | 3.51 MB | mean | 22 |
| <a id="in-bytes-online-t3-n5-f1-batch32-at-once4"></a>in-bytes-online | 54.3 kB | 54.3 kB | 54.3 kB | mean | 22 |
| <a id="in-bytes-reshare-t3-n5-f1-batch32-at-once4"></a>in-bytes-reshare | 170 kB | 170 kB | 170 kB | mean | 1 |
| <a id="rounds-keygen-t3-n5-f1-batch32-at-once4"></a>rounds-keygen | 27 | 27 | 27 | mean | 1 |
| <a id="rounds-offline-t3-n5-f1-batch32-at-once4"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t3-n5-f1-batch32-at-once4"></a>rounds-online | 6.36 | 6.36 | 6.36 | mean | 22 |
| <a id="rounds-reshare-t3-n5-f1-batch32-at-once4"></a>rounds-reshare | 9 | 9 | 9 | mean | 1 |
| <a id="store-t3-n5-f1-batch32-at-once4"></a>store | 57.2 kB | 57.2 kB | 57.2 kB | mean | 1 |
| <a id="store-pool-t3-n5-f1-batch32-at-once4"></a>store-pool | 1.11 MB | 1.11 MB | 1.11 MB | mean | 1 |
| <a id="store-proof-t3-n5-f1-batch32-at-once4"></a>store-proof | 126 kB | 126 kB | 126 kB | mean | 1 |
| <a id="wall-t3-n5-f1-batch32-at-once4"></a>wall | 412 ms | 412 ms | 412 ms | median | 22 |
| <a id="wall-first-t3-n5-f1-batch32-at-once4"></a>wall-first | 2.26 s | 2.26 s | 2.26 s | median | 1 |
| <a id="wall-keygen-t3-n5-f1-batch32-at-once4"></a>wall-keygen | 41.7 ms | 41.7 ms | 41.7 ms | median | 1 |
| <a id="wall-offline-t3-n5-f1-batch32-at-once4"></a>wall-offline | 408 ms | 408 ms | 408 ms | median | 22 |
| <a id="wall-online-t3-n5-f1-batch32-at-once4"></a>wall-online | 3.65 ms | 3.65 ms | 3.65 ms | median | 22 |
| <a id="wall-reshare-t3-n5-f1-batch32-at-once4"></a>wall-reshare | 23.7 ms | 23.7 ms | 23.7 ms | median | 1 |

<a id="t7-n10-f3-batch32-at-once1"></a>

## t = 7, n = 10, f = 3, batch = 32, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch32-at-once1"></a>accept | 0.219 | 0.188 | 0.26 | mean | 320 |
| <a id="bytes-attempt-t7-n10-f3-batch32-at-once1"></a>bytes-attempt | 638 kB | 638 kB | 638 kB | mean | 320 |
| <a id="bytes-first-t7-n10-f3-batch32-at-once1"></a>bytes-first | 20.4 MB | 20.4 MB | 20.4 MB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f3-batch32-at-once1"></a>bytes-keygen | 126 kB | 126 kB | 126 kB | mean | 3 |
| <a id="bytes-later-t7-n10-f3-batch32-at-once1"></a>bytes-later | 2.97 MB | 2.49 MB | 3.46 MB | mean | 70 |
| <a id="bytes-offline-t7-n10-f3-batch32-at-once1"></a>bytes-offline | 2.91 MB | 2.45 MB | 3.4 MB | mean | 70 |
| <a id="bytes-online-t7-n10-f3-batch32-at-once1"></a>bytes-online | 50.1 kB | 42.8 kB | 57.8 kB | mean | 70 |
| <a id="bytes-reshare-t7-n10-f3-batch32-at-once1"></a>bytes-reshare | 113 kB | 113 kB | 113 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-batch32-at-once1"></a>coordinator-bytes-keygen | 3.27 MB | 3.27 MB | 3.27 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch32-at-once1"></a>coordinator-bytes-later | 36.8 MB | 30.9 MB | 43 MB | mean | 70 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch32-at-once1"></a>coordinator-bytes-offline | 35.5 MB | 29.8 MB | 41.4 MB | mean | 70 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch32-at-once1"></a>coordinator-bytes-online | 1.31 MB | 1.1 MB | 1.53 MB | mean | 70 |
| <a id="coordinator-bytes-reshare-t7-n10-f3-batch32-at-once1"></a>coordinator-bytes-reshare | 4.08 MB | 4.08 MB | 4.08 MB | mean | 3 |
| <a id="cpu-coordinator-t7-n10-f3-batch32-at-once1"></a>cpu-coordinator | 210 ms | 194 ms | 227 ms | median | 70 |
| <a id="cpu-coordinator-attempt-t7-n10-f3-batch32-at-once1"></a>cpu-coordinator-attempt | 45 ms | 44.9 ms | 45.2 ms | median | 320 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-batch32-at-once1"></a>cpu-coordinator-keygen | 14.8 ms | 14.8 ms | 15.3 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch32-at-once1"></a>cpu-coordinator-offline | 206 ms | 190 ms | 222 ms | median | 70 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch32-at-once1"></a>cpu-coordinator-online | 4.46 ms | 4.12 ms | 4.81 ms | median | 70 |
| <a id="cpu-coordinator-reshare-t7-n10-f3-batch32-at-once1"></a>cpu-coordinator-reshare | 16.9 ms | 16.8 ms | 16.9 ms | median | 3 |
| <a id="cpu-party-t7-n10-f3-batch32-at-once1"></a>cpu-party | 245 ms | 224 ms | 264 ms | median | 70 |
| <a id="cpu-party-attempt-t7-n10-f3-batch32-at-once1"></a>cpu-party-attempt | 52.4 ms | 52.4 ms | 52.7 ms | median | 320 |
| <a id="cpu-party-keygen-t7-n10-f3-batch32-at-once1"></a>cpu-party-keygen | 18.4 ms | 18.2 ms | 19 ms | median | 3 |
| <a id="cpu-party-mean-t7-n10-f3-batch32-at-once1"></a>cpu-party-mean | 237 ms | 218 ms | 257 ms | median | 70 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-batch32-at-once1"></a>cpu-party-mean-keygen | 17.7 ms | 17.5 ms | 17.8 ms | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch32-at-once1"></a>cpu-party-mean-offline | 234 ms | 215 ms | 254 ms | median | 70 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch32-at-once1"></a>cpu-party-mean-online | 2.73 ms | 2.52 ms | 2.95 ms | median | 70 |
| <a id="cpu-party-mean-reshare-t7-n10-f3-batch32-at-once1"></a>cpu-party-mean-reshare | 35.2 ms | 35 ms | 35.5 ms | median | 3 |
| <a id="cpu-party-offline-t7-n10-f3-batch32-at-once1"></a>cpu-party-offline | 242 ms | 222 ms | 261 ms | median | 70 |
| <a id="cpu-party-online-t7-n10-f3-batch32-at-once1"></a>cpu-party-online | 2.84 ms | 2.62 ms | 3.05 ms | median | 70 |
| <a id="cpu-party-reshare-t7-n10-f3-batch32-at-once1"></a>cpu-party-reshare | 47.7 ms | 47.6 ms | 47.9 ms | median | 3 |
| <a id="in-bytes-keygen-t7-n10-f3-batch32-at-once1"></a>in-bytes-keygen | 327 kB | 327 kB | 327 kB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f3-batch32-at-once1"></a>in-bytes-later | 3.68 MB | 3.09 MB | 4.3 MB | mean | 70 |
| <a id="in-bytes-offline-t7-n10-f3-batch32-at-once1"></a>in-bytes-offline | 3.55 MB | 2.98 MB | 4.14 MB | mean | 70 |
| <a id="in-bytes-online-t7-n10-f3-batch32-at-once1"></a>in-bytes-online | 131 kB | 110 kB | 153 kB | mean | 70 |
| <a id="in-bytes-reshare-t7-n10-f3-batch32-at-once1"></a>in-bytes-reshare | 408 kB | 408 kB | 408 kB | mean | 3 |
| <a id="rounds-keygen-t7-n10-f3-batch32-at-once1"></a>rounds-keygen | 18 | 18 | 18 | mean | 3 |
| <a id="rounds-offline-t7-n10-f3-batch32-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 10 |
| <a id="rounds-online-t7-n10-f3-batch32-at-once1"></a>rounds-online | 15.8 | 13.6 | 18.2 | mean | 70 |
| <a id="rounds-online-p90-t7-n10-f3-batch32-at-once1"></a>rounds-online-p90 | 29.3 | 11 | 50 | p90 | 70 |
| <a id="rounds-reshare-t7-n10-f3-batch32-at-once1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t7-n10-f3-batch32-at-once1"></a>store | 101 kB | 101 kB | 101 kB | mean | 3 |
| <a id="store-pool-t7-n10-f3-batch32-at-once1"></a>store-pool | 1.11 MB | 1.11 MB | 1.11 MB | mean | 1 |
| <a id="store-proof-t7-n10-f3-batch32-at-once1"></a>store-proof | 248 kB | 248 kB | 248 kB | mean | 3 |
| <a id="wall-t7-n10-f3-batch32-at-once1"></a>wall | 465 ms | 428 ms | 503 ms | median | 70 |
| <a id="wall-first-t7-n10-f3-batch32-at-once1"></a>wall-first | 3.16 s | 3.15 s | 3.17 s | median | 3 |
| <a id="wall-keygen-t7-n10-f3-batch32-at-once1"></a>wall-keygen | 35.3 ms | 34.5 ms | 35.5 ms | median | 3 |
| <a id="wall-offline-t7-n10-f3-batch32-at-once1"></a>wall-offline | 457 ms | 421 ms | 495 ms | median | 70 |
| <a id="wall-online-t7-n10-f3-batch32-at-once1"></a>wall-online | 7.46 ms | 6.87 ms | 8.01 ms | median | 70 |
| <a id="wall-online-p90-t7-n10-f3-batch32-at-once1"></a>wall-online-p90 | 14.3 ms | 5.02 ms | 24.8 ms | p90 | 70 |
| <a id="wall-reshare-t7-n10-f3-batch32-at-once1"></a>wall-reshare | 69 ms | 67.9 ms | 72.8 ms | median | 3 |

<a id="t7-n10-f3-batch32-at-once4"></a>

## t = 7, n = 10, f = 3, batch = 32, at once = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch32-at-once4"></a>accept | 0.131 | 0.131 | 0.131 | mean | 160 |
| <a id="bytes-attempt-t7-n10-f3-batch32-at-once4"></a>bytes-attempt | 638 kB | 638 kB | 638 kB | mean | 160 |
| <a id="bytes-first-t7-n10-f3-batch32-at-once4"></a>bytes-first | 20.4 MB | 20.4 MB | 20.4 MB | mean | 1 |
| <a id="bytes-keygen-t7-n10-f3-batch32-at-once4"></a>bytes-keygen | 126 kB | 126 kB | 126 kB | mean | 1 |
| <a id="bytes-later-t7-n10-f3-batch32-at-once4"></a>bytes-later | 4.93 MB | 4.93 MB | 4.93 MB | mean | 21 |
| <a id="bytes-offline-t7-n10-f3-batch32-at-once4"></a>bytes-offline | 4.86 MB | 4.86 MB | 4.86 MB | mean | 21 |
| <a id="bytes-online-t7-n10-f3-batch32-at-once4"></a>bytes-online | 75.9 kB | 75.9 kB | 75.9 kB | mean | 21 |
| <a id="bytes-reshare-t7-n10-f3-batch32-at-once4"></a>bytes-reshare | 113 kB | 113 kB | 113 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-batch32-at-once4"></a>coordinator-bytes-keygen | 3.27 MB | 3.27 MB | 3.27 MB | mean | 1 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch32-at-once4"></a>coordinator-bytes-later | 61.3 MB | 61.3 MB | 61.3 MB | mean | 21 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch32-at-once4"></a>coordinator-bytes-offline | 59.2 MB | 59.2 MB | 59.2 MB | mean | 21 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch32-at-once4"></a>coordinator-bytes-online | 2.13 MB | 2.13 MB | 2.13 MB | mean | 21 |
| <a id="coordinator-bytes-reshare-t7-n10-f3-batch32-at-once4"></a>coordinator-bytes-reshare | 4.08 MB | 4.08 MB | 4.08 MB | mean | 1 |
| <a id="cpu-coordinator-t7-n10-f3-batch32-at-once4"></a>cpu-coordinator | 350 ms | 350 ms | 350 ms | median | 21 |
| <a id="cpu-coordinator-attempt-t7-n10-f3-batch32-at-once4"></a>cpu-coordinator-attempt | 45.1 ms | 45.1 ms | 45.1 ms | median | 160 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-batch32-at-once4"></a>cpu-coordinator-keygen | 14.9 ms | 14.9 ms | 14.9 ms | median | 1 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch32-at-once4"></a>cpu-coordinator-offline | 344 ms | 344 ms | 344 ms | median | 21 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch32-at-once4"></a>cpu-coordinator-online | 6.47 ms | 6.47 ms | 6.47 ms | median | 21 |
| <a id="cpu-coordinator-reshare-t7-n10-f3-batch32-at-once4"></a>cpu-coordinator-reshare | 16.8 ms | 16.8 ms | 16.8 ms | median | 1 |
| <a id="cpu-party-t7-n10-f3-batch32-at-once4"></a>cpu-party | 402 ms | 402 ms | 402 ms | median | 21 |
| <a id="cpu-party-attempt-t7-n10-f3-batch32-at-once4"></a>cpu-party-attempt | 52.3 ms | 52.3 ms | 52.3 ms | median | 160 |
| <a id="cpu-party-keygen-t7-n10-f3-batch32-at-once4"></a>cpu-party-keygen | 18.2 ms | 18.2 ms | 18.2 ms | median | 1 |
| <a id="cpu-party-mean-t7-n10-f3-batch32-at-once4"></a>cpu-party-mean | 394 ms | 394 ms | 394 ms | median | 21 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-batch32-at-once4"></a>cpu-party-mean-keygen | 17.6 ms | 17.6 ms | 17.6 ms | median | 1 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch32-at-once4"></a>cpu-party-mean-offline | 391 ms | 391 ms | 391 ms | median | 21 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch32-at-once4"></a>cpu-party-mean-online | 3.86 ms | 3.86 ms | 3.86 ms | median | 21 |
| <a id="cpu-party-mean-reshare-t7-n10-f3-batch32-at-once4"></a>cpu-party-mean-reshare | 34.6 ms | 34.6 ms | 34.6 ms | median | 1 |
| <a id="cpu-party-offline-t7-n10-f3-batch32-at-once4"></a>cpu-party-offline | 399 ms | 399 ms | 399 ms | median | 21 |
| <a id="cpu-party-online-t7-n10-f3-batch32-at-once4"></a>cpu-party-online | 4.68 ms | 4.68 ms | 4.68 ms | median | 21 |
| <a id="cpu-party-reshare-t7-n10-f3-batch32-at-once4"></a>cpu-party-reshare | 46.8 ms | 46.8 ms | 46.8 ms | median | 1 |
| <a id="in-bytes-keygen-t7-n10-f3-batch32-at-once4"></a>in-bytes-keygen | 327 kB | 327 kB | 327 kB | mean | 1 |
| <a id="in-bytes-later-t7-n10-f3-batch32-at-once4"></a>in-bytes-later | 6.13 MB | 6.13 MB | 6.13 MB | mean | 21 |
| <a id="in-bytes-offline-t7-n10-f3-batch32-at-once4"></a>in-bytes-offline | 5.92 MB | 5.92 MB | 5.92 MB | mean | 21 |
| <a id="in-bytes-online-t7-n10-f3-batch32-at-once4"></a>in-bytes-online | 213 kB | 213 kB | 213 kB | mean | 21 |
| <a id="in-bytes-reshare-t7-n10-f3-batch32-at-once4"></a>in-bytes-reshare | 408 kB | 408 kB | 408 kB | mean | 1 |
| <a id="rounds-keygen-t7-n10-f3-batch32-at-once4"></a>rounds-keygen | 18 | 18 | 18 | mean | 1 |
| <a id="rounds-offline-t7-n10-f3-batch32-at-once4"></a>rounds-offline | 21 | 21 | 21 | mean | 5 |
| <a id="rounds-online-t7-n10-f3-batch32-at-once4"></a>rounds-online | 7.81 | 7.81 | 7.81 | mean | 21 |
| <a id="rounds-reshare-t7-n10-f3-batch32-at-once4"></a>rounds-reshare | 9 | 9 | 9 | mean | 1 |
| <a id="store-t7-n10-f3-batch32-at-once4"></a>store | 101 kB | 101 kB | 101 kB | mean | 1 |
| <a id="store-pool-t7-n10-f3-batch32-at-once4"></a>store-pool | 1.11 MB | 1.11 MB | 1.11 MB | mean | 1 |
| <a id="store-proof-t7-n10-f3-batch32-at-once4"></a>store-proof | 248 kB | 248 kB | 248 kB | mean | 1 |
| <a id="wall-t7-n10-f3-batch32-at-once4"></a>wall | 776 ms | 776 ms | 776 ms | median | 21 |
| <a id="wall-first-t7-n10-f3-batch32-at-once4"></a>wall-first | 3.21 s | 3.21 s | 3.21 s | median | 1 |
| <a id="wall-keygen-t7-n10-f3-batch32-at-once4"></a>wall-keygen | 34.7 ms | 34.7 ms | 34.7 ms | median | 1 |
| <a id="wall-offline-t7-n10-f3-batch32-at-once4"></a>wall-offline | 765 ms | 765 ms | 765 ms | median | 21 |
| <a id="wall-online-t7-n10-f3-batch32-at-once4"></a>wall-online | 11.7 ms | 11.7 ms | 11.7 ms | median | 21 |
| <a id="wall-reshare-t7-n10-f3-batch32-at-once4"></a>wall-reshare | 65.4 ms | 65.4 ms | 65.4 ms | median | 1 |

<a id="t17-n25-f8-batch32-at-once1"></a>

## t = 17, n = 25, f = 8, batch = 32, at once = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch32-at-once1"></a>accept | 0.163 | 0.144 | 0.18 | mean | 416 |
| <a id="bytes-attempt-t17-n25-f8-batch32-at-once1"></a>bytes-attempt | 705 kB | 705 kB | 705 kB | mean | 416 |
| <a id="bytes-first-t17-n25-f8-batch32-at-once1"></a>bytes-first | 22.6 MB | 22.6 MB | 22.6 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f8-batch32-at-once1"></a>bytes-keygen | 171 kB | 171 kB | 171 kB | mean | 3 |
| <a id="bytes-later-t17-n25-f8-batch32-at-once1"></a>bytes-later | 4.39 MB | 3.99 MB | 4.99 MB | mean | 68 |
| <a id="bytes-offline-t17-n25-f8-batch32-at-once1"></a>bytes-offline | 4.31 MB | 3.92 MB | 4.9 MB | mean | 68 |
| <a id="bytes-online-t17-n25-f8-batch32-at-once1"></a>bytes-online | 75.1 kB | 68.8 kB | 84.8 kB | mean | 68 |
| <a id="bytes-reshare-t17-n25-f8-batch32-at-once1"></a>bytes-reshare | 255 kB | 255 kB | 255 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch32-at-once1"></a>coordinator-bytes-keygen | 18.4 MB | 18.4 MB | 18.4 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch32-at-once1"></a>coordinator-bytes-later | 143 MB | 130 MB | 163 MB | mean | 68 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch32-at-once1"></a>coordinator-bytes-offline | 131 MB | 120 MB | 149 MB | mean | 68 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch32-at-once1"></a>coordinator-bytes-online | 11.7 MB | 10.6 MB | 13.3 MB | mean | 68 |
| <a id="coordinator-bytes-reshare-t17-n25-f8-batch32-at-once1"></a>coordinator-bytes-reshare | 27.4 MB | 27.4 MB | 27.4 MB | mean | 3 |
| <a id="cpu-coordinator-t17-n25-f8-batch32-at-once1"></a>cpu-coordinator | 557 ms | 543 ms | 615 ms | median | 68 |
| <a id="cpu-coordinator-attempt-t17-n25-f8-batch32-at-once1"></a>cpu-coordinator-attempt | 92.7 ms | 92.4 ms | 93.1 ms | median | 416 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch32-at-once1"></a>cpu-coordinator-keygen | 41.3 ms | 41.3 ms | 41.3 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch32-at-once1"></a>cpu-coordinator-offline | 539 ms | 526 ms | 595 ms | median | 68 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch32-at-once1"></a>cpu-coordinator-online | 18.1 ms | 17.7 ms | 19.9 ms | median | 68 |
| <a id="cpu-coordinator-reshare-t17-n25-f8-batch32-at-once1"></a>cpu-coordinator-reshare | 64.4 ms | 64.4 ms | 64.6 ms | median | 3 |
| <a id="cpu-party-t17-n25-f8-batch32-at-once1"></a>cpu-party | 384 ms | 375 ms | 423 ms | median | 68 |
| <a id="cpu-party-attempt-t17-n25-f8-batch32-at-once1"></a>cpu-party-attempt | 64.6 ms | 64.4 ms | 64.7 ms | median | 416 |
| <a id="cpu-party-keygen-t17-n25-f8-batch32-at-once1"></a>cpu-party-keygen | 38.1 ms | 38 ms | 38.4 ms | median | 3 |
| <a id="cpu-party-mean-t17-n25-f8-batch32-at-once1"></a>cpu-party-mean | 376 ms | 368 ms | 414 ms | median | 68 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch32-at-once1"></a>cpu-party-mean-keygen | 36.9 ms | 36.9 ms | 36.9 ms | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch32-at-once1"></a>cpu-party-mean-offline | 367 ms | 359 ms | 405 ms | median | 68 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch32-at-once1"></a>cpu-party-mean-online | 8.8 ms | 8.6 ms | 9.61 ms | median | 68 |
| <a id="cpu-party-mean-reshare-t17-n25-f8-batch32-at-once1"></a>cpu-party-mean-reshare | 89.2 ms | 89 ms | 89.5 ms | median | 3 |
| <a id="cpu-party-offline-t17-n25-f8-batch32-at-once1"></a>cpu-party-offline | 376 ms | 367 ms | 413 ms | median | 68 |
| <a id="cpu-party-online-t17-n25-f8-batch32-at-once1"></a>cpu-party-online | 9.67 ms | 9.22 ms | 10.4 ms | median | 68 |
| <a id="cpu-party-reshare-t17-n25-f8-batch32-at-once1"></a>cpu-party-reshare | 95.5 ms | 92.5 ms | 98.9 ms | median | 3 |
| <a id="in-bytes-keygen-t17-n25-f8-batch32-at-once1"></a>in-bytes-keygen | 734 kB | 734 kB | 734 kB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f8-batch32-at-once1"></a>in-bytes-later | 5.72 MB | 5.21 MB | 6.51 MB | mean | 68 |
| <a id="in-bytes-offline-t17-n25-f8-batch32-at-once1"></a>in-bytes-offline | 5.26 MB | 4.78 MB | 5.98 MB | mean | 68 |
| <a id="in-bytes-online-t17-n25-f8-batch32-at-once1"></a>in-bytes-online | 467 kB | 425 kB | 532 kB | mean | 68 |
| <a id="in-bytes-reshare-t17-n25-f8-batch32-at-once1"></a>in-bytes-reshare | 1.09 MB | 1.09 MB | 1.09 MB | mean | 3 |
| <a id="rounds-keygen-t17-n25-f8-batch32-at-once1"></a>rounds-keygen | 18 | 18 | 18 | mean | 3 |
| <a id="rounds-offline-t17-n25-f8-batch32-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 13 |
| <a id="rounds-online-t17-n25-f8-batch32-at-once1"></a>rounds-online | 20.5 | 18.8 | 23 | mean | 68 |
| <a id="rounds-online-p90-t17-n25-f8-batch32-at-once1"></a>rounds-online-p90 | 41.9 | 17 | 75 | p90 | 68 |
| <a id="rounds-reshare-t17-n25-f8-batch32-at-once1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t17-n25-f8-batch32-at-once1"></a>store | 233 kB | 233 kB | 233 kB | mean | 3 |
| <a id="store-pool-t17-n25-f8-batch32-at-once1"></a>store-pool | 1.11 MB | 1.11 MB | 1.11 MB | mean | 1 |
| <a id="store-proof-t17-n25-f8-batch32-at-once1"></a>store-proof | 616 kB | 616 kB | 616 kB | mean | 3 |
| <a id="wall-t17-n25-f8-batch32-at-once1"></a>wall | 967 ms | 941 ms | 1.07 s | median | 68 |
| <a id="wall-first-t17-n25-f8-batch32-at-once1"></a>wall-first | 5.17 s | 5.16 s | 5.34 s | median | 3 |
| <a id="wall-keygen-t17-n25-f8-batch32-at-once1"></a>wall-keygen | 81.3 ms | 81.2 ms | 81.7 ms | median | 3 |
| <a id="wall-offline-t17-n25-f8-batch32-at-once1"></a>wall-offline | 939 ms | 914 ms | 1.04 s | median | 68 |
| <a id="wall-online-t17-n25-f8-batch32-at-once1"></a>wall-online | 28.4 ms | 27.3 ms | 30.8 ms | median | 68 |
| <a id="wall-online-p90-t17-n25-f8-batch32-at-once1"></a>wall-online-p90 | 61.3 ms | 23.4 ms | 108 ms | p90 | 68 |
| <a id="wall-reshare-t17-n25-f8-batch32-at-once1"></a>wall-reshare | 163 ms | 160 ms | 167 ms | median | 3 |

<a id="t17-n25-f8-batch32-at-once4"></a>

## t = 17, n = 25, f = 8, batch = 32, at once = 4

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch32-at-once4"></a>accept | 0.144 | 0.144 | 0.144 | mean | 160 |
| <a id="bytes-attempt-t17-n25-f8-batch32-at-once4"></a>bytes-attempt | 705 kB | 705 kB | 705 kB | mean | 160 |
| <a id="bytes-first-t17-n25-f8-batch32-at-once4"></a>bytes-first | 22.6 MB | 22.6 MB | 22.6 MB | mean | 1 |
| <a id="bytes-keygen-t17-n25-f8-batch32-at-once4"></a>bytes-keygen | 171 kB | 171 kB | 171 kB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-batch32-at-once4"></a>bytes-later | 4.98 MB | 4.98 MB | 4.98 MB | mean | 23 |
| <a id="bytes-offline-t17-n25-f8-batch32-at-once4"></a>bytes-offline | 4.9 MB | 4.9 MB | 4.9 MB | mean | 23 |
| <a id="bytes-online-t17-n25-f8-batch32-at-once4"></a>bytes-online | 72.7 kB | 72.7 kB | 72.7 kB | mean | 23 |
| <a id="bytes-reshare-t17-n25-f8-batch32-at-once4"></a>bytes-reshare | 255 kB | 255 kB | 255 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch32-at-once4"></a>coordinator-bytes-keygen | 18.4 MB | 18.4 MB | 18.4 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch32-at-once4"></a>coordinator-bytes-later | 162 MB | 162 MB | 162 MB | mean | 23 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch32-at-once4"></a>coordinator-bytes-offline | 149 MB | 149 MB | 149 MB | mean | 23 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch32-at-once4"></a>coordinator-bytes-online | 12.9 MB | 12.9 MB | 12.9 MB | mean | 23 |
| <a id="coordinator-bytes-reshare-t17-n25-f8-batch32-at-once4"></a>coordinator-bytes-reshare | 27.4 MB | 27.4 MB | 27.4 MB | mean | 1 |
| <a id="cpu-coordinator-t17-n25-f8-batch32-at-once4"></a>cpu-coordinator | 666 ms | 666 ms | 666 ms | median | 23 |
| <a id="cpu-coordinator-attempt-t17-n25-f8-batch32-at-once4"></a>cpu-coordinator-attempt | 93 ms | 93 ms | 93 ms | median | 160 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch32-at-once4"></a>cpu-coordinator-keygen | 41 ms | 41 ms | 41 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch32-at-once4"></a>cpu-coordinator-offline | 647 ms | 647 ms | 647 ms | median | 23 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch32-at-once4"></a>cpu-coordinator-online | 19.1 ms | 19.1 ms | 19.1 ms | median | 23 |
| <a id="cpu-coordinator-reshare-t17-n25-f8-batch32-at-once4"></a>cpu-coordinator-reshare | 64.3 ms | 64.3 ms | 64.3 ms | median | 1 |
| <a id="cpu-party-t17-n25-f8-batch32-at-once4"></a>cpu-party | 455 ms | 455 ms | 455 ms | median | 23 |
| <a id="cpu-party-attempt-t17-n25-f8-batch32-at-once4"></a>cpu-party-attempt | 64.1 ms | 64.1 ms | 64.1 ms | median | 160 |
| <a id="cpu-party-keygen-t17-n25-f8-batch32-at-once4"></a>cpu-party-keygen | 38 ms | 38 ms | 38 ms | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-batch32-at-once4"></a>cpu-party-mean | 449 ms | 449 ms | 449 ms | median | 23 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch32-at-once4"></a>cpu-party-mean-keygen | 37 ms | 37 ms | 37 ms | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch32-at-once4"></a>cpu-party-mean-offline | 440 ms | 440 ms | 440 ms | median | 23 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch32-at-once4"></a>cpu-party-mean-online | 8.69 ms | 8.69 ms | 8.69 ms | median | 23 |
| <a id="cpu-party-mean-reshare-t17-n25-f8-batch32-at-once4"></a>cpu-party-mean-reshare | 90 ms | 90 ms | 90 ms | median | 1 |
| <a id="cpu-party-offline-t17-n25-f8-batch32-at-once4"></a>cpu-party-offline | 446 ms | 446 ms | 446 ms | median | 23 |
| <a id="cpu-party-online-t17-n25-f8-batch32-at-once4"></a>cpu-party-online | 8.83 ms | 8.83 ms | 8.83 ms | median | 23 |
| <a id="cpu-party-reshare-t17-n25-f8-batch32-at-once4"></a>cpu-party-reshare | 96.2 ms | 96.2 ms | 96.2 ms | median | 1 |
| <a id="in-bytes-keygen-t17-n25-f8-batch32-at-once4"></a>in-bytes-keygen | 734 kB | 734 kB | 734 kB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-batch32-at-once4"></a>in-bytes-later | 6.5 MB | 6.5 MB | 6.5 MB | mean | 23 |
| <a id="in-bytes-offline-t17-n25-f8-batch32-at-once4"></a>in-bytes-offline | 5.98 MB | 5.98 MB | 5.98 MB | mean | 23 |
| <a id="in-bytes-online-t17-n25-f8-batch32-at-once4"></a>in-bytes-online | 518 kB | 518 kB | 518 kB | mean | 23 |
| <a id="in-bytes-reshare-t17-n25-f8-batch32-at-once4"></a>in-bytes-reshare | 1.09 MB | 1.09 MB | 1.09 MB | mean | 1 |
| <a id="rounds-keygen-t17-n25-f8-batch32-at-once4"></a>rounds-keygen | 18 | 18 | 18 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-batch32-at-once4"></a>rounds-offline | 21 | 21 | 21 | mean | 5 |
| <a id="rounds-online-t17-n25-f8-batch32-at-once4"></a>rounds-online | 7.35 | 7.35 | 7.35 | mean | 23 |
| <a id="rounds-reshare-t17-n25-f8-batch32-at-once4"></a>rounds-reshare | 9 | 9 | 9 | mean | 1 |
| <a id="store-t17-n25-f8-batch32-at-once4"></a>store | 233 kB | 233 kB | 233 kB | mean | 1 |
| <a id="store-pool-t17-n25-f8-batch32-at-once4"></a>store-pool | 1.11 MB | 1.11 MB | 1.11 MB | mean | 1 |
| <a id="store-proof-t17-n25-f8-batch32-at-once4"></a>store-proof | 616 kB | 616 kB | 616 kB | mean | 1 |
| <a id="wall-t17-n25-f8-batch32-at-once4"></a>wall | 1.16 s | 1.16 s | 1.16 s | median | 23 |
| <a id="wall-first-t17-n25-f8-batch32-at-once4"></a>wall-first | 5.2 s | 5.2 s | 5.2 s | median | 1 |
| <a id="wall-keygen-t17-n25-f8-batch32-at-once4"></a>wall-keygen | 82.3 ms | 82.3 ms | 82.3 ms | median | 1 |
| <a id="wall-offline-t17-n25-f8-batch32-at-once4"></a>wall-offline | 1.14 s | 1.14 s | 1.14 s | median | 23 |
| <a id="wall-online-t17-n25-f8-batch32-at-once4"></a>wall-online | 28.6 ms | 28.6 ms | 28.6 ms | median | 23 |
| <a id="wall-reshare-t17-n25-f8-batch32-at-once4"></a>wall-reshare | 167 ms | 167 ms | 167 ms | median | 1 |

<a id="t67-n100-f33-batch16-at-once1"></a>

## t = 67, n = 100, f = 33, batch = 16, at once = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch16-at-once1"></a>accept | 0.203 | 0.188 | 0.219 | mean | 64 |
| <a id="bytes-attempt-t67-n100-f33-batch16-at-once1"></a>bytes-attempt | 750 kB | 750 kB | 750 kB | mean | 64 |
| <a id="bytes-first-t67-n100-f33-batch16-at-once1"></a>bytes-first | 12.1 MB | 12.1 MB | 12.1 MB | mean | 2 |
| <a id="bytes-keygen-t67-n100-f33-batch16-at-once1"></a>bytes-keygen | 326 kB | 326 kB | 326 kB | mean | 2 |
| <a id="bytes-later-t67-n100-f33-batch16-at-once1"></a>bytes-later | 3.79 MB | 3.52 MB | 4.11 MB | mean | 13 |
| <a id="bytes-offline-t67-n100-f33-batch16-at-once1"></a>bytes-offline | 3.69 MB | 3.43 MB | 4 MB | mean | 13 |
| <a id="bytes-online-t67-n100-f33-batch16-at-once1"></a>bytes-online | 99.8 kB | 93.4 kB | 107 kB | mean | 13 |
| <a id="bytes-reshare-t67-n100-f33-batch16-at-once1"></a>bytes-reshare | 975 kB | 975 kB | 975 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch16-at-once1"></a>coordinator-bytes-keygen | 323 MB | 323 MB | 323 MB | mean | 2 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch16-at-once1"></a>coordinator-bytes-later | 656 MB | 609 MB | 710 MB | mean | 13 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch16-at-once1"></a>coordinator-bytes-offline | 501 MB | 465 MB | 542 MB | mean | 13 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch16-at-once1"></a>coordinator-bytes-online | 155 MB | 144 MB | 168 MB | mean | 13 |
| <a id="coordinator-bytes-reshare-t67-n100-f33-batch16-at-once1"></a>coordinator-bytes-reshare | 564 MB | 564 MB | 564 MB | mean | 2 |
| <a id="cpu-coordinator-t67-n100-f33-batch16-at-once1"></a>cpu-coordinator | 1.9 s | 1.82 s | 1.97 s | median | 13 |
| <a id="cpu-coordinator-attempt-t67-n100-f33-batch16-at-once1"></a>cpu-coordinator-attempt | 348 ms | 347 ms | 349 ms | median | 64 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch16-at-once1"></a>cpu-coordinator-keygen | 273 ms | 272 ms | 273 ms | median | 2 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch16-at-once1"></a>cpu-coordinator-offline | 1.72 s | 1.65 s | 1.79 s | median | 13 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch16-at-once1"></a>cpu-coordinator-online | 173 ms | 167 ms | 180 ms | median | 13 |
| <a id="cpu-coordinator-reshare-t67-n100-f33-batch16-at-once1"></a>cpu-coordinator-reshare | 746 ms | 745 ms | 748 ms | median | 2 |
| <a id="cpu-party-t67-n100-f33-batch16-at-once1"></a>cpu-party | 702 ms | 673 ms | 730 ms | median | 13 |
| <a id="cpu-party-attempt-t67-n100-f33-batch16-at-once1"></a>cpu-party-attempt | 131 ms | 130 ms | 131 ms | median | 64 |
| <a id="cpu-party-keygen-t67-n100-f33-batch16-at-once1"></a>cpu-party-keygen | 207 ms | 201 ms | 214 ms | median | 2 |
| <a id="cpu-party-mean-t67-n100-f33-batch16-at-once1"></a>cpu-party-mean | 683 ms | 656 ms | 709 ms | median | 13 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch16-at-once1"></a>cpu-party-mean-keygen | 189 ms | 189 ms | 189 ms | median | 2 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch16-at-once1"></a>cpu-party-mean-offline | 628 ms | 604 ms | 652 ms | median | 13 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch16-at-once1"></a>cpu-party-mean-online | 54.5 ms | 52.4 ms | 56.6 ms | median | 13 |
| <a id="cpu-party-mean-reshare-t67-n100-f33-batch16-at-once1"></a>cpu-party-mean-reshare | 551 ms | 550 ms | 551 ms | median | 2 |
| <a id="cpu-party-offline-t67-n100-f33-batch16-at-once1"></a>cpu-party-offline | 647 ms | 620 ms | 674 ms | median | 13 |
| <a id="cpu-party-online-t67-n100-f33-batch16-at-once1"></a>cpu-party-online | 57.4 ms | 54.8 ms | 60.1 ms | median | 13 |
| <a id="cpu-party-reshare-t67-n100-f33-batch16-at-once1"></a>cpu-party-reshare | 579 ms | 578 ms | 581 ms | median | 2 |
| <a id="in-bytes-keygen-t67-n100-f33-batch16-at-once1"></a>in-bytes-keygen | 3.23 MB | 3.23 MB | 3.23 MB | mean | 2 |
| <a id="in-bytes-later-t67-n100-f33-batch16-at-once1"></a>in-bytes-later | 6.56 MB | 6.09 MB | 7.1 MB | mean | 13 |
| <a id="in-bytes-offline-t67-n100-f33-batch16-at-once1"></a>in-bytes-offline | 5.01 MB | 4.65 MB | 5.42 MB | mean | 13 |
| <a id="in-bytes-online-t67-n100-f33-batch16-at-once1"></a>in-bytes-online | 1.55 MB | 1.44 MB | 1.68 MB | mean | 13 |
| <a id="in-bytes-reshare-t67-n100-f33-batch16-at-once1"></a>in-bytes-reshare | 5.64 MB | 5.64 MB | 5.64 MB | mean | 2 |
| <a id="rounds-keygen-t67-n100-f33-batch16-at-once1"></a>rounds-keygen | 18 | 18 | 18 | mean | 2 |
| <a id="rounds-offline-t67-n100-f33-batch16-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t67-n100-f33-batch16-at-once1"></a>rounds-online | 17 | 16 | 18.2 | mean | 13 |
| <a id="rounds-reshare-t67-n100-f33-batch16-at-once1"></a>rounds-reshare | 9 | 9 | 9 | mean | 2 |
| <a id="store-t67-n100-f33-batch16-at-once1"></a>store | 892 kB | 892 kB | 892 kB | mean | 2 |
| <a id="store-pool-t67-n100-f33-batch16-at-once1"></a>store-pool | 557 kB | 557 kB | 557 kB | mean | 1 |
| <a id="store-proof-t67-n100-f33-batch16-at-once1"></a>store-proof | 2.6 MB | 2.6 MB | 2.6 MB | mean | 2 |
| <a id="wall-t67-n100-f33-batch16-at-once1"></a>wall | 2.67 s | 2.55 s | 2.79 s | median | 13 |
| <a id="wall-first-t67-n100-f33-batch16-at-once1"></a>wall-first | 8.2 s | 8.1 s | 8.3 s | median | 2 |
| <a id="wall-keygen-t67-n100-f33-batch16-at-once1"></a>wall-keygen | 504 ms | 492 ms | 516 ms | median | 2 |
| <a id="wall-offline-t67-n100-f33-batch16-at-once1"></a>wall-offline | 2.43 s | 2.32 s | 2.54 s | median | 13 |
| <a id="wall-online-t67-n100-f33-batch16-at-once1"></a>wall-online | 239 ms | 229 ms | 249 ms | median | 13 |
| <a id="wall-reshare-t67-n100-f33-batch16-at-once1"></a>wall-reshare | 1.35 s | 1.35 s | 1.36 s | median | 2 |

<a id="t67-n100-f33-batch16-at-once4"></a>

## t = 67, n = 100, f = 33, batch = 16, at once = 4

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch16-at-once4"></a>accept | 0.125 | 0.125 | 0.125 | mean | 48 |
| <a id="bytes-attempt-t67-n100-f33-batch16-at-once4"></a>bytes-attempt | 750 kB | 750 kB | 750 kB | mean | 48 |
| <a id="bytes-first-t67-n100-f33-batch16-at-once4"></a>bytes-first | 12.1 MB | 12.1 MB | 12.1 MB | mean | 1 |
| <a id="bytes-keygen-t67-n100-f33-batch16-at-once4"></a>bytes-keygen | 326 kB | 326 kB | 326 kB | mean | 1 |
| <a id="bytes-later-t67-n100-f33-batch16-at-once4"></a>bytes-later | 6.1 MB | 6.1 MB | 6.1 MB | mean | 6 |
| <a id="bytes-offline-t67-n100-f33-batch16-at-once4"></a>bytes-offline | 6 MB | 6 MB | 6 MB | mean | 6 |
| <a id="bytes-online-t67-n100-f33-batch16-at-once4"></a>bytes-online | 100 kB | 100 kB | 100 kB | mean | 6 |
| <a id="bytes-reshare-t67-n100-f33-batch16-at-once4"></a>bytes-reshare | 975 kB | 975 kB | 975 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch16-at-once4"></a>coordinator-bytes-keygen | 323 MB | 323 MB | 323 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch16-at-once4"></a>coordinator-bytes-later | 1.06 GB | 1.06 GB | 1.06 GB | mean | 6 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch16-at-once4"></a>coordinator-bytes-offline | 814 MB | 814 MB | 814 MB | mean | 6 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch16-at-once4"></a>coordinator-bytes-online | 246 MB | 246 MB | 246 MB | mean | 6 |
| <a id="coordinator-bytes-reshare-t67-n100-f33-batch16-at-once4"></a>coordinator-bytes-reshare | 564 MB | 564 MB | 564 MB | mean | 1 |
| <a id="cpu-coordinator-t67-n100-f33-batch16-at-once4"></a>cpu-coordinator | 3.07 s | 3.07 s | 3.07 s | median | 6 |
| <a id="cpu-coordinator-attempt-t67-n100-f33-batch16-at-once4"></a>cpu-coordinator-attempt | 345 ms | 345 ms | 345 ms | median | 48 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch16-at-once4"></a>cpu-coordinator-keygen | 275 ms | 275 ms | 275 ms | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch16-at-once4"></a>cpu-coordinator-offline | 2.76 s | 2.76 s | 2.76 s | median | 6 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch16-at-once4"></a>cpu-coordinator-online | 312 ms | 312 ms | 312 ms | median | 6 |
| <a id="cpu-coordinator-reshare-t67-n100-f33-batch16-at-once4"></a>cpu-coordinator-reshare | 748 ms | 748 ms | 748 ms | median | 1 |
| <a id="cpu-party-t67-n100-f33-batch16-at-once4"></a>cpu-party | 1.1 s | 1.1 s | 1.1 s | median | 6 |
| <a id="cpu-party-attempt-t67-n100-f33-batch16-at-once4"></a>cpu-party-attempt | 129 ms | 129 ms | 129 ms | median | 48 |
| <a id="cpu-party-keygen-t67-n100-f33-batch16-at-once4"></a>cpu-party-keygen | 198 ms | 198 ms | 198 ms | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch16-at-once4"></a>cpu-party-mean | 1.09 s | 1.09 s | 1.09 s | median | 6 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch16-at-once4"></a>cpu-party-mean-keygen | 189 ms | 189 ms | 189 ms | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch16-at-once4"></a>cpu-party-mean-offline | 1.02 s | 1.02 s | 1.02 s | median | 6 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch16-at-once4"></a>cpu-party-mean-online | 69.6 ms | 69.6 ms | 69.6 ms | median | 6 |
| <a id="cpu-party-mean-reshare-t67-n100-f33-batch16-at-once4"></a>cpu-party-mean-reshare | 555 ms | 555 ms | 555 ms | median | 1 |
| <a id="cpu-party-offline-t67-n100-f33-batch16-at-once4"></a>cpu-party-offline | 1.03 s | 1.03 s | 1.03 s | median | 6 |
| <a id="cpu-party-online-t67-n100-f33-batch16-at-once4"></a>cpu-party-online | 72 ms | 72 ms | 72 ms | median | 6 |
| <a id="cpu-party-reshare-t67-n100-f33-batch16-at-once4"></a>cpu-party-reshare | 584 ms | 584 ms | 584 ms | median | 1 |
| <a id="in-bytes-keygen-t67-n100-f33-batch16-at-once4"></a>in-bytes-keygen | 3.23 MB | 3.23 MB | 3.23 MB | mean | 1 |
| <a id="in-bytes-later-t67-n100-f33-batch16-at-once4"></a>in-bytes-later | 10.6 MB | 10.6 MB | 10.6 MB | mean | 6 |
| <a id="in-bytes-offline-t67-n100-f33-batch16-at-once4"></a>in-bytes-offline | 8.14 MB | 8.14 MB | 8.14 MB | mean | 6 |
| <a id="in-bytes-online-t67-n100-f33-batch16-at-once4"></a>in-bytes-online | 2.46 MB | 2.46 MB | 2.46 MB | mean | 6 |
| <a id="in-bytes-reshare-t67-n100-f33-batch16-at-once4"></a>in-bytes-reshare | 5.64 MB | 5.64 MB | 5.64 MB | mean | 1 |
| <a id="rounds-keygen-t67-n100-f33-batch16-at-once4"></a>rounds-keygen | 18 | 18 | 18 | mean | 1 |
| <a id="rounds-offline-t67-n100-f33-batch16-at-once4"></a>rounds-offline | 21 | 21 | 21 | mean | 3 |
| <a id="rounds-online-t67-n100-f33-batch16-at-once4"></a>rounds-online | 8.17 | 8.17 | 8.17 | mean | 6 |
| <a id="rounds-reshare-t67-n100-f33-batch16-at-once4"></a>rounds-reshare | 9 | 9 | 9 | mean | 1 |
| <a id="store-t67-n100-f33-batch16-at-once4"></a>store | 892 kB | 892 kB | 892 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch16-at-once4"></a>store-pool | 557 kB | 557 kB | 557 kB | mean | 1 |
| <a id="store-proof-t67-n100-f33-batch16-at-once4"></a>store-proof | 2.6 MB | 2.6 MB | 2.6 MB | mean | 1 |
| <a id="wall-t67-n100-f33-batch16-at-once4"></a>wall | 4.27 s | 4.27 s | 4.27 s | median | 6 |
| <a id="wall-first-t67-n100-f33-batch16-at-once4"></a>wall-first | 8 s | 8 s | 8 s | median | 1 |
| <a id="wall-keygen-t67-n100-f33-batch16-at-once4"></a>wall-keygen | 480 ms | 480 ms | 480 ms | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch16-at-once4"></a>wall-offline | 3.88 s | 3.88 s | 3.88 s | median | 6 |
| <a id="wall-online-t67-n100-f33-batch16-at-once4"></a>wall-online | 395 ms | 395 ms | 395 ms | median | 6 |
| <a id="wall-reshare-t67-n100-f33-batch16-at-once4"></a>wall-reshare | 1.36 s | 1.36 s | 1.36 s | median | 1 |
