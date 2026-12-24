# Measured costs: Rime on a ramp

At 17 of 25 the key is dealt and checked on one signer set, except for one run on the family of 30,000 holder sets, in which the parties generate it and check it on all signer sets. With all holder sets, one setting has each party keep only the share of one set; in the other, one party keeps all its pieces and passes over them at each Flag. The tables show this party's store for both settings. Key generation with all holder sets is given by sums of lengths and a projected check. One Commit is prepared ahead of each message. The row store counts what a party holds in memory. See the [page](../../ideas/test-split/rime-wider.md), [specification](../../specs/rime-wider.md), [rime-wider](../../code/rime-wider).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *sessions*: the option against copied states, with the next offer beside each Commit; *family*: holder sets in the family; *keygen*: how the key was made; *key-check*: the signer sets that the check of the key covers; *share*: what a party keeps of its pieces; *run*: how the value was obtained.

Costs of this design: *sessions*: sessions for a signature; *store-pool*: the state after Commit that waits for the message.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh rime-wider ramp-7-of-10 ramp-9-of-13 groups-3-of-10 groups-3-of-25 groups-3-of-64` | measured, 8 | `25bea41f1161` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh rime-wider ramp-13-of-19` | measured, 8 | `25bea41f1161` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh rime-wider ramp-17-of-25-30000` | measured, 8 | `25bea41f1161` |
| <a id="run-4"></a>4 | `taskset -c 0-24 bash code/bench.sh rime-wider ramp-17-of-25-30000 keygen=whole` | measured, 25 | `25bea41f1161` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh rime-wider ramp-17-of-25` | measured, 8 | `25bea41f1161` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh rime-wider ramp-17-of-25` | computed from the counts of a run, 8 | `25bea41f1161` |

<a id="t7-n10-f3-sessions-bound"></a>

## t = 7, n = 10, f = 3, sessions = bound

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-sessions-bound"></a>accept | 0.182 | 0.175 | 0.193 | mean | 5520 |
| <a id="bytes-first-t7-n10-f3-sessions-bound"></a>bytes-first | 23.6 kB | 19.5 kB | 31.6 kB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f3-sessions-bound"></a>bytes-keygen | 72.7 kB | 72.7 kB | 72.7 kB | mean | 3 |
| <a id="bytes-later-t7-n10-f3-sessions-bound"></a>bytes-later | 24.2 kB | 23.9 kB | 24.8 kB | mean | 600 |
| <a id="bytes-offline-t7-n10-f3-sessions-bound"></a>bytes-offline | 11.7 kB | 11.7 kB | 11.7 kB | mean | 600 |
| <a id="bytes-online-t7-n10-f3-sessions-bound"></a>bytes-online | 12.5 kB | 12.2 kB | 13.1 kB | mean | 600 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-sessions-bound"></a>coordinator-bytes-keygen | 6.66 MB | 6.66 MB | 6.66 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f3-sessions-bound"></a>coordinator-bytes-later | 138 kB | 135 kB | 142 kB | mean | 600 |
| <a id="coordinator-bytes-offline-t7-n10-f3-sessions-bound"></a>coordinator-bytes-offline | 2.77 kB | 2.77 kB | 2.77 kB | mean | 600 |
| <a id="coordinator-bytes-online-t7-n10-f3-sessions-bound"></a>coordinator-bytes-online | 135 kB | 132 kB | 140 kB | mean | 600 |
| <a id="cpu-coordinator-t7-n10-f3-sessions-bound"></a>cpu-coordinator | 1.18 ms | 1.16 ms | 1.18 ms | median | 600 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-sessions-bound"></a>cpu-coordinator-keygen | 21.4 ms | 21.4 ms | 21.5 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f3-sessions-bound"></a>cpu-coordinator-offline | 181 µs | 180 µs | 182 µs | median | 600 |
| <a id="cpu-coordinator-online-t7-n10-f3-sessions-bound"></a>cpu-coordinator-online | 996 µs | 978 µs | 1 ms | median | 600 |
| <a id="cpu-party-t7-n10-f3-sessions-bound"></a>cpu-party | 7.2 ms | 7.18 ms | 7.39 ms | median | 600 |
| <a id="cpu-party-keygen-t7-n10-f3-sessions-bound"></a>cpu-party-keygen | 139 ms | 138 ms | 139 ms | median | 3 |
| <a id="cpu-party-mean-t7-n10-f3-sessions-bound"></a>cpu-party-mean | 7.15 ms | 7.13 ms | 7.31 ms | median | 600 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-sessions-bound"></a>cpu-party-mean-keygen | 126 ms | 126 ms | 126 ms | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f3-sessions-bound"></a>cpu-party-mean-offline | 1.4 ms | 1.4 ms | 1.4 ms | median | 600 |
| <a id="cpu-party-mean-online-t7-n10-f3-sessions-bound"></a>cpu-party-mean-online | 5.76 ms | 5.73 ms | 5.91 ms | median | 600 |
| <a id="cpu-party-offline-t7-n10-f3-sessions-bound"></a>cpu-party-offline | 1.43 ms | 1.43 ms | 1.43 ms | median | 600 |
| <a id="cpu-party-online-t7-n10-f3-sessions-bound"></a>cpu-party-online | 5.78 ms | 5.76 ms | 5.97 ms | median | 600 |
| <a id="format-success-t7-n10-f3-sessions-bound"></a>format-success | 0.889 | 0.885 | 0.893 | mean | 675 |
| <a id="in-bytes-keygen-t7-n10-f3-sessions-bound"></a>in-bytes-keygen | 666 kB | 666 kB | 666 kB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f3-sessions-bound"></a>in-bytes-later | 19.7 kB | 19.2 kB | 20.3 kB | mean | 600 |
| <a id="in-bytes-offline-t7-n10-f3-sessions-bound"></a>in-bytes-offline | 395 B | 395 B | 395 B | mean | 600 |
| <a id="in-bytes-online-t7-n10-f3-sessions-bound"></a>in-bytes-online | 19.3 kB | 18.8 kB | 19.9 kB | mean | 600 |
| <a id="rounds-keygen-t7-n10-f3-sessions-bound"></a>rounds-keygen | 8 | 8 | 8 | mean | 3 |
| <a id="rounds-offline-t7-n10-f3-sessions-bound"></a>rounds-offline | 1 | 1 | 1 | mean | 603 |
| <a id="rounds-online-t7-n10-f3-sessions-bound"></a>rounds-online | 4.68 | 4.58 | 4.81 | mean | 600 |
| <a id="rounds-online-p90-t7-n10-f3-sessions-bound"></a>rounds-online-p90 | 9 | 3 | 17 | p90 | 600 |
| <a id="sessions-t7-n10-f3-sessions-bound"></a>sessions | 1.53 | 1.5 | 1.58 | mean | 600 |
| <a id="store-t7-n10-f3-sessions-bound"></a>store | 1.59 MB | 1.59 MB | 1.59 MB | mean | 3 |
| <a id="store-pool-t7-n10-f3-sessions-bound"></a>store-pool | 68.2 kB | 68.2 kB | 68.2 kB | mean | 1 |
| <a id="verify-bytes-t7-n10-f3-sessions-bound"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t7-n10-f3-sessions-bound"></a>wall | 8.46 ms | 8.46 ms | 8.64 ms | median | 600 |
| <a id="wall-first-t7-n10-f3-sessions-bound"></a>wall-first | 6.59 ms | 6.59 ms | 8.99 ms | median | 3 |
| <a id="wall-keygen-t7-n10-f3-sessions-bound"></a>wall-keygen | 164 ms | 163 ms | 165 ms | median | 3 |
| <a id="wall-offline-t7-n10-f3-sessions-bound"></a>wall-offline | 1.61 ms | 1.61 ms | 1.63 ms | median | 600 |
| <a id="wall-online-t7-n10-f3-sessions-bound"></a>wall-online | 6.84 ms | 6.83 ms | 7.02 ms | median | 600 |
| <a id="wall-online-p90-t7-n10-f3-sessions-bound"></a>wall-online-p90 | 13.7 ms | 4.78 ms | 24.6 ms | p90 | 600 |

<a id="t7-n10-f3"></a>

## t = 7, n = 10, f = 3

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3"></a>accept | 0.169 | 0.161 | 0.181 | mean | 5784 |
| <a id="bytes-first-t7-n10-f3"></a>bytes-first | 18 kB | 15.5 kB | 19.2 kB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f3"></a>bytes-keygen | 72.7 kB | 72.7 kB | 72.7 kB | mean | 3 |
| <a id="bytes-later-t7-n10-f3"></a>bytes-later | 24.6 kB | 24.3 kB | 24.8 kB | mean | 600 |
| <a id="bytes-offline-t7-n10-f3"></a>bytes-offline | 11.6 kB | 11.6 kB | 11.6 kB | mean | 600 |
| <a id="bytes-online-t7-n10-f3"></a>bytes-online | 13 kB | 12.7 kB | 13.2 kB | mean | 600 |
| <a id="coordinator-bytes-keygen-t7-n10-f3"></a>coordinator-bytes-keygen | 6.66 MB | 6.66 MB | 6.66 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f3"></a>coordinator-bytes-later | 140 kB | 139 kB | 142 kB | mean | 600 |
| <a id="coordinator-bytes-offline-t7-n10-f3"></a>coordinator-bytes-offline | 224 B | 224 B | 224 B | mean | 600 |
| <a id="coordinator-bytes-online-t7-n10-f3"></a>coordinator-bytes-online | 140 kB | 139 kB | 142 kB | mean | 600 |
| <a id="cpu-coordinator-t7-n10-f3"></a>cpu-coordinator | 1.1 ms | 1.09 ms | 1.11 ms | median | 600 |
| <a id="cpu-coordinator-keygen-t7-n10-f3"></a>cpu-coordinator-keygen | 21.4 ms | 21.3 ms | 21.4 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f3"></a>cpu-coordinator-offline | 174 µs | 174 µs | 175 µs | median | 600 |
| <a id="cpu-coordinator-online-t7-n10-f3"></a>cpu-coordinator-online | 925 µs | 911 µs | 941 µs | median | 600 |
| <a id="cpu-party-t7-n10-f3"></a>cpu-party | 7.67 ms | 7.61 ms | 7.75 ms | median | 600 |
| <a id="cpu-party-keygen-t7-n10-f3"></a>cpu-party-keygen | 138 ms | 137 ms | 138 ms | median | 3 |
| <a id="cpu-party-mean-t7-n10-f3"></a>cpu-party-mean | 7.47 ms | 7.46 ms | 7.55 ms | median | 600 |
| <a id="cpu-party-mean-keygen-t7-n10-f3"></a>cpu-party-mean-keygen | 123 ms | 123 ms | 124 ms | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f3"></a>cpu-party-mean-offline | 1.39 ms | 1.39 ms | 1.39 ms | median | 600 |
| <a id="cpu-party-mean-online-t7-n10-f3"></a>cpu-party-mean-online | 6.08 ms | 6.08 ms | 6.16 ms | median | 600 |
| <a id="cpu-party-offline-t7-n10-f3"></a>cpu-party-offline | 1.43 ms | 1.42 ms | 1.43 ms | median | 600 |
| <a id="cpu-party-online-t7-n10-f3"></a>cpu-party-online | 6.23 ms | 6.18 ms | 6.31 ms | median | 600 |
| <a id="format-success-t7-n10-f3"></a>format-success | 0.888 | 0.858 | 0.935 | mean | 676 |
| <a id="in-bytes-keygen-t7-n10-f3"></a>in-bytes-keygen | 666 kB | 666 kB | 666 kB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f3"></a>in-bytes-later | 20 kB | 19.8 kB | 20.3 kB | mean | 600 |
| <a id="in-bytes-offline-t7-n10-f3"></a>in-bytes-offline | 32 B | 32 B | 32 B | mean | 600 |
| <a id="in-bytes-online-t7-n10-f3"></a>in-bytes-online | 20 kB | 19.8 kB | 20.3 kB | mean | 600 |
| <a id="rounds-keygen-t7-n10-f3"></a>rounds-keygen | 8 | 8 | 8 | mean | 3 |
| <a id="rounds-offline-t7-n10-f3"></a>rounds-offline | 1 | 1 | 1 | mean | 600 |
| <a id="rounds-online-t7-n10-f3"></a>rounds-online | 4.91 | 4.84 | 4.99 | mean | 600 |
| <a id="rounds-online-p90-t7-n10-f3"></a>rounds-online-p90 | 9 | 3 | 22 | p90 | 600 |
| <a id="sessions-t7-n10-f3"></a>sessions | 1.61 | 1.59 | 1.63 | mean | 600 |
| <a id="store-t7-n10-f3"></a>store | 1.59 MB | 1.59 MB | 1.59 MB | mean | 3 |
| <a id="store-pool-t7-n10-f3"></a>store-pool | 67.8 kB | 67.8 kB | 67.8 kB | mean | 1 |
| <a id="verify-bytes-t7-n10-f3"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t7-n10-f3"></a>wall | 8.85 ms | 8.81 ms | 8.91 ms | median | 600 |
| <a id="wall-first-t7-n10-f3"></a>wall-first | 6.38 ms | 5.98 ms | 6.42 ms | median | 3 |
| <a id="wall-keygen-t7-n10-f3"></a>wall-keygen | 163 ms | 162 ms | 163 ms | median | 3 |
| <a id="wall-offline-t7-n10-f3"></a>wall-offline | 1.61 ms | 1.61 ms | 1.62 ms | median | 600 |
| <a id="wall-online-t7-n10-f3"></a>wall-online | 7.23 ms | 7.2 ms | 7.3 ms | median | 600 |
| <a id="wall-online-p90-t7-n10-f3"></a>wall-online-p90 | 14.1 ms | 4.77 ms | 33.1 ms | p90 | 600 |

<a id="t9-n13-f4-sessions-bound"></a>

## t = 9, n = 13, f = 4, sessions = bound

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-sessions-bound"></a>accept | 0.12 | 0.115 | 0.124 | mean | 4392 |
| <a id="bytes-first-t9-n13-f4-sessions-bound"></a>bytes-first | 30.1 kB | 21.7 kB | 47 kB | mean | 3 |
| <a id="bytes-keygen-t9-n13-f4-sessions-bound"></a>bytes-keygen | 159 kB | 159 kB | 159 kB | mean | 3 |
| <a id="bytes-later-t9-n13-f4-sessions-bound"></a>bytes-later | 35.1 kB | 34.3 kB | 36.3 kB | mean | 300 |
| <a id="bytes-offline-t9-n13-f4-sessions-bound"></a>bytes-offline | 17.4 kB | 17.4 kB | 17.4 kB | mean | 300 |
| <a id="bytes-online-t9-n13-f4-sessions-bound"></a>bytes-online | 17.7 kB | 16.8 kB | 18.9 kB | mean | 300 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-sessions-bound"></a>coordinator-bytes-keygen | 18.3 MB | 18.3 MB | 18.3 MB | mean | 3 |
| <a id="coordinator-bytes-later-t9-n13-f4-sessions-bound"></a>coordinator-bytes-later | 277 kB | 273 kB | 286 kB | mean | 300 |
| <a id="coordinator-bytes-offline-t9-n13-f4-sessions-bound"></a>coordinator-bytes-offline | 4.42 kB | 4.42 kB | 4.42 kB | mean | 300 |
| <a id="coordinator-bytes-online-t9-n13-f4-sessions-bound"></a>coordinator-bytes-online | 273 kB | 268 kB | 282 kB | mean | 300 |
| <a id="cpu-coordinator-t9-n13-f4-sessions-bound"></a>cpu-coordinator | 1.61 ms | 1.58 ms | 1.64 ms | median | 300 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-sessions-bound"></a>cpu-coordinator-keygen | 29.6 ms | 29.6 ms | 29.6 ms | median | 3 |
| <a id="cpu-coordinator-offline-t9-n13-f4-sessions-bound"></a>cpu-coordinator-offline | 336 µs | 335 µs | 336 µs | median | 300 |
| <a id="cpu-coordinator-online-t9-n13-f4-sessions-bound"></a>cpu-coordinator-online | 1.27 ms | 1.24 ms | 1.3 ms | median | 300 |
| <a id="cpu-party-t9-n13-f4-sessions-bound"></a>cpu-party | 12 ms | 11.9 ms | 12.3 ms | median | 300 |
| <a id="cpu-party-keygen-t9-n13-f4-sessions-bound"></a>cpu-party-keygen | 634 ms | 633 ms | 634 ms | median | 3 |
| <a id="cpu-party-mean-t9-n13-f4-sessions-bound"></a>cpu-party-mean | 11.9 ms | 11.8 ms | 12.2 ms | median | 300 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-sessions-bound"></a>cpu-party-mean-keygen | 574 ms | 574 ms | 576 ms | median | 3 |
| <a id="cpu-party-mean-offline-t9-n13-f4-sessions-bound"></a>cpu-party-mean-offline | 2.13 ms | 2.12 ms | 2.13 ms | median | 300 |
| <a id="cpu-party-mean-online-t9-n13-f4-sessions-bound"></a>cpu-party-mean-online | 9.78 ms | 9.73 ms | 10.1 ms | median | 300 |
| <a id="cpu-party-offline-t9-n13-f4-sessions-bound"></a>cpu-party-offline | 2.16 ms | 2.15 ms | 2.16 ms | median | 300 |
| <a id="cpu-party-online-t9-n13-f4-sessions-bound"></a>cpu-party-online | 9.82 ms | 9.78 ms | 10.1 ms | median | 300 |
| <a id="format-success-t9-n13-f4-sessions-bound"></a>format-success | 0.845 | 0.826 | 0.877 | mean | 355 |
| <a id="in-bytes-keygen-t9-n13-f4-sessions-bound"></a>in-bytes-keygen | 1.41 MB | 1.41 MB | 1.41 MB | mean | 3 |
| <a id="in-bytes-later-t9-n13-f4-sessions-bound"></a>in-bytes-later | 30.8 kB | 30.3 kB | 31.8 kB | mean | 300 |
| <a id="in-bytes-offline-t9-n13-f4-sessions-bound"></a>in-bytes-offline | 491 B | 491 B | 491 B | mean | 300 |
| <a id="in-bytes-online-t9-n13-f4-sessions-bound"></a>in-bytes-online | 30.3 kB | 29.8 kB | 31.3 kB | mean | 300 |
| <a id="rounds-keygen-t9-n13-f4-sessions-bound"></a>rounds-keygen | 8 | 8 | 8 | mean | 3 |
| <a id="rounds-offline-t9-n13-f4-sessions-bound"></a>rounds-offline | 1 | 1 | 1 | mean | 303 |
| <a id="rounds-online-t9-n13-f4-sessions-bound"></a>rounds-online | 5 | 4.89 | 5.18 | mean | 300 |
| <a id="rounds-online-p90-t9-n13-f4-sessions-bound"></a>rounds-online-p90 | 9 | 3 | 26 | p90 | 300 |
| <a id="sessions-t9-n13-f4-sessions-bound"></a>sessions | 1.63 | 1.6 | 1.68 | mean | 300 |
| <a id="store-t9-n13-f4-sessions-bound"></a>store | 6.6 MB | 6.6 MB | 6.6 MB | mean | 3 |
| <a id="store-pool-t9-n13-f4-sessions-bound"></a>store-pool | 102 kB | 102 kB | 102 kB | mean | 1 |
| <a id="verify-bytes-t9-n13-f4-sessions-bound"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t9-n13-f4-sessions-bound"></a>wall | 13.8 ms | 13.7 ms | 14.1 ms | median | 300 |
| <a id="wall-first-t9-n13-f4-sessions-bound"></a>wall-first | 9.03 ms | 9.02 ms | 14 ms | median | 3 |
| <a id="wall-keygen-t9-n13-f4-sessions-bound"></a>wall-keygen | 709 ms | 708 ms | 709 ms | median | 3 |
| <a id="wall-offline-t9-n13-f4-sessions-bound"></a>wall-offline | 2.52 ms | 2.51 ms | 2.52 ms | median | 300 |
| <a id="wall-online-t9-n13-f4-sessions-bound"></a>wall-online | 11.3 ms | 11.2 ms | 11.6 ms | median | 300 |
| <a id="wall-online-p90-t9-n13-f4-sessions-bound"></a>wall-online-p90 | 22.2 ms | 7.04 ms | 62.1 ms | p90 | 300 |

<a id="t9-n13-f4"></a>

## t = 9, n = 13, f = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4"></a>accept | 0.117 | 0.105 | 0.124 | mean | 4572 |
| <a id="bytes-first-t9-n13-f4"></a>bytes-first | 29.6 kB | 25 kB | 38.8 kB | mean | 3 |
| <a id="bytes-keygen-t9-n13-f4"></a>bytes-keygen | 159 kB | 159 kB | 159 kB | mean | 3 |
| <a id="bytes-later-t9-n13-f4"></a>bytes-later | 35.8 kB | 33.8 kB | 38.2 kB | mean | 300 |
| <a id="bytes-offline-t9-n13-f4"></a>bytes-offline | 17.4 kB | 17.4 kB | 17.4 kB | mean | 300 |
| <a id="bytes-online-t9-n13-f4"></a>bytes-online | 18.4 kB | 16.4 kB | 20.9 kB | mean | 300 |
| <a id="coordinator-bytes-keygen-t9-n13-f4"></a>coordinator-bytes-keygen | 18.3 MB | 18.3 MB | 18.3 MB | mean | 3 |
| <a id="coordinator-bytes-later-t9-n13-f4"></a>coordinator-bytes-later | 281 kB | 264 kB | 304 kB | mean | 300 |
| <a id="coordinator-bytes-offline-t9-n13-f4"></a>coordinator-bytes-offline | 288 B | 288 B | 288 B | mean | 300 |
| <a id="coordinator-bytes-online-t9-n13-f4"></a>coordinator-bytes-online | 281 kB | 264 kB | 304 kB | mean | 300 |
| <a id="cpu-coordinator-t9-n13-f4"></a>cpu-coordinator | 1.54 ms | 1.5 ms | 1.56 ms | median | 300 |
| <a id="cpu-coordinator-keygen-t9-n13-f4"></a>cpu-coordinator-keygen | 29.2 ms | 29.2 ms | 29.3 ms | median | 3 |
| <a id="cpu-coordinator-offline-t9-n13-f4"></a>cpu-coordinator-offline | 326 µs | 325 µs | 327 µs | median | 300 |
| <a id="cpu-coordinator-online-t9-n13-f4"></a>cpu-coordinator-online | 1.21 ms | 1.17 ms | 1.24 ms | median | 300 |
| <a id="cpu-party-t9-n13-f4"></a>cpu-party | 12.2 ms | 11.9 ms | 12.8 ms | median | 300 |
| <a id="cpu-party-keygen-t9-n13-f4"></a>cpu-party-keygen | 630 ms | 629 ms | 630 ms | median | 3 |
| <a id="cpu-party-mean-t9-n13-f4"></a>cpu-party-mean | 12.1 ms | 11.9 ms | 12.7 ms | median | 300 |
| <a id="cpu-party-mean-keygen-t9-n13-f4"></a>cpu-party-mean-keygen | 566 ms | 563 ms | 566 ms | median | 3 |
| <a id="cpu-party-mean-offline-t9-n13-f4"></a>cpu-party-mean-offline | 2.11 ms | 2.11 ms | 2.11 ms | median | 300 |
| <a id="cpu-party-mean-online-t9-n13-f4"></a>cpu-party-mean-online | 10 ms | 9.75 ms | 10.6 ms | median | 300 |
| <a id="cpu-party-offline-t9-n13-f4"></a>cpu-party-offline | 2.12 ms | 2.12 ms | 2.13 ms | median | 300 |
| <a id="cpu-party-online-t9-n13-f4"></a>cpu-party-online | 10.1 ms | 9.81 ms | 10.7 ms | median | 300 |
| <a id="format-success-t9-n13-f4"></a>format-success | 0.811 | 0.787 | 0.84 | mean | 370 |
| <a id="in-bytes-keygen-t9-n13-f4"></a>in-bytes-keygen | 1.41 MB | 1.41 MB | 1.41 MB | mean | 3 |
| <a id="in-bytes-later-t9-n13-f4"></a>in-bytes-later | 31.3 kB | 29.4 kB | 33.8 kB | mean | 300 |
| <a id="in-bytes-offline-t9-n13-f4"></a>in-bytes-offline | 32 B | 32 B | 32 B | mean | 300 |
| <a id="in-bytes-online-t9-n13-f4"></a>in-bytes-online | 31.2 kB | 29.3 kB | 33.7 kB | mean | 300 |
| <a id="rounds-keygen-t9-n13-f4"></a>rounds-keygen | 8 | 8 | 8 | mean | 3 |
| <a id="rounds-offline-t9-n13-f4"></a>rounds-offline | 1 | 1 | 1 | mean | 300 |
| <a id="rounds-online-t9-n13-f4"></a>rounds-online | 5.23 | 4.88 | 5.66 | mean | 300 |
| <a id="rounds-online-p90-t9-n13-f4"></a>rounds-online-p90 | 9 | 3 | 29 | p90 | 300 |
| <a id="sessions-t9-n13-f4"></a>sessions | 1.69 | 1.59 | 1.83 | mean | 300 |
| <a id="store-t9-n13-f4"></a>store | 6.6 MB | 6.6 MB | 6.6 MB | mean | 3 |
| <a id="store-pool-t9-n13-f4"></a>store-pool | 102 kB | 102 kB | 102 kB | mean | 1 |
| <a id="verify-bytes-t9-n13-f4"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t9-n13-f4"></a>wall | 14 ms | 13.7 ms | 14.7 ms | median | 300 |
| <a id="wall-first-t9-n13-f4"></a>wall-first | 9.95 ms | 9.92 ms | 13.3 ms | median | 3 |
| <a id="wall-keygen-t9-n13-f4"></a>wall-keygen | 701 ms | 698 ms | 702 ms | median | 3 |
| <a id="wall-offline-t9-n13-f4"></a>wall-offline | 2.49 ms | 2.49 ms | 2.49 ms | median | 300 |
| <a id="wall-online-t9-n13-f4"></a>wall-online | 11.5 ms | 11.2 ms | 12.2 ms | median | 300 |
| <a id="wall-online-p90-t9-n13-f4"></a>wall-online-p90 | 22 ms | 6.87 ms | 68.9 ms | p90 | 300 |

<a id="t13-n19-f6"></a>

## t = 13, n = 19, f = 6

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6"></a>accept | 0.0585 | 0.0566 | 0.0603 | mean | 41300 |
| <a id="bytes-first-t13-n19-f6"></a>bytes-first | 107 kB | 49.9 kB | 181 kB | mean | 3 |
| <a id="bytes-keygen-t13-n19-f6"></a>bytes-keygen | 4.83 MB | 4.83 MB | 4.83 MB | mean | 3 |
| <a id="bytes-later-t13-n19-f6"></a>bytes-later | 79.8 kB | 75 kB | 83 kB | mean | 1200 |
| <a id="bytes-offline-t13-n19-f6"></a>bytes-offline | 42.3 kB | 42.3 kB | 42.3 kB | mean | 1200 |
| <a id="bytes-online-t13-n19-f6"></a>bytes-online | 37.5 kB | 32.7 kB | 40.6 kB | mean | 1200 |
| <a id="coordinator-bytes-keygen-t13-n19-f6"></a>coordinator-bytes-keygen | 639 MB | 639 MB | 639 MB | mean | 3 |
| <a id="coordinator-bytes-later-t13-n19-f6"></a>coordinator-bytes-later | 981 kB | 921 kB | 1.02 MB | mean | 1200 |
| <a id="coordinator-bytes-offline-t13-n19-f6"></a>coordinator-bytes-offline | 416 B | 416 B | 416 B | mean | 1200 |
| <a id="coordinator-bytes-online-t13-n19-f6"></a>coordinator-bytes-online | 981 kB | 921 kB | 1.02 MB | mean | 1200 |
| <a id="cpu-coordinator-t13-n19-f6"></a>cpu-coordinator | 3.29 ms | 3.17 ms | 3.31 ms | median | 1200 |
| <a id="cpu-coordinator-keygen-t13-n19-f6"></a>cpu-coordinator-keygen | 200 ms | 199 ms | 200 ms | median | 3 |
| <a id="cpu-coordinator-offline-t13-n19-f6"></a>cpu-coordinator-offline | 1.12 ms | 1.12 ms | 1.12 ms | median | 1200 |
| <a id="cpu-coordinator-online-t13-n19-f6"></a>cpu-coordinator-online | 2.17 ms | 2.05 ms | 2.2 ms | median | 1200 |
| <a id="cpu-party-t13-n19-f6"></a>cpu-party | 103 ms | 99.4 ms | 105 ms | median | 1200 |
| <a id="cpu-party-keygen-t13-n19-f6"></a>cpu-party-keygen | 242 s | 241 s | 242 s | median | 3 |
| <a id="cpu-party-mean-t13-n19-f6"></a>cpu-party-mean | 102 ms | 98.2 ms | 103 ms | median | 1200 |
| <a id="cpu-party-mean-keygen-t13-n19-f6"></a>cpu-party-mean-keygen | 216 s | 215 s | 217 s | median | 3 |
| <a id="cpu-party-mean-offline-t13-n19-f6"></a>cpu-party-mean-offline | 4.65 ms | 4.64 ms | 4.65 ms | median | 1200 |
| <a id="cpu-party-mean-online-t13-n19-f6"></a>cpu-party-mean-online | 97.6 ms | 93.6 ms | 98.7 ms | median | 1200 |
| <a id="cpu-party-offline-t13-n19-f6"></a>cpu-party-offline | 4.69 ms | 4.68 ms | 4.69 ms | median | 1200 |
| <a id="cpu-party-online-t13-n19-f6"></a>cpu-party-online | 98.7 ms | 94.7 ms | 99.9 ms | median | 1200 |
| <a id="format-success-t13-n19-f6"></a>format-success | 0.742 | 0.718 | 0.783 | mean | 1618 |
| <a id="in-bytes-keygen-t13-n19-f6"></a>in-bytes-keygen | 33.6 MB | 33.6 MB | 33.6 MB | mean | 3 |
| <a id="in-bytes-later-t13-n19-f6"></a>in-bytes-later | 75.5 kB | 70.9 kB | 78.6 kB | mean | 1200 |
| <a id="in-bytes-offline-t13-n19-f6"></a>in-bytes-offline | 32 B | 32 B | 32 B | mean | 1200 |
| <a id="in-bytes-online-t13-n19-f6"></a>in-bytes-online | 75.5 kB | 70.8 kB | 78.6 kB | mean | 1200 |
| <a id="rounds-keygen-t13-n19-f6"></a>rounds-keygen | 8 | 8 | 8 | mean | 3 |
| <a id="rounds-offline-t13-n19-f6"></a>rounds-offline | 1 | 1 | 1 | mean | 1200 |
| <a id="rounds-online-t13-n19-f6"></a>rounds-online | 5.37 | 5 | 5.63 | mean | 1200 |
| <a id="rounds-online-p90-t13-n19-f6"></a>rounds-online-p90 | 10 | 3 | 29 | p90 | 1200 |
| <a id="sessions-t13-n19-f6"></a>sessions | 1.72 | 1.61 | 1.79 | mean | 1200 |
| <a id="store-t13-n19-f6"></a>store | 212 MB | 212 MB | 212 MB | mean | 3 |
| <a id="store-pool-t13-n19-f6"></a>store-pool | 226 kB | 226 kB | 226 kB | mean | 1 |
| <a id="verify-bytes-t13-n19-f6"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t13-n19-f6"></a>wall | 109 ms | 105 ms | 110 ms | median | 1200 |
| <a id="wall-first-t13-n19-f6"></a>wall-first | 167 ms | 140 ms | 231 ms | median | 3 |
| <a id="wall-keygen-t13-n19-f6"></a>wall-keygen | 243 s | 243 s | 243 s | median | 3 |
| <a id="wall-offline-t13-n19-f6"></a>wall-offline | 5.88 ms | 5.88 ms | 5.89 ms | median | 1200 |
| <a id="wall-online-t13-n19-f6"></a>wall-online | 103 ms | 98.8 ms | 104 ms | median | 1200 |
| <a id="wall-online-p90-t13-n19-f6"></a>wall-online-p90 | 179 ms | 57.1 ms | 542 ms | p90 | 1200 |

<a id="t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>

## t = 17, n = 25, f = 8, family = 30000, keygen = dealt, key-check = signer sets used

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>accept | 0.0156 | 0.0156 | 0.0156 | mean | 167581 |
| <a id="bytes-first-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>bytes-first | 447 kB | 447 kB | 447 kB | mean | 1 |
| <a id="bytes-keygen-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>bytes-keygen | 4.16 kB | 4.16 kB | 4.16 kB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>bytes-later | 362 kB | 362 kB | 362 kB | mean | 1000 |
| <a id="bytes-offline-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>bytes-offline | 218 kB | 218 kB | 218 kB | mean | 1000 |
| <a id="bytes-online-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>bytes-online | 145 kB | 145 kB | 145 kB | mean | 1000 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>coordinator-bytes-keygen | 8.93 MB | 8.93 MB | 8.93 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>coordinator-bytes-later | 6.07 MB | 6.07 MB | 6.07 MB | mean | 1000 |
| <a id="coordinator-bytes-offline-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>coordinator-bytes-offline | 544 B | 544 B | 544 B | mean | 1000 |
| <a id="coordinator-bytes-online-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>coordinator-bytes-online | 6.07 MB | 6.07 MB | 6.07 MB | mean | 1000 |
| <a id="cpu-coordinator-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>cpu-coordinator | 14.1 ms | 14.1 ms | 14.1 ms | median | 1000 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>cpu-coordinator-keygen | 6.1 s | 6.1 s | 6.1 s | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>cpu-coordinator-offline | 7.22 ms | 7.22 ms | 7.22 ms | median | 1000 |
| <a id="cpu-coordinator-online-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>cpu-coordinator-online | 6.83 ms | 6.83 ms | 6.83 ms | median | 1000 |
| <a id="cpu-party-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>cpu-party | 171 ms | 171 ms | 171 ms | median | 1000 |
| <a id="cpu-party-keygen-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>cpu-party-keygen | 2.27 s | 2.27 s | 2.27 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>cpu-party-mean | 170 ms | 170 ms | 170 ms | median | 1000 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>cpu-party-mean-keygen | 2.23 s | 2.23 s | 2.23 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>cpu-party-mean-offline | 23.9 ms | 23.9 ms | 23.9 ms | median | 1000 |
| <a id="cpu-party-mean-online-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>cpu-party-mean-online | 146 ms | 146 ms | 146 ms | median | 1000 |
| <a id="cpu-party-offline-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>cpu-party-offline | 24 ms | 24 ms | 24 ms | median | 1000 |
| <a id="cpu-party-online-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>cpu-party-online | 147 ms | 147 ms | 147 ms | median | 1000 |
| <a id="format-success-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>format-success | 0.63 | 0.63 | 0.63 | mean | 1588 |
| <a id="in-bytes-keygen-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>in-bytes-keygen | 363 kB | 363 kB | 363 kB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>in-bytes-later | 357 kB | 357 kB | 357 kB | mean | 1000 |
| <a id="in-bytes-offline-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>in-bytes-offline | 32 B | 32 B | 32 B | mean | 1000 |
| <a id="in-bytes-online-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>in-bytes-online | 357 kB | 357 kB | 357 kB | mean | 1000 |
| <a id="rounds-keygen-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>rounds-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>rounds-offline | 1 | 1 | 1 | mean | 1000 |
| <a id="rounds-online-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>rounds-online | 5.18 | 5.18 | 5.18 | mean | 1000 |
| <a id="rounds-online-p90-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>rounds-online-p90 | 10 | 3 | 26 | p90 | 1000 |
| <a id="sessions-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>sessions | 1.63 | 1.63 | 1.63 | mean | 1000 |
| <a id="store-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>store | 124 MB | 124 MB | 124 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>store-pool | 1.16 MB | 1.16 MB | 1.16 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>wall | 189 ms | 189 ms | 189 ms | median | 1000 |
| <a id="wall-first-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>wall-first | 258 ms | 258 ms | 258 ms | median | 1 |
| <a id="wall-keygen-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>wall-keygen | 8.37 s | 8.37 s | 8.37 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>wall-offline | 31.6 ms | 31.6 ms | 31.6 ms | median | 1000 |
| <a id="wall-online-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>wall-online | 157 ms | 157 ms | 157 ms | median | 1000 |
| <a id="wall-online-p90-t17-n25-f8-family30000-keygen-dealt-key-check-signer-sets-used"></a>wall-online-p90 | 314 ms | 86.1 ms | 887 ms | p90 | 1000 |

<a id="t17-n25-f8-family30000-keygen-whole"></a>

## t = 17, n = 25, f = 8, family = 30000, keygen = whole

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-family30000-keygen-whole"></a>accept | 0.0152 | 0.0152 | 0.0152 | mean | 168611 |
| <a id="bytes-first-t17-n25-f8-family30000-keygen-whole"></a>bytes-first | 657 kB | 657 kB | 657 kB | mean | 1 |
| <a id="bytes-keygen-t17-n25-f8-family30000-keygen-whole"></a>bytes-keygen | 3.56 MB | 3.56 MB | 3.56 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-family30000-keygen-whole"></a>bytes-later | 364 kB | 364 kB | 364 kB | mean | 1000 |
| <a id="bytes-offline-t17-n25-f8-family30000-keygen-whole"></a>bytes-offline | 218 kB | 218 kB | 218 kB | mean | 1000 |
| <a id="bytes-online-t17-n25-f8-family30000-keygen-whole"></a>bytes-online | 147 kB | 147 kB | 147 kB | mean | 1000 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-family30000-keygen-whole"></a>coordinator-bytes-keygen | 676 MB | 676 MB | 676 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-family30000-keygen-whole"></a>coordinator-bytes-later | 6.11 MB | 6.11 MB | 6.11 MB | mean | 1000 |
| <a id="coordinator-bytes-offline-t17-n25-f8-family30000-keygen-whole"></a>coordinator-bytes-offline | 544 B | 544 B | 544 B | mean | 1000 |
| <a id="coordinator-bytes-online-t17-n25-f8-family30000-keygen-whole"></a>coordinator-bytes-online | 6.11 MB | 6.11 MB | 6.11 MB | mean | 1000 |
| <a id="cpu-coordinator-t17-n25-f8-family30000-keygen-whole"></a>cpu-coordinator | 14.1 ms | 14.1 ms | 14.1 ms | median | 1000 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-family30000-keygen-whole"></a>cpu-coordinator-keygen | 181 ms | 181 ms | 181 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-family30000-keygen-whole"></a>cpu-coordinator-offline | 7.24 ms | 7.24 ms | 7.24 ms | median | 1000 |
| <a id="cpu-coordinator-online-t17-n25-f8-family30000-keygen-whole"></a>cpu-coordinator-online | 6.88 ms | 6.88 ms | 6.88 ms | median | 1000 |
| <a id="cpu-party-t17-n25-f8-family30000-keygen-whole"></a>cpu-party | 176 ms | 176 ms | 176 ms | median | 1000 |
| <a id="cpu-party-keygen-t17-n25-f8-family30000-keygen-whole"></a>cpu-party-keygen | 5,669 s | 5,669 s | 5,669 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-family30000-keygen-whole"></a>cpu-party-mean | 176 ms | 176 ms | 176 ms | median | 1000 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-family30000-keygen-whole"></a>cpu-party-mean-keygen | 5,351 s | 5,351 s | 5,351 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-family30000-keygen-whole"></a>cpu-party-mean-offline | 23.7 ms | 23.7 ms | 23.7 ms | median | 1000 |
| <a id="cpu-party-mean-online-t17-n25-f8-family30000-keygen-whole"></a>cpu-party-mean-online | 152 ms | 152 ms | 152 ms | median | 1000 |
| <a id="cpu-party-offline-t17-n25-f8-family30000-keygen-whole"></a>cpu-party-offline | 23.8 ms | 23.8 ms | 23.8 ms | median | 1000 |
| <a id="cpu-party-online-t17-n25-f8-family30000-keygen-whole"></a>cpu-party-online | 153 ms | 153 ms | 153 ms | median | 1000 |
| <a id="format-success-t17-n25-f8-family30000-keygen-whole"></a>format-success | 0.612 | 0.612 | 0.612 | mean | 1633 |
| <a id="in-bytes-keygen-t17-n25-f8-family30000-keygen-whole"></a>in-bytes-keygen | 27 MB | 27 MB | 27 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-family30000-keygen-whole"></a>in-bytes-later | 360 kB | 360 kB | 360 kB | mean | 1000 |
| <a id="in-bytes-offline-t17-n25-f8-family30000-keygen-whole"></a>in-bytes-offline | 32 B | 32 B | 32 B | mean | 1000 |
| <a id="in-bytes-online-t17-n25-f8-family30000-keygen-whole"></a>in-bytes-online | 359 kB | 359 kB | 359 kB | mean | 1000 |
| <a id="rounds-keygen-t17-n25-f8-family30000-keygen-whole"></a>rounds-keygen | 8 | 8 | 8 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-family30000-keygen-whole"></a>rounds-offline | 1 | 1 | 1 | mean | 1000 |
| <a id="rounds-online-t17-n25-f8-family30000-keygen-whole"></a>rounds-online | 5.23 | 5.23 | 5.23 | mean | 1000 |
| <a id="rounds-online-p90-t17-n25-f8-family30000-keygen-whole"></a>rounds-online-p90 | 10 | 3 | 25 | p90 | 1000 |
| <a id="sessions-t17-n25-f8-family30000-keygen-whole"></a>sessions | 1.64 | 1.64 | 1.64 | mean | 1000 |
| <a id="store-t17-n25-f8-family30000-keygen-whole"></a>store | 125 MB | 125 MB | 125 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-family30000-keygen-whole"></a>store-pool | 1.16 MB | 1.16 MB | 1.16 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f8-family30000-keygen-whole"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t17-n25-f8-family30000-keygen-whole"></a>wall | 194 ms | 194 ms | 194 ms | median | 1000 |
| <a id="wall-first-t17-n25-f8-family30000-keygen-whole"></a>wall-first | 353 ms | 353 ms | 353 ms | median | 1 |
| <a id="wall-keygen-t17-n25-f8-family30000-keygen-whole"></a>wall-keygen | 5,671 s | 5,671 s | 5,671 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-family30000-keygen-whole"></a>wall-offline | 31.4 ms | 31.4 ms | 31.4 ms | median | 1000 |
| <a id="wall-online-t17-n25-f8-family30000-keygen-whole"></a>wall-online | 162 ms | 162 ms | 162 ms | median | 1000 |
| <a id="wall-online-p90-t17-n25-f8-family30000-keygen-whole"></a>wall-online-p90 | 322 ms | 88.4 ms | 787 ms | p90 | 1000 |

<a id="t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>

## t = 17, n = 25, f = 8, keygen = dealt, key-check = signer sets used, share = cached for one set

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>accept | 0.0272 | 0.0272 | 0.0272 | mean | 82750 |
| <a id="bytes-first-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>bytes-first | 113 kB | 113 kB | 113 kB | mean | 1 |
| <a id="bytes-keygen-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>bytes-keygen | 4.16 kB | 4.16 kB | 4.16 kB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>bytes-later | 182 kB | 182 kB | 182 kB | mean | 1000 |
| <a id="bytes-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>bytes-offline | 106 kB | 106 kB | 106 kB | mean | 1000 |
| <a id="bytes-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>bytes-online | 76.6 kB | 76.6 kB | 76.6 kB | mean | 1000 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>coordinator-bytes-keygen | 589 MB | 589 MB | 589 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>coordinator-bytes-later | 3.03 MB | 3.03 MB | 3.03 MB | mean | 1000 |
| <a id="coordinator-bytes-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>coordinator-bytes-offline | 544 B | 544 B | 544 B | mean | 1000 |
| <a id="coordinator-bytes-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>coordinator-bytes-online | 3.03 MB | 3.03 MB | 3.03 MB | mean | 1000 |
| <a id="cpu-coordinator-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>cpu-coordinator | 7.26 ms | 7.26 ms | 7.26 ms | median | 1000 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>cpu-coordinator-keygen | 428 s | 428 s | 428 s | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>cpu-coordinator-offline | 3.38 ms | 3.38 ms | 3.38 ms | median | 1000 |
| <a id="cpu-coordinator-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>cpu-coordinator-online | 3.88 ms | 3.88 ms | 3.88 ms | median | 1000 |
| <a id="cpu-party-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>cpu-party | 63.6 ms | 63.6 ms | 63.6 ms | median | 1000 |
| <a id="cpu-party-keygen-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>cpu-party-keygen | 146 s | 146 s | 146 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>cpu-party-mean | 63.2 ms | 63.2 ms | 63.2 ms | median | 1000 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>cpu-party-mean-keygen | 145 s | 145 s | 145 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>cpu-party-mean-offline | 11.5 ms | 11.5 ms | 11.5 ms | median | 1000 |
| <a id="cpu-party-mean-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>cpu-party-mean-online | 51.7 ms | 51.7 ms | 51.7 ms | median | 1000 |
| <a id="cpu-party-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>cpu-party-offline | 11.6 ms | 11.6 ms | 11.6 ms | median | 1000 |
| <a id="cpu-party-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>cpu-party-online | 52 ms | 52 ms | 52 ms | median | 1000 |
| <a id="format-success-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>format-success | 0.696 | 0.696 | 0.696 | mean | 1437 |
| <a id="in-bytes-keygen-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>in-bytes-keygen | 23.5 MB | 23.5 MB | 23.5 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>in-bytes-later | 178 kB | 178 kB | 178 kB | mean | 1000 |
| <a id="in-bytes-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>in-bytes-offline | 32 B | 32 B | 32 B | mean | 1000 |
| <a id="in-bytes-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>in-bytes-online | 178 kB | 178 kB | 178 kB | mean | 1000 |
| <a id="rounds-keygen-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>rounds-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>rounds-offline | 1 | 1 | 1 | mean | 1000 |
| <a id="rounds-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>rounds-online | 5.2 | 5.2 | 5.2 | mean | 1000 |
| <a id="rounds-online-p90-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>rounds-online-p90 | 10 | 3 | 25 | p90 | 1000 |
| <a id="sessions-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>sessions | 1.66 | 1.66 | 1.66 | mean | 1000 |
| <a id="store-pool-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>store-pool | 563 kB | 563 kB | 563 kB | mean | 1 |
| <a id="verify-bytes-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>wall | 72.2 ms | 72.2 ms | 72.2 ms | median | 1000 |
| <a id="wall-first-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>wall-first | 45.1 ms | 45.1 ms | 45.1 ms | median | 1 |
| <a id="wall-keygen-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>wall-keygen | 573 s | 573 s | 573 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>wall-offline | 15.2 ms | 15.2 ms | 15.2 ms | median | 1000 |
| <a id="wall-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>wall-online | 57 ms | 57 ms | 57 ms | median | 1000 |
| <a id="wall-online-p90-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-cached-for-one-set"></a>wall-online-p90 | 115 ms | 29.6 ms | 296 ms | p90 | 1000 |

<a id="t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>

## t = 17, n = 25, f = 8, keygen = dealt, key-check = signer sets used, share = one party keeps its pieces

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>accept | 0.0245 | 0.0245 | 0.0245 | mean | 16600 |
| <a id="bytes-first-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>bytes-first | 113 kB | 113 kB | 113 kB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>bytes-later | 182 kB | 182 kB | 182 kB | mean | 200 |
| <a id="bytes-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>bytes-offline | 106 kB | 106 kB | 106 kB | mean | 200 |
| <a id="bytes-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>bytes-online | 76.7 kB | 76.7 kB | 76.7 kB | mean | 200 |
| <a id="coordinator-bytes-later-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>coordinator-bytes-later | 3.04 MB | 3.04 MB | 3.04 MB | mean | 200 |
| <a id="coordinator-bytes-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>coordinator-bytes-offline | 544 B | 544 B | 544 B | mean | 200 |
| <a id="coordinator-bytes-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>coordinator-bytes-online | 3.04 MB | 3.04 MB | 3.04 MB | mean | 200 |
| <a id="cpu-coordinator-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>cpu-coordinator | 7.44 ms | 7.44 ms | 7.44 ms | median | 200 |
| <a id="cpu-coordinator-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>cpu-coordinator-offline | 3.48 ms | 3.48 ms | 3.48 ms | median | 200 |
| <a id="cpu-coordinator-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>cpu-coordinator-online | 3.96 ms | 3.96 ms | 3.96 ms | median | 200 |
| <a id="cpu-party-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>cpu-party | 2.82 s | 2.82 s | 2.82 s | median | 200 |
| <a id="cpu-party-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>cpu-party-offline | 11.7 ms | 11.7 ms | 11.7 ms | median | 200 |
| <a id="cpu-party-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>cpu-party-online | 2.81 s | 2.81 s | 2.81 s | median | 200 |
| <a id="in-bytes-later-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>in-bytes-later | 179 kB | 179 kB | 179 kB | mean | 200 |
| <a id="in-bytes-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>in-bytes-offline | 32 B | 32 B | 32 B | mean | 200 |
| <a id="in-bytes-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>in-bytes-online | 179 kB | 179 kB | 179 kB | mean | 200 |
| <a id="rounds-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>rounds-offline | 1 | 1 | 1 | mean | 200 |
| <a id="rounds-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>rounds-online | 5.17 | 5.17 | 5.17 | mean | 200 |
| <a id="rounds-online-p90-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>rounds-online-p90 | 10 | 3 | 15 | p90 | 200 |
| <a id="store-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>store | 8.31 GB | 8.31 GB | 8.31 GB | mean | 1 |
| <a id="store-pool-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>store-pool | 563 kB | 563 kB | 563 kB | mean | 1 |
| <a id="verify-bytes-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>wall | 2.83 s | 2.83 s | 2.83 s | median | 200 |
| <a id="wall-first-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>wall-first | 1.72 s | 1.72 s | 1.72 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>wall-offline | 15.5 ms | 15.5 ms | 15.5 ms | median | 200 |
| <a id="wall-online-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>wall-online | 2.82 s | 2.82 s | 2.82 s | median | 200 |
| <a id="wall-online-p90-t17-n25-f8-keygen-dealt-key-check-signer-sets-used-share-one-party-keeps-its-pieces"></a>wall-online-p90 | 5.11 s | 1.73 s | 8.62 s | p90 | 200 |

<a id="t17-n25-f8-run-sums-of-lengths"></a>

## t = 17, n = 25, f = 8, run = sums of lengths

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n25-f8-run-sums-of-lengths"></a>bytes-keygen | 235 MB | 235 MB | 235 MB | mean | 1 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-run-sums-of-lengths"></a>coordinator-bytes-keygen | 42.5 GB | 42.5 GB | 42.5 GB | mean | 1 |
| <a id="in-bytes-keygen-t17-n25-f8-run-sums-of-lengths"></a>in-bytes-keygen | 1.7 GB | 1.7 GB | 1.7 GB | mean | 1 |
| <a id="rounds-keygen-t17-n25-f8-run-sums-of-lengths"></a>rounds-keygen | 8 | 8 | 8 | mean | 1 |

<a id="t17-n25-f8-run-the-key-check-projected-from-48-sets"></a>

## t = 17, n = 25, f = 8, run = the key check, projected from 48 sets

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-party-keygen-t17-n25-f8-run-the-key-check-projected-from-48-sets"></a>cpu-party-keygen | 359,493 s | 359,493 s | 359,493 s | median | 1 |
