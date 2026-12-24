# Measured costs: Unaided Moulin

Stored is the share with its records and a key file (the public key counted once), a ready batch and the public reference string. At one attempt per request, one spare batch of four would leave 1.4% of signatures waiting at 67 signers on the standard key ([computed](../../code/calc/moulin/batch_waits.py)), where the counting rule requires a stock. Runs on such batches give the costs of a first signature and hold no stock, so at 67 signers, on each key, a batch of four for which a message waits counts as online. See the [page](../../ideas/test-hidden/moulin-unaided.md), [specification](../../specs/moulin-unaided.md), [moulin-unaided](../../code/moulin/unaided).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *standard*: the key distribution of FIPS 204; *lopsided*: a key with a wider first part and a narrower second part; *standard-narrow*: the standard key with narrow dithers; *products*: carries: the engine multiplies by carries.

Costs of this design: *bytes-batch*: bytes sent for one batch that was begun; *in-bytes-batch*: bytes received for it; *cpu-party-batch*: its work at the busiest party; *cpu-coordinator-batch*: its work at the coordinator; *cpu-party-string*: a signer's work on the reference string for batches, once for a set of signers, which the row on a batch leaves out; *store-pool*: a ready batch at one signer, were it written out (its attempts take about 1.45 times as much in memory); *table-bytes*: the memory of the expanded reference string that batches read; *void*: the share of prepared attempts that were void and met no message.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh moulin-unaided 2-of-3` | measured, 8 | `aa42e4c379c1` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh moulin-unaided 3-of-5` | measured, 8 | `aa42e4c379c1` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh moulin-unaided 7-of-10` | measured, 8 | `aa42e4c379c1` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh moulin-unaided features=carries products=carries 7-of-10 key=standard` | measured, 8 | `83a5fb7be0c2` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh moulin-unaided 17-of-25 key=lopsided` | measured, 8 | `aa42e4c379c1` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh moulin-unaided features=carries products=carries 17-of-25 key=standard` | measured, 8 | `83a5fb7be0c2` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh moulin-unaided 17-of-25 key=standard` | measured, 8 | `aa42e4c379c1` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh moulin-unaided 17-of-25 key=standard-narrow` | measured, 8 | `aa42e4c379c1` |
| <a id="run-9"></a>9 | `taskset -c 0-7 bash code/bench.sh moulin-unaided 67-of-100 key=lopsided` | measured, 8 | `aa42e4c379c1` |
| <a id="run-10"></a>10 | `taskset -c 0-7 bash code/bench.sh moulin-unaided 67-of-100 key=standard` | measured, 8 | `aa42e4c379c1` |
| <a id="run-11"></a>11 | `taskset -c 0-7 bash code/bench.sh moulin-unaided 67-of-100 key=standard-narrow` | measured, 8 | `aa42e4c379c1` |

<a id="t2-n3-f1-batch32-key-lopsided"></a>

## t = 2, n = 3, f = 1, batch = 32, key = lopsided

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch32-key-lopsided"></a>accept | 0.625 | 0.594 | 0.672 | mean | 192 |
| <a id="bytes-batch-t2-n3-f1-batch32-key-lopsided"></a>bytes-batch | 60.7 MB | 60.7 MB | 60.7 MB | mean | 6 |
| <a id="bytes-first-t2-n3-f1-batch32-key-lopsided"></a>bytes-first | 60.8 MB | 60.7 MB | 60.8 MB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-batch32-key-lopsided"></a>bytes-keygen | 6.58 MB | 4.94 MB | 9.87 MB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-batch32-key-lopsided"></a>bytes-later | 3.05 MB | 2.84 MB | 3.22 MB | mean | 120 |
| <a id="bytes-offline-t2-n3-f1-batch32-key-lopsided"></a>bytes-offline | 3.04 MB | 2.83 MB | 3.2 MB | mean | 120 |
| <a id="bytes-online-t2-n3-f1-batch32-key-lopsided"></a>bytes-online | 18.1 kB | 16.8 kB | 19 kB | mean | 120 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-batch32-key-lopsided"></a>coordinator-bytes-keygen | 18.5 MB | 13.9 MB | 27.8 MB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch32-key-lopsided"></a>coordinator-bytes-later | 5.82 MB | 5.42 MB | 6.13 MB | mean | 120 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch32-key-lopsided"></a>coordinator-bytes-offline | 5.81 MB | 5.4 MB | 6.11 MB | mean | 120 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch32-key-lopsided"></a>coordinator-bytes-online | 13.9 kB | 12.9 kB | 14.6 kB | mean | 120 |
| <a id="cpu-coordinator-t2-n3-f1-batch32-key-lopsided"></a>cpu-coordinator | 57.6 ms | 54.7 ms | 58.5 ms | median | 120 |
| <a id="cpu-coordinator-batch-t2-n3-f1-batch32-key-lopsided"></a>cpu-coordinator-batch | 1.03 s | 1.02 s | 1.03 s | median | 6 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-batch32-key-lopsided"></a>cpu-coordinator-keygen | 79.5 ms | 79.3 ms | 117 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch32-key-lopsided"></a>cpu-coordinator-offline | 52.8 ms | 50.1 ms | 53.6 ms | median | 120 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch32-key-lopsided"></a>cpu-coordinator-online | 4.78 ms | 4.57 ms | 4.86 ms | median | 120 |
| <a id="cpu-party-t2-n3-f1-batch32-key-lopsided"></a>cpu-party | 987 ms | 940 ms | 1 s | median | 120 |
| <a id="cpu-party-batch-t2-n3-f1-batch32-key-lopsided"></a>cpu-party-batch | 19 s | 18.9 s | 19 s | median | 6 |
| <a id="cpu-party-keygen-t2-n3-f1-batch32-key-lopsided"></a>cpu-party-keygen | 1.57 s | 1.57 s | 2.34 s | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-batch32-key-lopsided"></a>cpu-party-mean | 986 ms | 939 ms | 999 ms | median | 120 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-batch32-key-lopsided"></a>cpu-party-mean-keygen | 1.56 s | 1.56 s | 2.33 s | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch32-key-lopsided"></a>cpu-party-mean-offline | 976 ms | 929 ms | 988 ms | median | 120 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch32-key-lopsided"></a>cpu-party-mean-online | 10.6 ms | 10 ms | 10.7 ms | median | 120 |
| <a id="cpu-party-offline-t2-n3-f1-batch32-key-lopsided"></a>cpu-party-offline | 977 ms | 930 ms | 989 ms | median | 120 |
| <a id="cpu-party-online-t2-n3-f1-batch32-key-lopsided"></a>cpu-party-online | 10.9 ms | 10.3 ms | 10.9 ms | median | 120 |
| <a id="cpu-party-string-t2-n3-f1-batch32-key-lopsided"></a>cpu-party-string | 162 ms | 161 ms | 170 ms | median | 3 |
| <a id="in-bytes-batch-t2-n3-f1-batch32-key-lopsided"></a>in-bytes-batch | 58.1 MB | 58.1 MB | 58.1 MB | mean | 6 |
| <a id="in-bytes-keygen-t2-n3-f1-batch32-key-lopsided"></a>in-bytes-keygen | 6.21 MB | 4.66 MB | 9.32 MB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-batch32-key-lopsided"></a>in-bytes-later | 2.91 MB | 2.71 MB | 3.07 MB | mean | 120 |
| <a id="in-bytes-offline-t2-n3-f1-batch32-key-lopsided"></a>in-bytes-offline | 2.91 MB | 2.7 MB | 3.06 MB | mean | 120 |
| <a id="in-bytes-online-t2-n3-f1-batch32-key-lopsided"></a>in-bytes-online | 6.93 kB | 6.44 kB | 7.29 kB | mean | 120 |
| <a id="rounds-keygen-t2-n3-f1-batch32-key-lopsided"></a>rounds-keygen | 41 | 31 | 61 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-batch32-key-lopsided"></a>rounds-offline | 20 | 20 | 20 | mean | 6 |
| <a id="rounds-online-t2-n3-f1-batch32-key-lopsided"></a>rounds-online | 6.4 | 5.95 | 6.74 | mean | 120 |
| <a id="rounds-online-p90-t2-n3-f1-batch32-key-lopsided"></a>rounds-online-p90 | 8.4 | 4 | 28 | p90 | 120 |
| <a id="store-t2-n3-f1-batch32-key-lopsided"></a>store | 49.6 kB | 49.6 kB | 49.6 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-batch32-key-lopsided"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t2-n3-f1-batch32-key-lopsided"></a>table-bytes | 95.9 MB | 95.9 MB | 95.9 MB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-batch32-key-lopsided"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-batch32-key-lopsided"></a>verify-time | 189 µs | 189 µs | 189 µs | median | 992 |
| <a id="void-t2-n3-f1-batch32-key-lopsided"></a>void | 0 | 0 | 0 | mean | 192 |
| <a id="wall-t2-n3-f1-batch32-key-lopsided"></a>wall | 1.06 s | 1 s | 1.07 s | median | 120 |
| <a id="wall-first-t2-n3-f1-batch32-key-lopsided"></a>wall-first | 20.1 s | 20.1 s | 20.2 s | median | 3 |
| <a id="wall-keygen-t2-n3-f1-batch32-key-lopsided"></a>wall-keygen | 1.66 s | 1.66 s | 2.47 s | median | 3 |
| <a id="wall-offline-t2-n3-f1-batch32-key-lopsided"></a>wall-offline | 1.04 s | 989 ms | 1.05 s | median | 120 |
| <a id="wall-online-t2-n3-f1-batch32-key-lopsided"></a>wall-online | 15.7 ms | 14.9 ms | 15.8 ms | median | 120 |
| <a id="wall-online-p90-t2-n3-f1-batch32-key-lopsided"></a>wall-online-p90 | 27.3 ms | 9.33 ms | 78.1 ms | p90 | 120 |

<a id="t2-n3-f1-batch32-key-standard"></a>

## t = 2, n = 3, f = 1, batch = 32, key = standard

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch32-key-standard"></a>accept | 0.583 | 0.5 | 0.641 | mean | 192 |
| <a id="bytes-batch-t2-n3-f1-batch32-key-standard"></a>bytes-batch | 60.7 MB | 60.7 MB | 60.7 MB | mean | 6 |
| <a id="bytes-first-t2-n3-f1-batch32-key-standard"></a>bytes-first | 60.8 MB | 60.7 MB | 60.8 MB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-batch32-key-standard"></a>bytes-keygen | 4.9 MB | 4.9 MB | 4.9 MB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-batch32-key-standard"></a>bytes-later | 3.27 MB | 2.98 MB | 3.82 MB | mean | 112 |
| <a id="bytes-offline-t2-n3-f1-batch32-key-standard"></a>bytes-offline | 3.25 MB | 2.96 MB | 3.8 MB | mean | 112 |
| <a id="bytes-online-t2-n3-f1-batch32-key-standard"></a>bytes-online | 19.3 kB | 17.6 kB | 22.6 kB | mean | 112 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-batch32-key-standard"></a>coordinator-bytes-keygen | 13.9 MB | 13.9 MB | 13.9 MB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch32-key-standard"></a>coordinator-bytes-later | 6.24 MB | 5.68 MB | 7.28 MB | mean | 112 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch32-key-standard"></a>coordinator-bytes-offline | 6.22 MB | 5.67 MB | 7.26 MB | mean | 112 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch32-key-standard"></a>coordinator-bytes-online | 14.8 kB | 13.5 kB | 17.3 kB | mean | 112 |
| <a id="cpu-coordinator-t2-n3-f1-batch32-key-standard"></a>cpu-coordinator | 58 ms | 56.5 ms | 63.9 ms | median | 112 |
| <a id="cpu-coordinator-batch-t2-n3-f1-batch32-key-standard"></a>cpu-coordinator-batch | 1.03 s | 1.03 s | 1.03 s | median | 6 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-batch32-key-standard"></a>cpu-coordinator-keygen | 80.2 ms | 79.9 ms | 80.9 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch32-key-standard"></a>cpu-coordinator-offline | 53.2 ms | 51.8 ms | 58.6 ms | median | 112 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch32-key-standard"></a>cpu-coordinator-online | 4.8 ms | 4.7 ms | 5.28 ms | median | 112 |
| <a id="cpu-party-t2-n3-f1-batch32-key-standard"></a>cpu-party | 996 ms | 970 ms | 1.1 s | median | 112 |
| <a id="cpu-party-batch-t2-n3-f1-batch32-key-standard"></a>cpu-party-batch | 19.1 s | 19.1 s | 19.1 s | median | 6 |
| <a id="cpu-party-keygen-t2-n3-f1-batch32-key-standard"></a>cpu-party-keygen | 1.55 s | 1.54 s | 1.57 s | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-batch32-key-standard"></a>cpu-party-mean | 991 ms | 965 ms | 1.1 s | median | 112 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-batch32-key-standard"></a>cpu-party-mean-keygen | 1.53 s | 1.52 s | 1.55 s | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch32-key-standard"></a>cpu-party-mean-offline | 981 ms | 955 ms | 1.09 s | median | 112 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch32-key-standard"></a>cpu-party-mean-online | 10.3 ms | 10 ms | 11.4 ms | median | 112 |
| <a id="cpu-party-offline-t2-n3-f1-batch32-key-standard"></a>cpu-party-offline | 986 ms | 960 ms | 1.09 s | median | 112 |
| <a id="cpu-party-online-t2-n3-f1-batch32-key-standard"></a>cpu-party-online | 10.3 ms | 10 ms | 11.4 ms | median | 112 |
| <a id="cpu-party-string-t2-n3-f1-batch32-key-standard"></a>cpu-party-string | 161 ms | 161 ms | 173 ms | median | 3 |
| <a id="in-bytes-batch-t2-n3-f1-batch32-key-standard"></a>in-bytes-batch | 58.1 MB | 58.1 MB | 58.1 MB | mean | 6 |
| <a id="in-bytes-keygen-t2-n3-f1-batch32-key-standard"></a>in-bytes-keygen | 4.62 MB | 4.62 MB | 4.62 MB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-batch32-key-standard"></a>in-bytes-later | 3.12 MB | 2.84 MB | 3.64 MB | mean | 112 |
| <a id="in-bytes-offline-t2-n3-f1-batch32-key-standard"></a>in-bytes-offline | 3.11 MB | 2.83 MB | 3.63 MB | mean | 112 |
| <a id="in-bytes-online-t2-n3-f1-batch32-key-standard"></a>in-bytes-online | 7.42 kB | 6.76 kB | 8.66 kB | mean | 112 |
| <a id="rounds-keygen-t2-n3-f1-batch32-key-standard"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-batch32-key-standard"></a>rounds-offline | 20 | 20 | 20 | mean | 6 |
| <a id="rounds-online-t2-n3-f1-batch32-key-standard"></a>rounds-online | 6.86 | 6.24 | 8 | mean | 112 |
| <a id="rounds-online-p90-t2-n3-f1-batch32-key-standard"></a>rounds-online-p90 | 12 | 4 | 36 | p90 | 112 |
| <a id="store-t2-n3-f1-batch32-key-standard"></a>store | 49.6 kB | 49.6 kB | 49.6 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-batch32-key-standard"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t2-n3-f1-batch32-key-standard"></a>table-bytes | 95.9 MB | 95.9 MB | 95.9 MB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-batch32-key-standard"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-batch32-key-standard"></a>verify-time | 189 µs | 189 µs | 190 µs | median | 992 |
| <a id="void-t2-n3-f1-batch32-key-standard"></a>void | 0 | 0 | 0 | mean | 192 |
| <a id="wall-t2-n3-f1-batch32-key-standard"></a>wall | 1.06 s | 1.03 s | 1.17 s | median | 112 |
| <a id="wall-first-t2-n3-f1-batch32-key-standard"></a>wall-first | 20.2 s | 20.2 s | 20.3 s | median | 3 |
| <a id="wall-keygen-t2-n3-f1-batch32-key-standard"></a>wall-keygen | 1.63 s | 1.62 s | 1.66 s | median | 3 |
| <a id="wall-offline-t2-n3-f1-batch32-key-standard"></a>wall-offline | 1.04 s | 1.01 s | 1.16 s | median | 112 |
| <a id="wall-online-t2-n3-f1-batch32-key-standard"></a>wall-online | 15.1 ms | 14.7 ms | 16.7 ms | median | 112 |
| <a id="wall-online-p90-t2-n3-f1-batch32-key-standard"></a>wall-online-p90 | 27.5 ms | 9.28 ms | 82.2 ms | p90 | 112 |

<a id="t2-n3-f1-batch32-key-standard-narrow"></a>

## t = 2, n = 3, f = 1, batch = 32, key = standard-narrow

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch32-key-standard-narrow"></a>accept | 0.542 | 0.531 | 0.562 | mean | 192 |
| <a id="bytes-batch-t2-n3-f1-batch32-key-standard-narrow"></a>bytes-batch | 60.7 MB | 60.7 MB | 60.7 MB | mean | 6 |
| <a id="bytes-first-t2-n3-f1-batch32-key-standard-narrow"></a>bytes-first | 60.8 MB | 60.7 MB | 60.8 MB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-batch32-key-standard-narrow"></a>bytes-keygen | 4.9 MB | 4.9 MB | 4.9 MB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-batch32-key-standard-narrow"></a>bytes-later | 3.52 MB | 3.39 MB | 3.59 MB | mean | 104 |
| <a id="bytes-offline-t2-n3-f1-batch32-key-standard-narrow"></a>bytes-offline | 3.5 MB | 3.37 MB | 3.57 MB | mean | 104 |
| <a id="bytes-online-t2-n3-f1-batch32-key-standard-narrow"></a>bytes-online | 20.7 kB | 20.1 kB | 21.2 kB | mean | 104 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-batch32-key-standard-narrow"></a>coordinator-bytes-keygen | 13.9 MB | 13.9 MB | 13.9 MB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch32-key-standard-narrow"></a>coordinator-bytes-later | 6.72 MB | 6.47 MB | 6.85 MB | mean | 104 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch32-key-standard-narrow"></a>coordinator-bytes-offline | 6.7 MB | 6.45 MB | 6.83 MB | mean | 104 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch32-key-standard-narrow"></a>coordinator-bytes-online | 15.9 kB | 15.4 kB | 16.3 kB | mean | 104 |
| <a id="cpu-coordinator-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-coordinator | 66.2 ms | 64.4 ms | 66.8 ms | median | 104 |
| <a id="cpu-coordinator-batch-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-coordinator-batch | 1.03 s | 1.03 s | 1.05 s | median | 6 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-coordinator-keygen | 81.3 ms | 81 ms | 81.6 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-coordinator-offline | 60.7 ms | 59.1 ms | 61.4 ms | median | 104 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-coordinator-online | 5.4 ms | 5.29 ms | 5.43 ms | median | 104 |
| <a id="cpu-party-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-party | 1.14 s | 1.11 s | 1.14 s | median | 104 |
| <a id="cpu-party-batch-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-party-batch | 19.1 s | 19 s | 19.1 s | median | 6 |
| <a id="cpu-party-keygen-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-party-keygen | 1.54 s | 1.54 s | 1.56 s | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-party-mean | 1.13 s | 1.1 s | 1.13 s | median | 104 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-party-mean-keygen | 1.53 s | 1.52 s | 1.53 s | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-party-mean-offline | 1.12 s | 1.09 s | 1.12 s | median | 104 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-party-mean-online | 11.6 ms | 11.3 ms | 11.7 ms | median | 104 |
| <a id="cpu-party-offline-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-party-offline | 1.12 s | 1.1 s | 1.13 s | median | 104 |
| <a id="cpu-party-online-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-party-online | 11.6 ms | 11.3 ms | 11.7 ms | median | 104 |
| <a id="cpu-party-string-t2-n3-f1-batch32-key-standard-narrow"></a>cpu-party-string | 163 ms | 162 ms | 174 ms | median | 3 |
| <a id="in-bytes-batch-t2-n3-f1-batch32-key-standard-narrow"></a>in-bytes-batch | 58.1 MB | 58.1 MB | 58.1 MB | mean | 6 |
| <a id="in-bytes-keygen-t2-n3-f1-batch32-key-standard-narrow"></a>in-bytes-keygen | 4.62 MB | 4.62 MB | 4.62 MB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-batch32-key-standard-narrow"></a>in-bytes-later | 3.36 MB | 3.24 MB | 3.43 MB | mean | 104 |
| <a id="in-bytes-offline-t2-n3-f1-batch32-key-standard-narrow"></a>in-bytes-offline | 3.35 MB | 3.23 MB | 3.42 MB | mean | 104 |
| <a id="in-bytes-online-t2-n3-f1-batch32-key-standard-narrow"></a>in-bytes-online | 7.95 kB | 7.7 kB | 8.15 kB | mean | 104 |
| <a id="rounds-keygen-t2-n3-f1-batch32-key-standard-narrow"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-batch32-key-standard-narrow"></a>rounds-offline | 20 | 20 | 20 | mean | 6 |
| <a id="rounds-online-t2-n3-f1-batch32-key-standard-narrow"></a>rounds-online | 7.35 | 7.11 | 7.53 | mean | 104 |
| <a id="rounds-online-p90-t2-n3-f1-batch32-key-standard-narrow"></a>rounds-online-p90 | 16 | 4 | 24 | p90 | 104 |
| <a id="store-t2-n3-f1-batch32-key-standard-narrow"></a>store | 49.6 kB | 49.6 kB | 49.6 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-batch32-key-standard-narrow"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t2-n3-f1-batch32-key-standard-narrow"></a>table-bytes | 95.9 MB | 95.9 MB | 95.9 MB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-batch32-key-standard-narrow"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-batch32-key-standard-narrow"></a>verify-time | 189 µs | 189 µs | 189 µs | median | 992 |
| <a id="void-t2-n3-f1-batch32-key-standard-narrow"></a>void | 0.00521 | 0 | 0.0156 | mean | 192 |
| <a id="wall-t2-n3-f1-batch32-key-standard-narrow"></a>wall | 1.21 s | 1.18 s | 1.21 s | median | 104 |
| <a id="wall-first-t2-n3-f1-batch32-key-standard-narrow"></a>wall-first | 20.2 s | 20.2 s | 20.3 s | median | 3 |
| <a id="wall-keygen-t2-n3-f1-batch32-key-standard-narrow"></a>wall-keygen | 1.63 s | 1.63 s | 1.65 s | median | 3 |
| <a id="wall-offline-t2-n3-f1-batch32-key-standard-narrow"></a>wall-offline | 1.19 s | 1.16 s | 1.19 s | median | 104 |
| <a id="wall-online-t2-n3-f1-batch32-key-standard-narrow"></a>wall-online | 17 ms | 16.6 ms | 17.1 ms | median | 104 |
| <a id="wall-online-p90-t2-n3-f1-batch32-key-standard-narrow"></a>wall-online-p90 | 36.5 ms | 9.31 ms | 54.4 ms | p90 | 104 |

<a id="t2-n3-f1-batch4-key-lopsided"></a>

## t = 2, n = 3, f = 1, batch = 4, key = lopsided

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch4-key-lopsided"></a>accept | 0.5 | 0.25 | 0.75 | mean | 12 |
| <a id="bytes-batch-t2-n3-f1-batch4-key-lopsided"></a>bytes-batch | 11.1 MB | 11.1 MB | 11.1 MB | mean | 3 |
| <a id="bytes-first-t2-n3-f1-batch4-key-lopsided"></a>bytes-first | 11.1 MB | 11.1 MB | 11.1 MB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-batch4-key-lopsided"></a>bytes-keygen | 6.58 MB | 4.94 MB | 9.87 MB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-batch4-key-lopsided"></a>bytes-later | 5.57 MB | 3.71 MB | 11.1 MB | mean | 6 |
| <a id="bytes-offline-t2-n3-f1-batch4-key-lopsided"></a>bytes-offline | 5.54 MB | 3.7 MB | 11.1 MB | mean | 6 |
| <a id="bytes-online-t2-n3-f1-batch4-key-lopsided"></a>bytes-online | 22.6 kB | 15 kB | 45.1 kB | mean | 6 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-batch4-key-lopsided"></a>coordinator-bytes-keygen | 18.5 MB | 13.9 MB | 27.8 MB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch4-key-lopsided"></a>coordinator-bytes-later | 10.5 MB | 7 MB | 21 MB | mean | 6 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch4-key-lopsided"></a>coordinator-bytes-offline | 10.5 MB | 6.99 MB | 21 MB | mean | 6 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch4-key-lopsided"></a>coordinator-bytes-online | 17.3 kB | 11.5 kB | 34.6 kB | mean | 6 |
| <a id="cpu-coordinator-t2-n3-f1-batch4-key-lopsided"></a>cpu-coordinator | 88.9 ms | 73 ms | 130 ms | median | 6 |
| <a id="cpu-coordinator-batch-t2-n3-f1-batch4-key-lopsided"></a>cpu-coordinator-batch | 160 ms | 160 ms | 163 ms | median | 3 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-batch4-key-lopsided"></a>cpu-coordinator-keygen | 82.3 ms | 80.8 ms | 118 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch4-key-lopsided"></a>cpu-coordinator-offline | 83 ms | 68.1 ms | 122 ms | median | 6 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch4-key-lopsided"></a>cpu-coordinator-online | 5.89 ms | 4.89 ms | 8.69 ms | median | 6 |
| <a id="cpu-party-t2-n3-f1-batch4-key-lopsided"></a>cpu-party | 1.78 s | 1.47 s | 2.65 s | median | 6 |
| <a id="cpu-party-batch-t2-n3-f1-batch4-key-lopsided"></a>cpu-party-batch | 3.47 s | 3.46 s | 3.48 s | median | 3 |
| <a id="cpu-party-keygen-t2-n3-f1-batch4-key-lopsided"></a>cpu-party-keygen | 1.57 s | 1.57 s | 2.34 s | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-batch4-key-lopsided"></a>cpu-party-mean | 1.77 s | 1.47 s | 2.64 s | median | 6 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-batch4-key-lopsided"></a>cpu-party-mean-keygen | 1.56 s | 1.56 s | 2.32 s | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch4-key-lopsided"></a>cpu-party-mean-offline | 1.76 s | 1.46 s | 2.62 s | median | 6 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch4-key-lopsided"></a>cpu-party-mean-online | 12.6 ms | 10.4 ms | 18.8 ms | median | 6 |
| <a id="cpu-party-offline-t2-n3-f1-batch4-key-lopsided"></a>cpu-party-offline | 1.76 s | 1.46 s | 2.63 s | median | 6 |
| <a id="cpu-party-online-t2-n3-f1-batch4-key-lopsided"></a>cpu-party-online | 12.6 ms | 10.4 ms | 18.9 ms | median | 6 |
| <a id="cpu-party-string-t2-n3-f1-batch4-key-lopsided"></a>cpu-party-string | 33.4 ms | 33.3 ms | 33.8 ms | median | 3 |
| <a id="in-bytes-batch-t2-n3-f1-batch4-key-lopsided"></a>in-bytes-batch | 10.5 MB | 10.5 MB | 10.5 MB | mean | 3 |
| <a id="in-bytes-keygen-t2-n3-f1-batch4-key-lopsided"></a>in-bytes-keygen | 6.21 MB | 4.66 MB | 9.32 MB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-batch4-key-lopsided"></a>in-bytes-later | 5.25 MB | 3.5 MB | 10.5 MB | mean | 6 |
| <a id="in-bytes-offline-t2-n3-f1-batch4-key-lopsided"></a>in-bytes-offline | 5.24 MB | 3.5 MB | 10.5 MB | mean | 6 |
| <a id="in-bytes-online-t2-n3-f1-batch4-key-lopsided"></a>in-bytes-online | 8.66 kB | 5.77 kB | 17.3 kB | mean | 6 |
| <a id="rounds-keygen-t2-n3-f1-batch4-key-lopsided"></a>rounds-keygen | 41 | 31 | 61 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-batch4-key-lopsided"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t2-n3-f1-batch4-key-lopsided"></a>rounds-online | 8 | 5.33 | 16 | mean | 6 |
| <a id="store-t2-n3-f1-batch4-key-lopsided"></a>store | 49.6 kB | 49.6 kB | 49.6 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-batch4-key-lopsided"></a>store-pool | 626 kB | 626 kB | 626 kB | mean | 1 |
| <a id="table-bytes-t2-n3-f1-batch4-key-lopsided"></a>table-bytes | 20.9 MB | 20.9 MB | 20.9 MB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-batch4-key-lopsided"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-batch4-key-lopsided"></a>verify-time | 189 µs | 189 µs | 189 µs | median | 992 |
| <a id="void-t2-n3-f1-batch4-key-lopsided"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t2-n3-f1-batch4-key-lopsided"></a>wall | 1.87 s | 1.55 s | 2.78 s | median | 6 |
| <a id="wall-first-t2-n3-f1-batch4-key-lopsided"></a>wall-first | 3.67 s | 3.66 s | 3.69 s | median | 3 |
| <a id="wall-keygen-t2-n3-f1-batch4-key-lopsided"></a>wall-keygen | 1.66 s | 1.66 s | 2.47 s | median | 3 |
| <a id="wall-offline-t2-n3-f1-batch4-key-lopsided"></a>wall-offline | 1.85 s | 1.53 s | 2.75 s | median | 6 |
| <a id="wall-online-t2-n3-f1-batch4-key-lopsided"></a>wall-online | 18.5 ms | 15.4 ms | 27.6 ms | median | 6 |

<a id="t2-n3-f1-batch4-key-standard"></a>

## t = 2, n = 3, f = 1, batch = 4, key = standard

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch4-key-standard"></a>accept | 0.75 | 0.5 | 1 | mean | 12 |
| <a id="bytes-batch-t2-n3-f1-batch4-key-standard"></a>bytes-batch | 11.1 MB | 11.1 MB | 11.1 MB | mean | 3 |
| <a id="bytes-first-t2-n3-f1-batch4-key-standard"></a>bytes-first | 11.1 MB | 11.1 MB | 11.1 MB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-batch4-key-standard"></a>bytes-keygen | 4.9 MB | 4.9 MB | 4.9 MB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-batch4-key-standard"></a>bytes-later | 3.71 MB | 2.78 MB | 5.57 MB | mean | 9 |
| <a id="bytes-offline-t2-n3-f1-batch4-key-standard"></a>bytes-offline | 3.7 MB | 2.77 MB | 5.54 MB | mean | 9 |
| <a id="bytes-online-t2-n3-f1-batch4-key-standard"></a>bytes-online | 15 kB | 11.3 kB | 22.6 kB | mean | 9 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-batch4-key-standard"></a>coordinator-bytes-keygen | 13.9 MB | 13.9 MB | 13.9 MB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch4-key-standard"></a>coordinator-bytes-later | 7 MB | 5.25 MB | 10.5 MB | mean | 9 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch4-key-standard"></a>coordinator-bytes-offline | 6.99 MB | 5.24 MB | 10.5 MB | mean | 9 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch4-key-standard"></a>coordinator-bytes-online | 11.5 kB | 8.66 kB | 17.3 kB | mean | 9 |
| <a id="cpu-coordinator-t2-n3-f1-batch4-key-standard"></a>cpu-coordinator | 56.9 ms | 51.6 ms | 73.3 ms | median | 9 |
| <a id="cpu-coordinator-batch-t2-n3-f1-batch4-key-standard"></a>cpu-coordinator-batch | 168 ms | 163 ms | 170 ms | median | 3 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-batch4-key-standard"></a>cpu-coordinator-keygen | 79.7 ms | 79.5 ms | 85.7 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch4-key-standard"></a>cpu-coordinator-offline | 53 ms | 48.2 ms | 68.4 ms | median | 9 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch4-key-standard"></a>cpu-coordinator-online | 3.92 ms | 3.5 ms | 4.88 ms | median | 9 |
| <a id="cpu-party-t2-n3-f1-batch4-key-standard"></a>cpu-party | 1.2 s | 1.06 s | 1.51 s | median | 9 |
| <a id="cpu-party-batch-t2-n3-f1-batch4-key-standard"></a>cpu-party-batch | 3.58 s | 3.57 s | 3.61 s | median | 3 |
| <a id="cpu-party-keygen-t2-n3-f1-batch4-key-standard"></a>cpu-party-keygen | 1.6 s | 1.58 s | 1.63 s | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-batch4-key-standard"></a>cpu-party-mean | 1.2 s | 1.06 s | 1.5 s | median | 9 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-batch4-key-standard"></a>cpu-party-mean-keygen | 1.58 s | 1.57 s | 1.61 s | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch4-key-standard"></a>cpu-party-mean-offline | 1.19 s | 1.05 s | 1.49 s | median | 9 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch4-key-standard"></a>cpu-party-mean-online | 8.35 ms | 7.34 ms | 10.5 ms | median | 9 |
| <a id="cpu-party-offline-t2-n3-f1-batch4-key-standard"></a>cpu-party-offline | 1.2 s | 1.06 s | 1.5 s | median | 9 |
| <a id="cpu-party-online-t2-n3-f1-batch4-key-standard"></a>cpu-party-online | 8.36 ms | 7.35 ms | 10.5 ms | median | 9 |
| <a id="cpu-party-string-t2-n3-f1-batch4-key-standard"></a>cpu-party-string | 33.4 ms | 33.3 ms | 34.9 ms | median | 3 |
| <a id="in-bytes-batch-t2-n3-f1-batch4-key-standard"></a>in-bytes-batch | 10.5 MB | 10.5 MB | 10.5 MB | mean | 3 |
| <a id="in-bytes-keygen-t2-n3-f1-batch4-key-standard"></a>in-bytes-keygen | 4.62 MB | 4.62 MB | 4.62 MB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-batch4-key-standard"></a>in-bytes-later | 3.5 MB | 2.63 MB | 5.25 MB | mean | 9 |
| <a id="in-bytes-offline-t2-n3-f1-batch4-key-standard"></a>in-bytes-offline | 3.5 MB | 2.62 MB | 5.24 MB | mean | 9 |
| <a id="in-bytes-online-t2-n3-f1-batch4-key-standard"></a>in-bytes-online | 5.77 kB | 4.33 kB | 8.66 kB | mean | 9 |
| <a id="rounds-keygen-t2-n3-f1-batch4-key-standard"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-batch4-key-standard"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t2-n3-f1-batch4-key-standard"></a>rounds-online | 5.33 | 4 | 8 | mean | 9 |
| <a id="store-t2-n3-f1-batch4-key-standard"></a>store | 49.6 kB | 49.6 kB | 49.6 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-batch4-key-standard"></a>store-pool | 626 kB | 626 kB | 626 kB | mean | 1 |
| <a id="table-bytes-t2-n3-f1-batch4-key-standard"></a>table-bytes | 20.9 MB | 20.9 MB | 20.9 MB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-batch4-key-standard"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-batch4-key-standard"></a>verify-time | 189 µs | 189 µs | 189 µs | median | 992 |
| <a id="void-t2-n3-f1-batch4-key-standard"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t2-n3-f1-batch4-key-standard"></a>wall | 1.26 s | 1.12 s | 1.59 s | median | 9 |
| <a id="wall-first-t2-n3-f1-batch4-key-standard"></a>wall-first | 3.82 s | 3.79 s | 3.84 s | median | 3 |
| <a id="wall-keygen-t2-n3-f1-batch4-key-standard"></a>wall-keygen | 1.7 s | 1.68 s | 1.74 s | median | 3 |
| <a id="wall-offline-t2-n3-f1-batch4-key-standard"></a>wall-offline | 1.25 s | 1.11 s | 1.58 s | median | 9 |
| <a id="wall-online-t2-n3-f1-batch4-key-standard"></a>wall-online | 12.3 ms | 10.9 ms | 15.4 ms | median | 9 |

<a id="t2-n3-f1-batch4-key-standard-narrow"></a>

## t = 2, n = 3, f = 1, batch = 4, key = standard-narrow

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-batch4-key-standard-narrow"></a>accept | 0.667 | 0.5 | 1 | mean | 12 |
| <a id="bytes-batch-t2-n3-f1-batch4-key-standard-narrow"></a>bytes-batch | 11.1 MB | 11.1 MB | 11.1 MB | mean | 3 |
| <a id="bytes-first-t2-n3-f1-batch4-key-standard-narrow"></a>bytes-first | 11.1 MB | 11.1 MB | 11.1 MB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-batch4-key-standard-narrow"></a>bytes-keygen | 4.9 MB | 4.9 MB | 4.9 MB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-batch4-key-standard-narrow"></a>bytes-later | 4.17 MB | 2.78 MB | 5.57 MB | mean | 8 |
| <a id="bytes-offline-t2-n3-f1-batch4-key-standard-narrow"></a>bytes-offline | 4.16 MB | 2.77 MB | 5.54 MB | mean | 8 |
| <a id="bytes-online-t2-n3-f1-batch4-key-standard-narrow"></a>bytes-online | 16.9 kB | 11.3 kB | 22.6 kB | mean | 8 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-batch4-key-standard-narrow"></a>coordinator-bytes-keygen | 13.9 MB | 13.9 MB | 13.9 MB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-batch4-key-standard-narrow"></a>coordinator-bytes-later | 7.88 MB | 5.25 MB | 10.5 MB | mean | 8 |
| <a id="coordinator-bytes-offline-t2-n3-f1-batch4-key-standard-narrow"></a>coordinator-bytes-offline | 7.86 MB | 5.24 MB | 10.5 MB | mean | 8 |
| <a id="coordinator-bytes-online-t2-n3-f1-batch4-key-standard-narrow"></a>coordinator-bytes-online | 13 kB | 8.66 kB | 17.3 kB | mean | 8 |
| <a id="cpu-coordinator-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-coordinator | 86.2 ms | 64.9 ms | 89.7 ms | median | 8 |
| <a id="cpu-coordinator-batch-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-coordinator-batch | 162 ms | 162 ms | 167 ms | median | 3 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-coordinator-keygen | 82.6 ms | 81.8 ms | 92.8 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-coordinator-offline | 80.4 ms | 60.5 ms | 83.2 ms | median | 8 |
| <a id="cpu-coordinator-online-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-coordinator-online | 5.83 ms | 4.43 ms | 6.56 ms | median | 8 |
| <a id="cpu-party-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-party | 1.78 s | 1.34 s | 1.79 s | median | 8 |
| <a id="cpu-party-batch-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-party-batch | 3.51 s | 3.5 s | 3.51 s | median | 3 |
| <a id="cpu-party-keygen-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-party-keygen | 1.54 s | 1.54 s | 1.54 s | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-party-mean | 1.78 s | 1.33 s | 1.78 s | median | 8 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-party-mean-keygen | 1.52 s | 1.52 s | 1.52 s | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-party-mean-offline | 1.77 s | 1.32 s | 1.77 s | median | 8 |
| <a id="cpu-party-mean-online-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-party-mean-online | 12.6 ms | 9.42 ms | 12.6 ms | median | 8 |
| <a id="cpu-party-offline-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-party-offline | 1.77 s | 1.33 s | 1.77 s | median | 8 |
| <a id="cpu-party-online-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-party-online | 12.6 ms | 9.43 ms | 12.6 ms | median | 8 |
| <a id="cpu-party-string-t2-n3-f1-batch4-key-standard-narrow"></a>cpu-party-string | 33.5 ms | 33.4 ms | 41 ms | median | 3 |
| <a id="in-bytes-batch-t2-n3-f1-batch4-key-standard-narrow"></a>in-bytes-batch | 10.5 MB | 10.5 MB | 10.5 MB | mean | 3 |
| <a id="in-bytes-keygen-t2-n3-f1-batch4-key-standard-narrow"></a>in-bytes-keygen | 4.62 MB | 4.62 MB | 4.62 MB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-batch4-key-standard-narrow"></a>in-bytes-later | 3.94 MB | 2.63 MB | 5.25 MB | mean | 8 |
| <a id="in-bytes-offline-t2-n3-f1-batch4-key-standard-narrow"></a>in-bytes-offline | 3.93 MB | 2.62 MB | 5.24 MB | mean | 8 |
| <a id="in-bytes-online-t2-n3-f1-batch4-key-standard-narrow"></a>in-bytes-online | 6.5 kB | 4.33 kB | 8.66 kB | mean | 8 |
| <a id="rounds-keygen-t2-n3-f1-batch4-key-standard-narrow"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-batch4-key-standard-narrow"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t2-n3-f1-batch4-key-standard-narrow"></a>rounds-online | 6 | 4 | 8 | mean | 8 |
| <a id="store-t2-n3-f1-batch4-key-standard-narrow"></a>store | 49.6 kB | 49.6 kB | 49.6 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-batch4-key-standard-narrow"></a>store-pool | 626 kB | 626 kB | 626 kB | mean | 1 |
| <a id="table-bytes-t2-n3-f1-batch4-key-standard-narrow"></a>table-bytes | 20.9 MB | 20.9 MB | 20.9 MB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-batch4-key-standard-narrow"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-batch4-key-standard-narrow"></a>verify-time | 189 µs | 189 µs | 189 µs | median | 992 |
| <a id="void-t2-n3-f1-batch4-key-standard-narrow"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t2-n3-f1-batch4-key-standard-narrow"></a>wall | 1.87 s | 1.4 s | 1.88 s | median | 8 |
| <a id="wall-first-t2-n3-f1-batch4-key-standard-narrow"></a>wall-first | 3.72 s | 3.71 s | 3.73 s | median | 3 |
| <a id="wall-keygen-t2-n3-f1-batch4-key-standard-narrow"></a>wall-keygen | 1.63 s | 1.63 s | 1.64 s | median | 3 |
| <a id="wall-offline-t2-n3-f1-batch4-key-standard-narrow"></a>wall-offline | 1.85 s | 1.39 s | 1.86 s | median | 8 |
| <a id="wall-online-t2-n3-f1-batch4-key-standard-narrow"></a>wall-online | 18.5 ms | 13.9 ms | 19.2 ms | median | 8 |

<a id="t3-n5-f2-batch32-key-lopsided"></a>

## t = 3, n = 5, f = 2, batch = 32, key = lopsided

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-batch32-key-lopsided"></a>accept | 0.656 | 0.562 | 0.734 | mean | 192 |
| <a id="bytes-batch-t3-n5-f2-batch32-key-lopsided"></a>bytes-batch | 61.1 MB | 61.1 MB | 61.1 MB | mean | 6 |
| <a id="bytes-first-t3-n5-f2-batch32-key-lopsided"></a>bytes-first | 61.1 MB | 61.1 MB | 61.1 MB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-batch32-key-lopsided"></a>bytes-keygen | 8.39 MB | 5.03 MB | 10.1 MB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-batch32-key-lopsided"></a>bytes-later | 2.93 MB | 2.62 MB | 3.41 MB | mean | 126 |
| <a id="bytes-offline-t3-n5-f2-batch32-key-lopsided"></a>bytes-offline | 2.91 MB | 2.6 MB | 3.39 MB | mean | 126 |
| <a id="bytes-online-t3-n5-f2-batch32-key-lopsided"></a>bytes-online | 17.1 kB | 15.4 kB | 19.8 kB | mean | 126 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-batch32-key-lopsided"></a>coordinator-bytes-keygen | 40.4 MB | 24.2 MB | 48.5 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-batch32-key-lopsided"></a>coordinator-bytes-later | 8.22 MB | 7.35 MB | 9.59 MB | mean | 126 |
| <a id="coordinator-bytes-offline-t3-n5-f2-batch32-key-lopsided"></a>coordinator-bytes-offline | 8.2 MB | 7.33 MB | 9.57 MB | mean | 126 |
| <a id="coordinator-bytes-online-t3-n5-f2-batch32-key-lopsided"></a>coordinator-bytes-online | 19.7 kB | 17.7 kB | 22.7 kB | mean | 126 |
| <a id="cpu-coordinator-t3-n5-f2-batch32-key-lopsided"></a>cpu-coordinator | 61 ms | 57.7 ms | 65.7 ms | median | 126 |
| <a id="cpu-coordinator-batch-t3-n5-f2-batch32-key-lopsided"></a>cpu-coordinator-batch | 1.18 s | 1.18 s | 1.19 s | median | 6 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-batch32-key-lopsided"></a>cpu-coordinator-keygen | 201 ms | 153 ms | 203 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-batch32-key-lopsided"></a>cpu-coordinator-offline | 56.1 ms | 53.2 ms | 60.6 ms | median | 126 |
| <a id="cpu-coordinator-online-t3-n5-f2-batch32-key-lopsided"></a>cpu-coordinator-online | 4.96 ms | 4.53 ms | 5.06 ms | median | 126 |
| <a id="cpu-party-t3-n5-f2-batch32-key-lopsided"></a>cpu-party | 934 ms | 895 ms | 1.03 s | median | 126 |
| <a id="cpu-party-batch-t3-n5-f2-batch32-key-lopsided"></a>cpu-party-batch | 19.8 s | 19.8 s | 19.9 s | median | 6 |
| <a id="cpu-party-keygen-t3-n5-f2-batch32-key-lopsided"></a>cpu-party-keygen | 3.32 s | 2.52 s | 3.35 s | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-batch32-key-lopsided"></a>cpu-party-mean | 922 ms | 883 ms | 1.02 s | median | 126 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-batch32-key-lopsided"></a>cpu-party-mean-keygen | 3.3 s | 2.5 s | 3.32 s | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-batch32-key-lopsided"></a>cpu-party-mean-offline | 912 ms | 874 ms | 1.01 s | median | 126 |
| <a id="cpu-party-mean-online-t3-n5-f2-batch32-key-lopsided"></a>cpu-party-mean-online | 9.58 ms | 9.05 ms | 10.3 ms | median | 126 |
| <a id="cpu-party-offline-t3-n5-f2-batch32-key-lopsided"></a>cpu-party-offline | 924 ms | 885 ms | 1.02 s | median | 126 |
| <a id="cpu-party-online-t3-n5-f2-batch32-key-lopsided"></a>cpu-party-online | 10.1 ms | 9.33 ms | 10.6 ms | median | 126 |
| <a id="cpu-party-string-t3-n5-f2-batch32-key-lopsided"></a>cpu-party-string | 174 ms | 174 ms | 175 ms | median | 3 |
| <a id="in-bytes-batch-t3-n5-f2-batch32-key-lopsided"></a>in-bytes-batch | 57.5 MB | 57.5 MB | 57.5 MB | mean | 6 |
| <a id="in-bytes-keygen-t3-n5-f2-batch32-key-lopsided"></a>in-bytes-keygen | 8.17 MB | 4.9 MB | 9.8 MB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-batch32-key-lopsided"></a>in-bytes-later | 2.74 MB | 2.45 MB | 3.2 MB | mean | 126 |
| <a id="in-bytes-offline-t3-n5-f2-batch32-key-lopsided"></a>in-bytes-offline | 2.74 MB | 2.45 MB | 3.19 MB | mean | 126 |
| <a id="in-bytes-online-t3-n5-f2-batch32-key-lopsided"></a>in-bytes-online | 6.56 kB | 5.9 kB | 7.58 kB | mean | 126 |
| <a id="rounds-keygen-t3-n5-f2-batch32-key-lopsided"></a>rounds-keygen | 51 | 31 | 61 | mean | 3 |
| <a id="rounds-offline-t3-n5-f2-batch32-key-lopsided"></a>rounds-offline | 20 | 20 | 20 | mean | 6 |
| <a id="rounds-online-t3-n5-f2-batch32-key-lopsided"></a>rounds-online | 6.06 | 5.45 | 7 | mean | 126 |
| <a id="rounds-online-p90-t3-n5-f2-batch32-key-lopsided"></a>rounds-online-p90 | 12 | 4 | 20 | p90 | 126 |
| <a id="store-t3-n5-f2-batch32-key-lopsided"></a>store | 52.8 kB | 52.8 kB | 52.8 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-batch32-key-lopsided"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t3-n5-f2-batch32-key-lopsided"></a>table-bytes | 99 MB | 99 MB | 99 MB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-batch32-key-lopsided"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-batch32-key-lopsided"></a>verify-time | 189 µs | 188 µs | 189 µs | median | 992 |
| <a id="void-t3-n5-f2-batch32-key-lopsided"></a>void | 0.00521 | 0 | 0.0156 | mean | 192 |
| <a id="wall-t3-n5-f2-batch32-key-lopsided"></a>wall | 1 s | 957 ms | 1.1 s | median | 126 |
| <a id="wall-first-t3-n5-f2-batch32-key-lopsided"></a>wall-first | 21.2 s | 21.1 s | 21.2 s | median | 3 |
| <a id="wall-keygen-t3-n5-f2-batch32-key-lopsided"></a>wall-keygen | 3.56 s | 2.7 s | 3.58 s | median | 3 |
| <a id="wall-offline-t3-n5-f2-batch32-key-lopsided"></a>wall-offline | 986 ms | 944 ms | 1.09 s | median | 126 |
| <a id="wall-online-t3-n5-f2-batch32-key-lopsided"></a>wall-online | 15.1 ms | 13.9 ms | 15.7 ms | median | 126 |
| <a id="wall-online-p90-t3-n5-f2-batch32-key-lopsided"></a>wall-online-p90 | 27.5 ms | 9.39 ms | 63 ms | p90 | 126 |

<a id="t3-n5-f2-batch32-key-standard"></a>

## t = 3, n = 5, f = 2, batch = 32, key = standard

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-batch32-key-standard"></a>accept | 0.651 | 0.609 | 0.672 | mean | 192 |
| <a id="bytes-batch-t3-n5-f2-batch32-key-standard"></a>bytes-batch | 61.1 MB | 61.1 MB | 61.1 MB | mean | 6 |
| <a id="bytes-first-t3-n5-f2-batch32-key-standard"></a>bytes-first | 61.1 MB | 61.1 MB | 61.1 MB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-batch32-key-standard"></a>bytes-keygen | 5 MB | 5 MB | 5 MB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-batch32-key-standard"></a>bytes-later | 2.95 MB | 2.86 MB | 3.15 MB | mean | 125 |
| <a id="bytes-offline-t3-n5-f2-batch32-key-standard"></a>bytes-offline | 2.93 MB | 2.84 MB | 3.13 MB | mean | 125 |
| <a id="bytes-online-t3-n5-f2-batch32-key-standard"></a>bytes-online | 17.2 kB | 16.5 kB | 18.5 kB | mean | 125 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-batch32-key-standard"></a>coordinator-bytes-keygen | 24.2 MB | 24.2 MB | 24.2 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-batch32-key-standard"></a>coordinator-bytes-later | 8.29 MB | 8.03 MB | 8.85 MB | mean | 125 |
| <a id="coordinator-bytes-offline-t3-n5-f2-batch32-key-standard"></a>coordinator-bytes-offline | 8.27 MB | 8.01 MB | 8.83 MB | mean | 125 |
| <a id="coordinator-bytes-online-t3-n5-f2-batch32-key-standard"></a>coordinator-bytes-online | 19.8 kB | 19 kB | 21.3 kB | mean | 125 |
| <a id="cpu-coordinator-t3-n5-f2-batch32-key-standard"></a>cpu-coordinator | 63.4 ms | 61.1 ms | 66.8 ms | median | 125 |
| <a id="cpu-coordinator-batch-t3-n5-f2-batch32-key-standard"></a>cpu-coordinator-batch | 1.26 s | 1.21 s | 1.27 s | median | 6 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-batch32-key-standard"></a>cpu-coordinator-keygen | 101 ms | 101 ms | 104 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-batch32-key-standard"></a>cpu-coordinator-offline | 58.6 ms | 56.5 ms | 61.9 ms | median | 125 |
| <a id="cpu-coordinator-online-t3-n5-f2-batch32-key-standard"></a>cpu-coordinator-online | 4.78 ms | 4.64 ms | 4.81 ms | median | 125 |
| <a id="cpu-party-t3-n5-f2-batch32-key-standard"></a>cpu-party | 931 ms | 931 ms | 984 ms | median | 125 |
| <a id="cpu-party-batch-t3-n5-f2-batch32-key-standard"></a>cpu-party-batch | 19.7 s | 19.7 s | 19.8 s | median | 6 |
| <a id="cpu-party-keygen-t3-n5-f2-batch32-key-standard"></a>cpu-party-keygen | 1.68 s | 1.67 s | 1.69 s | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-batch32-key-standard"></a>cpu-party-mean | 926 ms | 922 ms | 975 ms | median | 125 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-batch32-key-standard"></a>cpu-party-mean-keygen | 1.63 s | 1.62 s | 1.64 s | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-batch32-key-standard"></a>cpu-party-mean-offline | 916 ms | 913 ms | 965 ms | median | 125 |
| <a id="cpu-party-mean-online-t3-n5-f2-batch32-key-standard"></a>cpu-party-mean-online | 9.59 ms | 9.47 ms | 9.93 ms | median | 125 |
| <a id="cpu-party-offline-t3-n5-f2-batch32-key-standard"></a>cpu-party-offline | 921 ms | 921 ms | 974 ms | median | 125 |
| <a id="cpu-party-online-t3-n5-f2-batch32-key-standard"></a>cpu-party-online | 9.9 ms | 9.83 ms | 10.1 ms | median | 125 |
| <a id="cpu-party-string-t3-n5-f2-batch32-key-standard"></a>cpu-party-string | 188 ms | 181 ms | 190 ms | median | 3 |
| <a id="in-bytes-batch-t3-n5-f2-batch32-key-standard"></a>in-bytes-batch | 57.5 MB | 57.5 MB | 57.5 MB | mean | 6 |
| <a id="in-bytes-keygen-t3-n5-f2-batch32-key-standard"></a>in-bytes-keygen | 4.87 MB | 4.87 MB | 4.87 MB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-batch32-key-standard"></a>in-bytes-later | 2.77 MB | 2.68 MB | 2.95 MB | mean | 125 |
| <a id="in-bytes-offline-t3-n5-f2-batch32-key-standard"></a>in-bytes-offline | 2.76 MB | 2.67 MB | 2.95 MB | mean | 125 |
| <a id="in-bytes-online-t3-n5-f2-batch32-key-standard"></a>in-bytes-online | 6.62 kB | 6.34 kB | 7.11 kB | mean | 125 |
| <a id="rounds-keygen-t3-n5-f2-batch32-key-standard"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t3-n5-f2-batch32-key-standard"></a>rounds-offline | 20 | 20 | 20 | mean | 6 |
| <a id="rounds-online-t3-n5-f2-batch32-key-standard"></a>rounds-online | 6.11 | 5.86 | 6.56 | mean | 125 |
| <a id="rounds-online-p90-t3-n5-f2-batch32-key-standard"></a>rounds-online-p90 | 12 | 4 | 28 | p90 | 125 |
| <a id="store-t3-n5-f2-batch32-key-standard"></a>store | 52.8 kB | 52.8 kB | 52.8 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-batch32-key-standard"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t3-n5-f2-batch32-key-standard"></a>table-bytes | 99 MB | 99 MB | 99 MB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-batch32-key-standard"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-batch32-key-standard"></a>verify-time | 189 µs | 188 µs | 189 µs | median | 992 |
| <a id="void-t3-n5-f2-batch32-key-standard"></a>void | 0.00521 | 0 | 0.0156 | mean | 192 |
| <a id="wall-t3-n5-f2-batch32-key-standard"></a>wall | 1.01 s | 1 s | 1.06 s | median | 125 |
| <a id="wall-first-t3-n5-f2-batch32-key-standard"></a>wall-first | 21.5 s | 21.4 s | 21.6 s | median | 3 |
| <a id="wall-keygen-t3-n5-f2-batch32-key-standard"></a>wall-keygen | 1.8 s | 1.79 s | 1.81 s | median | 3 |
| <a id="wall-offline-t3-n5-f2-batch32-key-standard"></a>wall-offline | 995 ms | 987 ms | 1.05 s | median | 125 |
| <a id="wall-online-t3-n5-f2-batch32-key-standard"></a>wall-online | 14.7 ms | 14.6 ms | 14.9 ms | median | 125 |
| <a id="wall-online-p90-t3-n5-f2-batch32-key-standard"></a>wall-online-p90 | 27.5 ms | 9.37 ms | 63.9 ms | p90 | 125 |

<a id="t3-n5-f2-batch32-key-standard-narrow"></a>

## t = 3, n = 5, f = 2, batch = 32, key = standard-narrow

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-batch32-key-standard-narrow"></a>accept | 0.568 | 0.547 | 0.594 | mean | 192 |
| <a id="bytes-batch-t3-n5-f2-batch32-key-standard-narrow"></a>bytes-batch | 61.1 MB | 61.1 MB | 61.1 MB | mean | 6 |
| <a id="bytes-first-t3-n5-f2-batch32-key-standard-narrow"></a>bytes-first | 61.1 MB | 61.1 MB | 61.1 MB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-batch32-key-standard-narrow"></a>bytes-keygen | 5 MB | 5 MB | 5 MB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-batch32-key-standard-narrow"></a>bytes-later | 3.38 MB | 3.23 MB | 3.51 MB | mean | 109 |
| <a id="bytes-offline-t3-n5-f2-batch32-key-standard-narrow"></a>bytes-offline | 3.36 MB | 3.22 MB | 3.49 MB | mean | 109 |
| <a id="bytes-online-t3-n5-f2-batch32-key-standard-narrow"></a>bytes-online | 19.7 kB | 19 kB | 20.3 kB | mean | 109 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-batch32-key-standard-narrow"></a>coordinator-bytes-keygen | 24.2 MB | 24.2 MB | 24.2 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-batch32-key-standard-narrow"></a>coordinator-bytes-later | 9.5 MB | 9.09 MB | 9.86 MB | mean | 109 |
| <a id="coordinator-bytes-offline-t3-n5-f2-batch32-key-standard-narrow"></a>coordinator-bytes-offline | 9.48 MB | 9.06 MB | 9.84 MB | mean | 109 |
| <a id="coordinator-bytes-online-t3-n5-f2-batch32-key-standard-narrow"></a>coordinator-bytes-online | 22.6 kB | 21.9 kB | 23.4 kB | mean | 109 |
| <a id="cpu-coordinator-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-coordinator | 70.6 ms | 68.2 ms | 71.3 ms | median | 109 |
| <a id="cpu-coordinator-batch-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-coordinator-batch | 1.17 s | 1.16 s | 1.17 s | median | 6 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-coordinator-keygen | 103 ms | 103 ms | 103 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-coordinator-offline | 65.4 ms | 63.2 ms | 66 ms | median | 109 |
| <a id="cpu-coordinator-online-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-coordinator-online | 5.17 ms | 5.07 ms | 5.23 ms | median | 109 |
| <a id="cpu-party-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-party | 1.09 s | 1.07 s | 1.12 s | median | 109 |
| <a id="cpu-party-batch-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-party-batch | 19.5 s | 19.5 s | 19.6 s | median | 6 |
| <a id="cpu-party-keygen-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-party-keygen | 1.62 s | 1.61 s | 1.62 s | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-party-mean | 1.09 s | 1.06 s | 1.11 s | median | 109 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-party-mean-keygen | 1.6 s | 1.6 s | 1.6 s | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-party-mean-offline | 1.08 s | 1.05 s | 1.1 s | median | 109 |
| <a id="cpu-party-mean-online-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-party-mean-online | 10.9 ms | 10.7 ms | 11.1 ms | median | 109 |
| <a id="cpu-party-offline-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-party-offline | 1.08 s | 1.06 s | 1.11 s | median | 109 |
| <a id="cpu-party-online-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-party-online | 10.9 ms | 10.7 ms | 11.2 ms | median | 109 |
| <a id="cpu-party-string-t3-n5-f2-batch32-key-standard-narrow"></a>cpu-party-string | 173 ms | 173 ms | 174 ms | median | 3 |
| <a id="in-bytes-batch-t3-n5-f2-batch32-key-standard-narrow"></a>in-bytes-batch | 57.5 MB | 57.5 MB | 57.5 MB | mean | 6 |
| <a id="in-bytes-keygen-t3-n5-f2-batch32-key-standard-narrow"></a>in-bytes-keygen | 4.87 MB | 4.87 MB | 4.87 MB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-batch32-key-standard-narrow"></a>in-bytes-later | 3.17 MB | 3.03 MB | 3.29 MB | mean | 109 |
| <a id="in-bytes-offline-t3-n5-f2-batch32-key-standard-narrow"></a>in-bytes-offline | 3.16 MB | 3.03 MB | 3.28 MB | mean | 109 |
| <a id="in-bytes-online-t3-n5-f2-batch32-key-standard-narrow"></a>in-bytes-online | 7.55 kB | 7.29 kB | 7.79 kB | mean | 109 |
| <a id="rounds-keygen-t3-n5-f2-batch32-key-standard-narrow"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t3-n5-f2-batch32-key-standard-narrow"></a>rounds-offline | 20 | 20 | 20 | mean | 6 |
| <a id="rounds-online-t3-n5-f2-batch32-key-standard-narrow"></a>rounds-online | 6.97 | 6.74 | 7.2 | mean | 109 |
| <a id="rounds-online-p90-t3-n5-f2-batch32-key-standard-narrow"></a>rounds-online-p90 | 12 | 4 | 24 | p90 | 109 |
| <a id="store-t3-n5-f2-batch32-key-standard-narrow"></a>store | 52.8 kB | 52.8 kB | 52.8 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-batch32-key-standard-narrow"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t3-n5-f2-batch32-key-standard-narrow"></a>table-bytes | 99 MB | 99 MB | 99 MB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-batch32-key-standard-narrow"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-batch32-key-standard-narrow"></a>verify-time | 189 µs | 188 µs | 189 µs | median | 992 |
| <a id="void-t3-n5-f2-batch32-key-standard-narrow"></a>void | 0.0104 | 0 | 0.0156 | mean | 192 |
| <a id="wall-t3-n5-f2-batch32-key-standard-narrow"></a>wall | 1.18 s | 1.15 s | 1.2 s | median | 109 |
| <a id="wall-first-t3-n5-f2-batch32-key-standard-narrow"></a>wall-first | 21.1 s | 21 s | 21.2 s | median | 3 |
| <a id="wall-keygen-t3-n5-f2-batch32-key-standard-narrow"></a>wall-keygen | 1.74 s | 1.73 s | 1.75 s | median | 3 |
| <a id="wall-offline-t3-n5-f2-batch32-key-standard-narrow"></a>wall-offline | 1.16 s | 1.13 s | 1.18 s | median | 109 |
| <a id="wall-online-t3-n5-f2-batch32-key-standard-narrow"></a>wall-online | 16.1 ms | 15.8 ms | 16.4 ms | median | 109 |
| <a id="wall-online-p90-t3-n5-f2-batch32-key-standard-narrow"></a>wall-online-p90 | 27.6 ms | 9.4 ms | 55.7 ms | p90 | 109 |

<a id="t3-n5-f2-batch4-key-lopsided"></a>

## t = 3, n = 5, f = 2, batch = 4, key = lopsided

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-batch4-key-lopsided"></a>accept | 0.438 | 0.25 | 0.75 | mean | 16 |
| <a id="bytes-batch-t3-n5-f2-batch4-key-lopsided"></a>bytes-batch | 11.1 MB | 11.1 MB | 11.1 MB | mean | 4 |
| <a id="bytes-first-t3-n5-f2-batch4-key-lopsided"></a>bytes-first | 14.9 MB | 11.2 MB | 22.4 MB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-batch4-key-lopsided"></a>bytes-keygen | 8.39 MB | 5.03 MB | 10.1 MB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-batch4-key-lopsided"></a>bytes-later | 6.4 MB | 3.73 MB | 11.2 MB | mean | 7 |
| <a id="bytes-offline-t3-n5-f2-batch4-key-lopsided"></a>bytes-offline | 6.37 MB | 3.72 MB | 11.1 MB | mean | 7 |
| <a id="bytes-online-t3-n5-f2-batch4-key-lopsided"></a>bytes-online | 25.8 kB | 15 kB | 45.1 kB | mean | 7 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-batch4-key-lopsided"></a>coordinator-bytes-keygen | 40.4 MB | 24.2 MB | 48.5 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-batch4-key-lopsided"></a>coordinator-bytes-later | 17.8 MB | 10.4 MB | 31.2 MB | mean | 7 |
| <a id="coordinator-bytes-offline-t3-n5-f2-batch4-key-lopsided"></a>coordinator-bytes-offline | 17.8 MB | 10.4 MB | 31.2 MB | mean | 7 |
| <a id="coordinator-bytes-online-t3-n5-f2-batch4-key-lopsided"></a>coordinator-bytes-online | 29.7 kB | 17.3 kB | 52 kB | mean | 7 |
| <a id="cpu-coordinator-t3-n5-f2-batch4-key-lopsided"></a>cpu-coordinator | 102 ms | 84 ms | 149 ms | median | 7 |
| <a id="cpu-coordinator-batch-t3-n5-f2-batch4-key-lopsided"></a>cpu-coordinator-batch | 188 ms | 186 ms | 190 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-batch4-key-lopsided"></a>cpu-coordinator-keygen | 202 ms | 152 ms | 204 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-batch4-key-lopsided"></a>cpu-coordinator-offline | 95.5 ms | 79.1 ms | 140 ms | median | 7 |
| <a id="cpu-coordinator-online-t3-n5-f2-batch4-key-lopsided"></a>cpu-coordinator-online | 5.98 ms | 4.96 ms | 8.72 ms | median | 7 |
| <a id="cpu-party-t3-n5-f2-batch4-key-lopsided"></a>cpu-party | 1.87 s | 1.56 s | 2.76 s | median | 7 |
| <a id="cpu-party-batch-t3-n5-f2-batch4-key-lopsided"></a>cpu-party-batch | 3.67 s | 3.64 s | 3.68 s | median | 4 |
| <a id="cpu-party-keygen-t3-n5-f2-batch4-key-lopsided"></a>cpu-party-keygen | 3.39 s | 2.52 s | 3.41 s | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-batch4-key-lopsided"></a>cpu-party-mean | 1.84 s | 1.54 s | 2.73 s | median | 7 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-batch4-key-lopsided"></a>cpu-party-mean-keygen | 3.31 s | 2.48 s | 3.36 s | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-batch4-key-lopsided"></a>cpu-party-mean-offline | 1.83 s | 1.53 s | 2.71 s | median | 7 |
| <a id="cpu-party-mean-online-t3-n5-f2-batch4-key-lopsided"></a>cpu-party-mean-online | 12.7 ms | 10.5 ms | 18.9 ms | median | 7 |
| <a id="cpu-party-offline-t3-n5-f2-batch4-key-lopsided"></a>cpu-party-offline | 1.86 s | 1.55 s | 2.74 s | median | 7 |
| <a id="cpu-party-online-t3-n5-f2-batch4-key-lopsided"></a>cpu-party-online | 12.7 ms | 10.6 ms | 18.9 ms | median | 7 |
| <a id="cpu-party-string-t3-n5-f2-batch4-key-lopsided"></a>cpu-party-string | 39.9 ms | 39.8 ms | 40.1 ms | median | 3 |
| <a id="in-bytes-batch-t3-n5-f2-batch4-key-lopsided"></a>in-bytes-batch | 10.4 MB | 10.4 MB | 10.4 MB | mean | 4 |
| <a id="in-bytes-keygen-t3-n5-f2-batch4-key-lopsided"></a>in-bytes-keygen | 8.17 MB | 4.9 MB | 9.8 MB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-batch4-key-lopsided"></a>in-bytes-later | 5.96 MB | 3.48 MB | 10.4 MB | mean | 7 |
| <a id="in-bytes-offline-t3-n5-f2-batch4-key-lopsided"></a>in-bytes-offline | 5.95 MB | 3.47 MB | 10.4 MB | mean | 7 |
| <a id="in-bytes-online-t3-n5-f2-batch4-key-lopsided"></a>in-bytes-online | 9.9 kB | 5.77 kB | 17.3 kB | mean | 7 |
| <a id="rounds-keygen-t3-n5-f2-batch4-key-lopsided"></a>rounds-keygen | 51 | 31 | 61 | mean | 3 |
| <a id="rounds-offline-t3-n5-f2-batch4-key-lopsided"></a>rounds-offline | 20 | 20 | 20 | mean | 4 |
| <a id="rounds-online-t3-n5-f2-batch4-key-lopsided"></a>rounds-online | 9.14 | 5.33 | 16 | mean | 7 |
| <a id="store-t3-n5-f2-batch4-key-lopsided"></a>store | 52.8 kB | 52.8 kB | 52.8 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-batch4-key-lopsided"></a>store-pool | 626 kB | 626 kB | 626 kB | mean | 1 |
| <a id="table-bytes-t3-n5-f2-batch4-key-lopsided"></a>table-bytes | 24.1 MB | 24.1 MB | 24.1 MB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-batch4-key-lopsided"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-batch4-key-lopsided"></a>verify-time | 189 µs | 188 µs | 189 µs | median | 992 |
| <a id="void-t3-n5-f2-batch4-key-lopsided"></a>void | 0 | 0 | 0 | mean | 16 |
| <a id="wall-t3-n5-f2-batch4-key-lopsided"></a>wall | 1.97 s | 1.65 s | 2.92 s | median | 7 |
| <a id="wall-first-t3-n5-f2-batch4-key-lopsided"></a>wall-first | 3.94 s | 3.93 s | 5.82 s | median | 3 |
| <a id="wall-keygen-t3-n5-f2-batch4-key-lopsided"></a>wall-keygen | 3.63 s | 2.7 s | 3.65 s | median | 3 |
| <a id="wall-offline-t3-n5-f2-batch4-key-lopsided"></a>wall-offline | 1.95 s | 1.63 s | 2.89 s | median | 7 |
| <a id="wall-online-t3-n5-f2-batch4-key-lopsided"></a>wall-online | 18.8 ms | 15.6 ms | 27.7 ms | median | 7 |

<a id="t3-n5-f2-batch4-key-standard"></a>

## t = 3, n = 5, f = 2, batch = 4, key = standard

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-batch4-key-standard"></a>accept | 0.583 | 0.25 | 1 | mean | 12 |
| <a id="bytes-batch-t3-n5-f2-batch4-key-standard"></a>bytes-batch | 11.1 MB | 11.1 MB | 11.1 MB | mean | 3 |
| <a id="bytes-first-t3-n5-f2-batch4-key-standard"></a>bytes-first | 11.2 MB | 11.2 MB | 11.2 MB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-batch4-key-standard"></a>bytes-keygen | 5 MB | 5 MB | 5 MB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-batch4-key-standard"></a>bytes-later | 4.8 MB | 2.8 MB | 11.2 MB | mean | 7 |
| <a id="bytes-offline-t3-n5-f2-batch4-key-standard"></a>bytes-offline | 4.78 MB | 2.79 MB | 11.1 MB | mean | 7 |
| <a id="bytes-online-t3-n5-f2-batch4-key-standard"></a>bytes-online | 19.3 kB | 11.3 kB | 45.1 kB | mean | 7 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-batch4-key-standard"></a>coordinator-bytes-keygen | 24.2 MB | 24.2 MB | 24.2 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-batch4-key-standard"></a>coordinator-bytes-later | 13.4 MB | 7.8 MB | 31.2 MB | mean | 7 |
| <a id="coordinator-bytes-offline-t3-n5-f2-batch4-key-standard"></a>coordinator-bytes-offline | 13.4 MB | 7.79 MB | 31.2 MB | mean | 7 |
| <a id="coordinator-bytes-online-t3-n5-f2-batch4-key-standard"></a>coordinator-bytes-online | 22.3 kB | 13 kB | 52 kB | mean | 7 |
| <a id="cpu-coordinator-t3-n5-f2-batch4-key-standard"></a>cpu-coordinator | 103 ms | 77.9 ms | 157 ms | median | 7 |
| <a id="cpu-coordinator-batch-t3-n5-f2-batch4-key-standard"></a>cpu-coordinator-batch | 197 ms | 196 ms | 198 ms | median | 3 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-batch4-key-standard"></a>cpu-coordinator-keygen | 102 ms | 102 ms | 107 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-batch4-key-standard"></a>cpu-coordinator-offline | 97.5 ms | 73.4 ms | 149 ms | median | 7 |
| <a id="cpu-coordinator-online-t3-n5-f2-batch4-key-standard"></a>cpu-coordinator-online | 5.85 ms | 4.51 ms | 8.66 ms | median | 7 |
| <a id="cpu-party-t3-n5-f2-batch4-key-standard"></a>cpu-party | 1.91 s | 1.43 s | 2.86 s | median | 7 |
| <a id="cpu-party-batch-t3-n5-f2-batch4-key-standard"></a>cpu-party-batch | 3.75 s | 3.74 s | 3.75 s | median | 3 |
| <a id="cpu-party-keygen-t3-n5-f2-batch4-key-standard"></a>cpu-party-keygen | 1.72 s | 1.71 s | 1.74 s | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-batch4-key-standard"></a>cpu-party-mean | 1.89 s | 1.41 s | 2.81 s | median | 7 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-batch4-key-standard"></a>cpu-party-mean-keygen | 1.67 s | 1.67 s | 1.71 s | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-batch4-key-standard"></a>cpu-party-mean-offline | 1.87 s | 1.4 s | 2.8 s | median | 7 |
| <a id="cpu-party-mean-online-t3-n5-f2-batch4-key-standard"></a>cpu-party-mean-online | 12.5 ms | 9.4 ms | 18.7 ms | median | 7 |
| <a id="cpu-party-offline-t3-n5-f2-batch4-key-standard"></a>cpu-party-offline | 1.9 s | 1.42 s | 2.84 s | median | 7 |
| <a id="cpu-party-online-t3-n5-f2-batch4-key-standard"></a>cpu-party-online | 12.6 ms | 9.42 ms | 18.7 ms | median | 7 |
| <a id="cpu-party-string-t3-n5-f2-batch4-key-standard"></a>cpu-party-string | 40.4 ms | 40.3 ms | 41.2 ms | median | 3 |
| <a id="in-bytes-batch-t3-n5-f2-batch4-key-standard"></a>in-bytes-batch | 10.4 MB | 10.4 MB | 10.4 MB | mean | 3 |
| <a id="in-bytes-keygen-t3-n5-f2-batch4-key-standard"></a>in-bytes-keygen | 4.87 MB | 4.87 MB | 4.87 MB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-batch4-key-standard"></a>in-bytes-later | 4.47 MB | 2.61 MB | 10.4 MB | mean | 7 |
| <a id="in-bytes-offline-t3-n5-f2-batch4-key-standard"></a>in-bytes-offline | 4.46 MB | 2.6 MB | 10.4 MB | mean | 7 |
| <a id="in-bytes-online-t3-n5-f2-batch4-key-standard"></a>in-bytes-online | 7.42 kB | 4.33 kB | 17.3 kB | mean | 7 |
| <a id="rounds-keygen-t3-n5-f2-batch4-key-standard"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t3-n5-f2-batch4-key-standard"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t3-n5-f2-batch4-key-standard"></a>rounds-online | 6.86 | 4 | 16 | mean | 7 |
| <a id="store-t3-n5-f2-batch4-key-standard"></a>store | 52.8 kB | 52.8 kB | 52.8 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-batch4-key-standard"></a>store-pool | 626 kB | 626 kB | 626 kB | mean | 1 |
| <a id="table-bytes-t3-n5-f2-batch4-key-standard"></a>table-bytes | 24.1 MB | 24.1 MB | 24.1 MB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-batch4-key-standard"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-batch4-key-standard"></a>verify-time | 189 µs | 188 µs | 189 µs | median | 992 |
| <a id="void-t3-n5-f2-batch4-key-standard"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t3-n5-f2-batch4-key-standard"></a>wall | 2.02 s | 1.52 s | 3.02 s | median | 7 |
| <a id="wall-first-t3-n5-f2-batch4-key-standard"></a>wall-first | 4.01 s | 4 s | 4.03 s | median | 3 |
| <a id="wall-keygen-t3-n5-f2-batch4-key-standard"></a>wall-keygen | 1.84 s | 1.84 s | 1.87 s | median | 3 |
| <a id="wall-offline-t3-n5-f2-batch4-key-standard"></a>wall-offline | 2 s | 1.5 s | 2.99 s | median | 7 |
| <a id="wall-online-t3-n5-f2-batch4-key-standard"></a>wall-online | 18.5 ms | 14 ms | 27.6 ms | median | 7 |

<a id="t3-n5-f2-batch4-key-standard-narrow"></a>

## t = 3, n = 5, f = 2, batch = 4, key = standard-narrow

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-batch4-key-standard-narrow"></a>accept | 0.562 | 0.375 | 0.75 | mean | 16 |
| <a id="bytes-batch-t3-n5-f2-batch4-key-standard-narrow"></a>bytes-batch | 11.1 MB | 11.1 MB | 11.1 MB | mean | 4 |
| <a id="bytes-first-t3-n5-f2-batch4-key-standard-narrow"></a>bytes-first | 14.9 MB | 11.2 MB | 22.4 MB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f2-batch4-key-standard-narrow"></a>bytes-keygen | 5 MB | 5 MB | 5 MB | mean | 3 |
| <a id="bytes-later-t3-n5-f2-batch4-key-standard-narrow"></a>bytes-later | 4.97 MB | 3.73 MB | 7.46 MB | mean | 9 |
| <a id="bytes-offline-t3-n5-f2-batch4-key-standard-narrow"></a>bytes-offline | 4.95 MB | 3.72 MB | 7.43 MB | mean | 9 |
| <a id="bytes-online-t3-n5-f2-batch4-key-standard-narrow"></a>bytes-online | 20.1 kB | 15 kB | 30.1 kB | mean | 9 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-batch4-key-standard-narrow"></a>coordinator-bytes-keygen | 24.2 MB | 24.2 MB | 24.2 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f2-batch4-key-standard-narrow"></a>coordinator-bytes-later | 13.9 MB | 10.4 MB | 20.8 MB | mean | 9 |
| <a id="coordinator-bytes-offline-t3-n5-f2-batch4-key-standard-narrow"></a>coordinator-bytes-offline | 13.8 MB | 10.4 MB | 20.8 MB | mean | 9 |
| <a id="coordinator-bytes-online-t3-n5-f2-batch4-key-standard-narrow"></a>coordinator-bytes-online | 23.1 kB | 17.3 kB | 34.6 kB | mean | 9 |
| <a id="cpu-coordinator-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-coordinator | 65.8 ms | 65.6 ms | 99.1 ms | median | 9 |
| <a id="cpu-coordinator-batch-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-coordinator-batch | 185 ms | 185 ms | 186 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-coordinator-keygen | 104 ms | 103 ms | 104 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-coordinator-offline | 61.8 ms | 61.7 ms | 93.2 ms | median | 9 |
| <a id="cpu-coordinator-online-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-coordinator-online | 3.96 ms | 3.95 ms | 5.88 ms | median | 9 |
| <a id="cpu-party-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-party | 1.27 s | 1.26 s | 1.88 s | median | 9 |
| <a id="cpu-party-batch-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-party-batch | 3.7 s | 3.69 s | 3.72 s | median | 4 |
| <a id="cpu-party-keygen-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-party-keygen | 1.66 s | 1.63 s | 1.67 s | median | 3 |
| <a id="cpu-party-mean-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-party-mean | 1.23 s | 1.22 s | 1.84 s | median | 9 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-party-mean-keygen | 1.62 s | 1.61 s | 1.62 s | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-party-mean-offline | 1.22 s | 1.22 s | 1.83 s | median | 9 |
| <a id="cpu-party-mean-online-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-party-mean-online | 8.38 ms | 8.35 ms | 12.6 ms | median | 9 |
| <a id="cpu-party-offline-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-party-offline | 1.26 s | 1.25 s | 1.86 s | median | 9 |
| <a id="cpu-party-online-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-party-online | 8.4 ms | 8.37 ms | 12.7 ms | median | 9 |
| <a id="cpu-party-string-t3-n5-f2-batch4-key-standard-narrow"></a>cpu-party-string | 39.7 ms | 39.7 ms | 39.8 ms | median | 3 |
| <a id="in-bytes-batch-t3-n5-f2-batch4-key-standard-narrow"></a>in-bytes-batch | 10.4 MB | 10.4 MB | 10.4 MB | mean | 4 |
| <a id="in-bytes-keygen-t3-n5-f2-batch4-key-standard-narrow"></a>in-bytes-keygen | 4.87 MB | 4.87 MB | 4.87 MB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f2-batch4-key-standard-narrow"></a>in-bytes-later | 4.64 MB | 3.48 MB | 6.96 MB | mean | 9 |
| <a id="in-bytes-offline-t3-n5-f2-batch4-key-standard-narrow"></a>in-bytes-offline | 4.63 MB | 3.47 MB | 6.94 MB | mean | 9 |
| <a id="in-bytes-online-t3-n5-f2-batch4-key-standard-narrow"></a>in-bytes-online | 7.7 kB | 5.77 kB | 11.5 kB | mean | 9 |
| <a id="rounds-keygen-t3-n5-f2-batch4-key-standard-narrow"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t3-n5-f2-batch4-key-standard-narrow"></a>rounds-offline | 20 | 20 | 20 | mean | 4 |
| <a id="rounds-online-t3-n5-f2-batch4-key-standard-narrow"></a>rounds-online | 7.11 | 5.33 | 10.7 | mean | 9 |
| <a id="store-t3-n5-f2-batch4-key-standard-narrow"></a>store | 52.8 kB | 52.8 kB | 52.8 kB | mean | 3 |
| <a id="store-pool-t3-n5-f2-batch4-key-standard-narrow"></a>store-pool | 626 kB | 626 kB | 626 kB | mean | 1 |
| <a id="table-bytes-t3-n5-f2-batch4-key-standard-narrow"></a>table-bytes | 24.1 MB | 24.1 MB | 24.1 MB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-batch4-key-standard-narrow"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-batch4-key-standard-narrow"></a>verify-time | 188 µs | 188 µs | 189 µs | median | 992 |
| <a id="void-t3-n5-f2-batch4-key-standard-narrow"></a>void | 0 | 0 | 0 | mean | 16 |
| <a id="wall-t3-n5-f2-batch4-key-standard-narrow"></a>wall | 1.34 s | 1.33 s | 1.98 s | median | 9 |
| <a id="wall-first-t3-n5-f2-batch4-key-standard-narrow"></a>wall-first | 3.98 s | 3.96 s | 5.91 s | median | 3 |
| <a id="wall-keygen-t3-n5-f2-batch4-key-standard-narrow"></a>wall-keygen | 1.77 s | 1.75 s | 1.8 s | median | 3 |
| <a id="wall-offline-t3-n5-f2-batch4-key-standard-narrow"></a>wall-offline | 1.32 s | 1.32 s | 1.96 s | median | 9 |
| <a id="wall-online-t3-n5-f2-batch4-key-standard-narrow"></a>wall-online | 12.5 ms | 12.4 ms | 18.7 ms | median | 9 |

<a id="t7-n10-f6-batch32-key-lopsided"></a>

## t = 7, n = 10, f = 6, batch = 32, key = lopsided

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-batch32-key-lopsided"></a>accept | 0.667 | 0.625 | 0.75 | mean | 192 |
| <a id="bytes-batch-t7-n10-f6-batch32-key-lopsided"></a>bytes-batch | 61.5 MB | 61.5 MB | 61.5 MB | mean | 6 |
| <a id="bytes-first-t7-n10-f6-batch32-key-lopsided"></a>bytes-first | 61.5 MB | 61.5 MB | 61.5 MB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f6-batch32-key-lopsided"></a>bytes-keygen | 5.25 MB | 5.25 MB | 5.25 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f6-batch32-key-lopsided"></a>bytes-later | 2.9 MB | 2.58 MB | 3.09 MB | mean | 128 |
| <a id="bytes-offline-t7-n10-f6-batch32-key-lopsided"></a>bytes-offline | 2.88 MB | 2.56 MB | 3.07 MB | mean | 128 |
| <a id="bytes-online-t7-n10-f6-batch32-key-lopsided"></a>bytes-online | 16.8 kB | 14.8 kB | 18.1 kB | mean | 128 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-batch32-key-lopsided"></a>coordinator-bytes-keygen | 55.5 MB | 55.5 MB | 55.5 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f6-batch32-key-lopsided"></a>coordinator-bytes-later | 18.7 MB | 16.7 MB | 20 MB | mean | 128 |
| <a id="coordinator-bytes-offline-t7-n10-f6-batch32-key-lopsided"></a>coordinator-bytes-offline | 18.7 MB | 16.6 MB | 19.9 MB | mean | 128 |
| <a id="coordinator-bytes-online-t7-n10-f6-batch32-key-lopsided"></a>coordinator-bytes-online | 45 kB | 39.8 kB | 48.5 kB | mean | 128 |
| <a id="cpu-coordinator-t7-n10-f6-batch32-key-lopsided"></a>cpu-coordinator | 93 ms | 84.8 ms | 93.1 ms | median | 128 |
| <a id="cpu-coordinator-batch-t7-n10-f6-batch32-key-lopsided"></a>cpu-coordinator-batch | 1.76 s | 1.75 s | 1.76 s | median | 6 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-batch32-key-lopsided"></a>cpu-coordinator-keygen | 166 ms | 164 ms | 170 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f6-batch32-key-lopsided"></a>cpu-coordinator-offline | 88.1 ms | 80.2 ms | 88.1 ms | median | 128 |
| <a id="cpu-coordinator-online-t7-n10-f6-batch32-key-lopsided"></a>cpu-coordinator-online | 4.95 ms | 4.52 ms | 4.96 ms | median | 128 |
| <a id="cpu-party-t7-n10-f6-batch32-key-lopsided"></a>cpu-party | 1.01 s | 922 ms | 1.01 s | median | 128 |
| <a id="cpu-party-batch-t7-n10-f6-batch32-key-lopsided"></a>cpu-party-batch | 19.8 s | 19.8 s | 19.9 s | median | 6 |
| <a id="cpu-party-keygen-t7-n10-f6-batch32-key-lopsided"></a>cpu-party-keygen | 1.82 s | 1.82 s | 1.83 s | median | 3 |
| <a id="cpu-party-mean-t7-n10-f6-batch32-key-lopsided"></a>cpu-party-mean | 994 ms | 910 ms | 996 ms | median | 128 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-batch32-key-lopsided"></a>cpu-party-mean-keygen | 1.79 s | 1.79 s | 1.79 s | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f6-batch32-key-lopsided"></a>cpu-party-mean-offline | 984 ms | 901 ms | 986 ms | median | 128 |
| <a id="cpu-party-mean-online-t7-n10-f6-batch32-key-lopsided"></a>cpu-party-mean-online | 10 ms | 9.18 ms | 10.1 ms | median | 128 |
| <a id="cpu-party-offline-t7-n10-f6-batch32-key-lopsided"></a>cpu-party-offline | 996 ms | 913 ms | 1 s | median | 128 |
| <a id="cpu-party-online-t7-n10-f6-batch32-key-lopsided"></a>cpu-party-online | 10 ms | 9.32 ms | 10.1 ms | median | 128 |
| <a id="cpu-party-string-t7-n10-f6-batch32-key-lopsided"></a>cpu-party-string | 193 ms | 192 ms | 196 ms | median | 3 |
| <a id="in-bytes-batch-t7-n10-f6-batch32-key-lopsided"></a>in-bytes-batch | 57.1 MB | 57.1 MB | 57.1 MB | mean | 6 |
| <a id="in-bytes-keygen-t7-n10-f6-batch32-key-lopsided"></a>in-bytes-keygen | 5.59 MB | 5.59 MB | 5.59 MB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f6-batch32-key-lopsided"></a>in-bytes-later | 2.68 MB | 2.38 MB | 2.86 MB | mean | 128 |
| <a id="in-bytes-offline-t7-n10-f6-batch32-key-lopsided"></a>in-bytes-offline | 2.68 MB | 2.38 MB | 2.85 MB | mean | 128 |
| <a id="in-bytes-online-t7-n10-f6-batch32-key-lopsided"></a>in-bytes-online | 6.43 kB | 5.68 kB | 6.93 kB | mean | 128 |
| <a id="rounds-keygen-t7-n10-f6-batch32-key-lopsided"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t7-n10-f6-batch32-key-lopsided"></a>rounds-offline | 20 | 20 | 20 | mean | 6 |
| <a id="rounds-online-t7-n10-f6-batch32-key-lopsided"></a>rounds-online | 5.94 | 5.25 | 6.4 | mean | 128 |
| <a id="rounds-online-p90-t7-n10-f6-batch32-key-lopsided"></a>rounds-online-p90 | 8 | 4 | 20 | p90 | 128 |
| <a id="store-t7-n10-f6-batch32-key-lopsided"></a>store | 60.8 kB | 60.8 kB | 60.8 kB | mean | 3 |
| <a id="store-pool-t7-n10-f6-batch32-key-lopsided"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t7-n10-f6-batch32-key-lopsided"></a>table-bytes | 112 MB | 112 MB | 112 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-batch32-key-lopsided"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-batch32-key-lopsided"></a>verify-time | 189 µs | 189 µs | 189 µs | median | 992 |
| <a id="void-t7-n10-f6-batch32-key-lopsided"></a>void | 0.0104 | 0 | 0.0156 | mean | 192 |
| <a id="wall-t7-n10-f6-batch32-key-lopsided"></a>wall | 1.12 s | 1.03 s | 1.12 s | median | 128 |
| <a id="wall-first-t7-n10-f6-batch32-key-lopsided"></a>wall-first | 22 s | 22 s | 22 s | median | 3 |
| <a id="wall-keygen-t7-n10-f6-batch32-key-lopsided"></a>wall-keygen | 2.03 s | 2.02 s | 2.03 s | median | 3 |
| <a id="wall-offline-t7-n10-f6-batch32-key-lopsided"></a>wall-offline | 1.1 s | 1.01 s | 1.11 s | median | 128 |
| <a id="wall-online-t7-n10-f6-batch32-key-lopsided"></a>wall-online | 15.1 ms | 13.9 ms | 15.1 ms | median | 128 |
| <a id="wall-online-p90-t7-n10-f6-batch32-key-lopsided"></a>wall-online-p90 | 20.9 ms | 9.65 ms | 47.1 ms | p90 | 128 |

<a id="t7-n10-f6-batch32-key-standard-products-carries"></a>

## t = 7, n = 10, f = 6, batch = 32, key = standard, products = carries

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-batch32-key-standard-products-carries"></a>accept | 0.568 | 0.5 | 0.609 | mean | 192 |
| <a id="bytes-batch-t7-n10-f6-batch32-key-standard-products-carries"></a>bytes-batch | 56.6 MB | 56.6 MB | 56.6 MB | mean | 6 |
| <a id="bytes-first-t7-n10-f6-batch32-key-standard-products-carries"></a>bytes-first | 56.6 MB | 56.6 MB | 56.6 MB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f6-batch32-key-standard-products-carries"></a>bytes-keygen | 4.47 MB | 4.47 MB | 4.47 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f6-batch32-key-standard-products-carries"></a>bytes-later | 3.13 MB | 2.92 MB | 3.56 MB | mean | 109 |
| <a id="bytes-offline-t7-n10-f6-batch32-key-standard-products-carries"></a>bytes-offline | 3.11 MB | 2.9 MB | 3.54 MB | mean | 109 |
| <a id="bytes-online-t7-n10-f6-batch32-key-standard-products-carries"></a>bytes-online | 19.9 kB | 18.5 kB | 22.6 kB | mean | 109 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-batch32-key-standard-products-carries"></a>coordinator-bytes-keygen | 54.8 MB | 54.8 MB | 54.8 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f6-batch32-key-standard-products-carries"></a>coordinator-bytes-later | 21.8 MB | 20.3 MB | 24.7 MB | mean | 109 |
| <a id="coordinator-bytes-offline-t7-n10-f6-batch32-key-standard-products-carries"></a>coordinator-bytes-offline | 21.7 MB | 20.2 MB | 24.6 MB | mean | 109 |
| <a id="coordinator-bytes-online-t7-n10-f6-batch32-key-standard-products-carries"></a>coordinator-bytes-online | 53.4 kB | 49.7 kB | 60.6 kB | mean | 109 |
| <a id="cpu-coordinator-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-coordinator | 102 ms | 100 ms | 110 ms | median | 109 |
| <a id="cpu-coordinator-batch-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-coordinator-batch | 1.8 s | 1.79 s | 1.84 s | median | 6 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-coordinator-keygen | 165 ms | 164 ms | 169 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-coordinator-offline | 96.7 ms | 95.3 ms | 105 ms | median | 109 |
| <a id="cpu-coordinator-online-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-coordinator-online | 5.2 ms | 5.16 ms | 5.71 ms | median | 109 |
| <a id="cpu-party-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-party | 1.09 s | 1.09 s | 1.2 s | median | 109 |
| <a id="cpu-party-batch-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-party-batch | 20.6 s | 20.4 s | 20.8 s | median | 6 |
| <a id="cpu-party-keygen-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-party-keygen | 1.87 s | 1.86 s | 1.89 s | median | 3 |
| <a id="cpu-party-mean-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-party-mean | 1.06 s | 1.06 s | 1.17 s | median | 109 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-party-mean-keygen | 1.81 s | 1.81 s | 1.82 s | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-party-mean-offline | 1.05 s | 1.05 s | 1.16 s | median | 109 |
| <a id="cpu-party-mean-online-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-party-mean-online | 10.7 ms | 10.7 ms | 11.9 ms | median | 109 |
| <a id="cpu-party-offline-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-party-offline | 1.08 s | 1.08 s | 1.19 s | median | 109 |
| <a id="cpu-party-online-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-party-online | 11.1 ms | 10.9 ms | 12.4 ms | median | 109 |
| <a id="cpu-party-string-t7-n10-f6-batch32-key-standard-products-carries"></a>cpu-party-string | 179 ms | 179 ms | 187 ms | median | 3 |
| <a id="in-bytes-batch-t7-n10-f6-batch32-key-standard-products-carries"></a>in-bytes-batch | 56.3 MB | 56.3 MB | 56.3 MB | mean | 6 |
| <a id="in-bytes-keygen-t7-n10-f6-batch32-key-standard-products-carries"></a>in-bytes-keygen | 5.48 MB | 5.48 MB | 5.48 MB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f6-batch32-key-standard-products-carries"></a>in-bytes-later | 3.11 MB | 2.9 MB | 3.53 MB | mean | 109 |
| <a id="in-bytes-offline-t7-n10-f6-batch32-key-standard-products-carries"></a>in-bytes-offline | 3.1 MB | 2.89 MB | 3.52 MB | mean | 109 |
| <a id="in-bytes-online-t7-n10-f6-batch32-key-standard-products-carries"></a>in-bytes-online | 7.63 kB | 7.11 kB | 8.66 kB | mean | 109 |
| <a id="rounds-keygen-t7-n10-f6-batch32-key-standard-products-carries"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t7-n10-f6-batch32-key-standard-products-carries"></a>rounds-offline | 20 | 20 | 20 | mean | 6 |
| <a id="rounds-online-t7-n10-f6-batch32-key-standard-products-carries"></a>rounds-online | 7.05 | 6.56 | 8 | mean | 109 |
| <a id="rounds-online-p90-t7-n10-f6-batch32-key-standard-products-carries"></a>rounds-online-p90 | 12 | 4 | 20 | p90 | 109 |
| <a id="store-t7-n10-f6-batch32-key-standard-products-carries"></a>store | 60.8 kB | 60.8 kB | 60.8 kB | mean | 3 |
| <a id="store-pool-t7-n10-f6-batch32-key-standard-products-carries"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t7-n10-f6-batch32-key-standard-products-carries"></a>table-bytes | 112 MB | 112 MB | 112 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-batch32-key-standard-products-carries"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-batch32-key-standard-products-carries"></a>verify-time | 186 µs | 186 µs | 186 µs | median | 992 |
| <a id="void-t7-n10-f6-batch32-key-standard-products-carries"></a>void | 0 | 0 | 0 | mean | 192 |
| <a id="wall-t7-n10-f6-batch32-key-standard-products-carries"></a>wall | 1.2 s | 1.2 s | 1.32 s | median | 109 |
| <a id="wall-first-t7-n10-f6-batch32-key-standard-products-carries"></a>wall-first | 22.7 s | 22.5 s | 22.9 s | median | 3 |
| <a id="wall-keygen-t7-n10-f6-batch32-key-standard-products-carries"></a>wall-keygen | 2.07 s | 2.05 s | 2.1 s | median | 3 |
| <a id="wall-offline-t7-n10-f6-batch32-key-standard-products-carries"></a>wall-offline | 1.18 s | 1.18 s | 1.3 s | median | 109 |
| <a id="wall-online-t7-n10-f6-batch32-key-standard-products-carries"></a>wall-online | 16.4 ms | 16.3 ms | 18.9 ms | median | 109 |
| <a id="wall-online-p90-t7-n10-f6-batch32-key-standard-products-carries"></a>wall-online-p90 | 29.4 ms | 9.77 ms | 48.2 ms | p90 | 109 |

<a id="t7-n10-f6-batch32-key-standard"></a>

## t = 7, n = 10, f = 6, batch = 32, key = standard

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-batch32-key-standard"></a>accept | 0.562 | 0.51 | 0.656 | mean | 224 |
| <a id="bytes-batch-t7-n10-f6-batch32-key-standard"></a>bytes-batch | 61.5 MB | 61.5 MB | 61.5 MB | mean | 7 |
| <a id="bytes-first-t7-n10-f6-batch32-key-standard"></a>bytes-first | 61.5 MB | 61.5 MB | 61.5 MB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f6-batch32-key-standard"></a>bytes-keygen | 5.21 MB | 5.21 MB | 5.21 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f6-batch32-key-standard"></a>bytes-later | 3.43 MB | 2.94 MB | 3.78 MB | mean | 126 |
| <a id="bytes-offline-t7-n10-f6-batch32-key-standard"></a>bytes-offline | 3.41 MB | 2.93 MB | 3.76 MB | mean | 126 |
| <a id="bytes-online-t7-n10-f6-batch32-key-standard"></a>bytes-online | 19.8 kB | 17.2 kB | 21.7 kB | mean | 126 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-batch32-key-standard"></a>coordinator-bytes-keygen | 55.4 MB | 55.4 MB | 55.4 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f6-batch32-key-standard"></a>coordinator-bytes-later | 22.2 MB | 19 MB | 24.5 MB | mean | 126 |
| <a id="coordinator-bytes-offline-t7-n10-f6-batch32-key-standard"></a>coordinator-bytes-offline | 22.2 MB | 19 MB | 24.4 MB | mean | 126 |
| <a id="coordinator-bytes-online-t7-n10-f6-batch32-key-standard"></a>coordinator-bytes-online | 53.2 kB | 46.2 kB | 58.1 kB | mean | 126 |
| <a id="cpu-coordinator-t7-n10-f6-batch32-key-standard"></a>cpu-coordinator | 106 ms | 97.7 ms | 110 ms | median | 126 |
| <a id="cpu-coordinator-batch-t7-n10-f6-batch32-key-standard"></a>cpu-coordinator-batch | 1.77 s | 1.76 s | 1.78 s | median | 7 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-batch32-key-standard"></a>cpu-coordinator-keygen | 175 ms | 172 ms | 175 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f6-batch32-key-standard"></a>cpu-coordinator-offline | 100 ms | 92.5 ms | 104 ms | median | 126 |
| <a id="cpu-coordinator-online-t7-n10-f6-batch32-key-standard"></a>cpu-coordinator-online | 5.6 ms | 5.18 ms | 5.97 ms | median | 126 |
| <a id="cpu-party-t7-n10-f6-batch32-key-standard"></a>cpu-party | 1.16 s | 1.07 s | 1.19 s | median | 126 |
| <a id="cpu-party-batch-t7-n10-f6-batch32-key-standard"></a>cpu-party-batch | 20 s | 19.9 s | 20.1 s | median | 7 |
| <a id="cpu-party-keygen-t7-n10-f6-batch32-key-standard"></a>cpu-party-keygen | 1.82 s | 1.8 s | 1.84 s | median | 3 |
| <a id="cpu-party-mean-t7-n10-f6-batch32-key-standard"></a>cpu-party-mean | 1.14 s | 1.05 s | 1.18 s | median | 126 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-batch32-key-standard"></a>cpu-party-mean-keygen | 1.76 s | 1.76 s | 1.78 s | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f6-batch32-key-standard"></a>cpu-party-mean-offline | 1.13 s | 1.04 s | 1.17 s | median | 126 |
| <a id="cpu-party-mean-online-t7-n10-f6-batch32-key-standard"></a>cpu-party-mean-online | 11.7 ms | 10.7 ms | 12 ms | median | 126 |
| <a id="cpu-party-offline-t7-n10-f6-batch32-key-standard"></a>cpu-party-offline | 1.15 s | 1.06 s | 1.18 s | median | 126 |
| <a id="cpu-party-online-t7-n10-f6-batch32-key-standard"></a>cpu-party-online | 12.2 ms | 11.2 ms | 12.3 ms | median | 126 |
| <a id="cpu-party-string-t7-n10-f6-batch32-key-standard"></a>cpu-party-string | 196 ms | 195 ms | 202 ms | median | 3 |
| <a id="in-bytes-batch-t7-n10-f6-batch32-key-standard"></a>in-bytes-batch | 57.1 MB | 57.1 MB | 57.1 MB | mean | 7 |
| <a id="in-bytes-keygen-t7-n10-f6-batch32-key-standard"></a>in-bytes-keygen | 5.56 MB | 5.56 MB | 5.56 MB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f6-batch32-key-standard"></a>in-bytes-later | 3.18 MB | 2.72 MB | 3.5 MB | mean | 126 |
| <a id="in-bytes-offline-t7-n10-f6-batch32-key-standard"></a>in-bytes-offline | 3.17 MB | 2.72 MB | 3.49 MB | mean | 126 |
| <a id="in-bytes-online-t7-n10-f6-batch32-key-standard"></a>in-bytes-online | 7.59 kB | 6.6 kB | 8.31 kB | mean | 126 |
| <a id="rounds-keygen-t7-n10-f6-batch32-key-standard"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t7-n10-f6-batch32-key-standard"></a>rounds-offline | 20 | 20 | 20 | mean | 7 |
| <a id="rounds-online-t7-n10-f6-batch32-key-standard"></a>rounds-online | 7.02 | 6.1 | 7.67 | mean | 126 |
| <a id="rounds-online-p90-t7-n10-f6-batch32-key-standard"></a>rounds-online-p90 | 12 | 4 | 24 | p90 | 126 |
| <a id="store-t7-n10-f6-batch32-key-standard"></a>store | 60.8 kB | 60.8 kB | 60.8 kB | mean | 3 |
| <a id="store-pool-t7-n10-f6-batch32-key-standard"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t7-n10-f6-batch32-key-standard"></a>table-bytes | 112 MB | 112 MB | 112 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-batch32-key-standard"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-batch32-key-standard"></a>verify-time | 190 µs | 189 µs | 190 µs | median | 992 |
| <a id="void-t7-n10-f6-batch32-key-standard"></a>void | 0.0134 | 0 | 0.0208 | mean | 224 |
| <a id="wall-t7-n10-f6-batch32-key-standard"></a>wall | 1.28 s | 1.18 s | 1.32 s | median | 126 |
| <a id="wall-first-t7-n10-f6-batch32-key-standard"></a>wall-first | 22.1 s | 22 s | 22.1 s | median | 3 |
| <a id="wall-keygen-t7-n10-f6-batch32-key-standard"></a>wall-keygen | 2.02 s | 2.02 s | 2.05 s | median | 3 |
| <a id="wall-offline-t7-n10-f6-batch32-key-standard"></a>wall-offline | 1.26 s | 1.16 s | 1.3 s | median | 126 |
| <a id="wall-online-t7-n10-f6-batch32-key-standard"></a>wall-online | 18.7 ms | 17 ms | 19.1 ms | median | 126 |
| <a id="wall-online-p90-t7-n10-f6-batch32-key-standard"></a>wall-online-p90 | 32.6 ms | 10.4 ms | 60.8 ms | p90 | 126 |

<a id="t7-n10-f6-batch32-key-standard-narrow"></a>

## t = 7, n = 10, f = 6, batch = 32, key = standard-narrow

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-batch32-key-standard-narrow"></a>accept | 0.635 | 0.562 | 0.703 | mean | 192 |
| <a id="bytes-batch-t7-n10-f6-batch32-key-standard-narrow"></a>bytes-batch | 61.5 MB | 61.5 MB | 61.5 MB | mean | 6 |
| <a id="bytes-first-t7-n10-f6-batch32-key-standard-narrow"></a>bytes-first | 61.5 MB | 61.5 MB | 61.5 MB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f6-batch32-key-standard-narrow"></a>bytes-keygen | 5.21 MB | 5.21 MB | 5.21 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f6-batch32-key-standard-narrow"></a>bytes-later | 3.04 MB | 2.75 MB | 3.43 MB | mean | 122 |
| <a id="bytes-offline-t7-n10-f6-batch32-key-standard-narrow"></a>bytes-offline | 3.02 MB | 2.73 MB | 3.41 MB | mean | 122 |
| <a id="bytes-online-t7-n10-f6-batch32-key-standard-narrow"></a>bytes-online | 17.6 kB | 15.8 kB | 19.8 kB | mean | 122 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-batch32-key-standard-narrow"></a>coordinator-bytes-keygen | 55.4 MB | 55.4 MB | 55.4 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f6-batch32-key-standard-narrow"></a>coordinator-bytes-later | 19.7 MB | 17.8 MB | 22.2 MB | mean | 122 |
| <a id="coordinator-bytes-offline-t7-n10-f6-batch32-key-standard-narrow"></a>coordinator-bytes-offline | 19.6 MB | 17.7 MB | 22.2 MB | mean | 122 |
| <a id="coordinator-bytes-online-t7-n10-f6-batch32-key-standard-narrow"></a>coordinator-bytes-online | 47.2 kB | 42.4 kB | 53 kB | mean | 122 |
| <a id="cpu-coordinator-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-coordinator | 89.1 ms | 85.8 ms | 94.7 ms | median | 122 |
| <a id="cpu-coordinator-batch-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-coordinator-batch | 1.73 s | 1.72 s | 1.73 s | median | 6 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-coordinator-keygen | 159 ms | 159 ms | 160 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-coordinator-offline | 84.3 ms | 80.7 ms | 89.5 ms | median | 122 |
| <a id="cpu-coordinator-online-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-coordinator-online | 5.16 ms | 5 ms | 5.33 ms | median | 122 |
| <a id="cpu-party-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-party | 975 ms | 932 ms | 1.04 s | median | 122 |
| <a id="cpu-party-batch-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-party-batch | 19.7 s | 19.7 s | 19.7 s | median | 6 |
| <a id="cpu-party-keygen-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-party-keygen | 1.79 s | 1.78 s | 1.8 s | median | 3 |
| <a id="cpu-party-mean-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-party-mean | 966 ms | 923 ms | 1.03 s | median | 122 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-party-mean-keygen | 1.75 s | 1.74 s | 1.76 s | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-party-mean-offline | 956 ms | 913 ms | 1.02 s | median | 122 |
| <a id="cpu-party-mean-online-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-party-mean-online | 9.9 ms | 9.44 ms | 10.5 ms | median | 122 |
| <a id="cpu-party-offline-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-party-offline | 965 ms | 922 ms | 1.03 s | median | 122 |
| <a id="cpu-party-online-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-party-online | 9.95 ms | 9.7 ms | 10.6 ms | median | 122 |
| <a id="cpu-party-string-t7-n10-f6-batch32-key-standard-narrow"></a>cpu-party-string | 188 ms | 188 ms | 188 ms | median | 3 |
| <a id="in-bytes-batch-t7-n10-f6-batch32-key-standard-narrow"></a>in-bytes-batch | 57.1 MB | 57.1 MB | 57.1 MB | mean | 6 |
| <a id="in-bytes-keygen-t7-n10-f6-batch32-key-standard-narrow"></a>in-bytes-keygen | 5.56 MB | 5.56 MB | 5.56 MB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f6-batch32-key-standard-narrow"></a>in-bytes-later | 2.81 MB | 2.54 MB | 3.18 MB | mean | 122 |
| <a id="in-bytes-offline-t7-n10-f6-batch32-key-standard-narrow"></a>in-bytes-offline | 2.81 MB | 2.54 MB | 3.17 MB | mean | 122 |
| <a id="in-bytes-online-t7-n10-f6-batch32-key-standard-narrow"></a>in-bytes-online | 6.74 kB | 6.06 kB | 7.58 kB | mean | 122 |
| <a id="rounds-keygen-t7-n10-f6-batch32-key-standard-narrow"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t7-n10-f6-batch32-key-standard-narrow"></a>rounds-offline | 20 | 20 | 20 | mean | 6 |
| <a id="rounds-online-t7-n10-f6-batch32-key-standard-narrow"></a>rounds-online | 6.23 | 5.6 | 7 | mean | 122 |
| <a id="rounds-online-p90-t7-n10-f6-batch32-key-standard-narrow"></a>rounds-online-p90 | 11.6 | 4 | 24 | p90 | 122 |
| <a id="store-t7-n10-f6-batch32-key-standard-narrow"></a>store | 60.8 kB | 60.8 kB | 60.8 kB | mean | 3 |
| <a id="store-pool-t7-n10-f6-batch32-key-standard-narrow"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t7-n10-f6-batch32-key-standard-narrow"></a>table-bytes | 112 MB | 112 MB | 112 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-batch32-key-standard-narrow"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-batch32-key-standard-narrow"></a>verify-time | 190 µs | 189 µs | 190 µs | median | 992 |
| <a id="void-t7-n10-f6-batch32-key-standard-narrow"></a>void | 0.0104 | 0 | 0.0156 | mean | 192 |
| <a id="wall-t7-n10-f6-batch32-key-standard-narrow"></a>wall | 1.08 s | 1.03 s | 1.15 s | median | 122 |
| <a id="wall-first-t7-n10-f6-batch32-key-standard-narrow"></a>wall-first | 21.9 s | 21.7 s | 21.9 s | median | 3 |
| <a id="wall-keygen-t7-n10-f6-batch32-key-standard-narrow"></a>wall-keygen | 1.98 s | 1.97 s | 1.99 s | median | 3 |
| <a id="wall-offline-t7-n10-f6-batch32-key-standard-narrow"></a>wall-offline | 1.06 s | 1.02 s | 1.14 s | median | 122 |
| <a id="wall-online-t7-n10-f6-batch32-key-standard-narrow"></a>wall-online | 14.8 ms | 14.8 ms | 15.8 ms | median | 122 |
| <a id="wall-online-p90-t7-n10-f6-batch32-key-standard-narrow"></a>wall-online-p90 | 28.4 ms | 9.61 ms | 59.6 ms | p90 | 122 |

<a id="t7-n10-f6-batch4-key-lopsided"></a>

## t = 7, n = 10, f = 6, batch = 4, key = lopsided

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-batch4-key-lopsided"></a>accept | 0.833 | 0.75 | 1 | mean | 12 |
| <a id="bytes-batch-t7-n10-f6-batch4-key-lopsided"></a>bytes-batch | 11.2 MB | 11.2 MB | 11.2 MB | mean | 3 |
| <a id="bytes-first-t7-n10-f6-batch4-key-lopsided"></a>bytes-first | 11.2 MB | 11.2 MB | 11.2 MB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f6-batch4-key-lopsided"></a>bytes-keygen | 5.25 MB | 5.25 MB | 5.25 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f6-batch4-key-lopsided"></a>bytes-later | 3.38 MB | 2.81 MB | 3.75 MB | mean | 10 |
| <a id="bytes-offline-t7-n10-f6-batch4-key-lopsided"></a>bytes-offline | 3.36 MB | 2.8 MB | 3.74 MB | mean | 10 |
| <a id="bytes-online-t7-n10-f6-batch4-key-lopsided"></a>bytes-online | 13.5 kB | 11.3 kB | 15 kB | mean | 10 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-batch4-key-lopsided"></a>coordinator-bytes-keygen | 55.5 MB | 55.5 MB | 55.5 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f6-batch4-key-lopsided"></a>coordinator-bytes-later | 22.3 MB | 18.6 MB | 24.8 MB | mean | 10 |
| <a id="coordinator-bytes-offline-t7-n10-f6-batch4-key-lopsided"></a>coordinator-bytes-offline | 22.3 MB | 18.6 MB | 24.7 MB | mean | 10 |
| <a id="coordinator-bytes-online-t7-n10-f6-batch4-key-lopsided"></a>coordinator-bytes-online | 36.4 kB | 30.3 kB | 40.4 kB | mean | 10 |
| <a id="cpu-coordinator-t7-n10-f6-batch4-key-lopsided"></a>cpu-coordinator | 95.6 ms | 85.7 ms | 95.6 ms | median | 10 |
| <a id="cpu-coordinator-batch-t7-n10-f6-batch4-key-lopsided"></a>cpu-coordinator-batch | 275 ms | 274 ms | 282 ms | median | 3 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-batch4-key-lopsided"></a>cpu-coordinator-keygen | 170 ms | 167 ms | 173 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f6-batch4-key-lopsided"></a>cpu-coordinator-offline | 91.4 ms | 82 ms | 91.4 ms | median | 10 |
| <a id="cpu-coordinator-online-t7-n10-f6-batch4-key-lopsided"></a>cpu-coordinator-online | 4.19 ms | 3.68 ms | 4.19 ms | median | 10 |
| <a id="cpu-party-t7-n10-f6-batch4-key-lopsided"></a>cpu-party | 1.26 s | 1.11 s | 1.27 s | median | 10 |
| <a id="cpu-party-batch-t7-n10-f6-batch4-key-lopsided"></a>cpu-party-batch | 3.71 s | 3.71 s | 3.73 s | median | 3 |
| <a id="cpu-party-keygen-t7-n10-f6-batch4-key-lopsided"></a>cpu-party-keygen | 1.84 s | 1.83 s | 1.9 s | median | 3 |
| <a id="cpu-party-mean-t7-n10-f6-batch4-key-lopsided"></a>cpu-party-mean | 1.24 s | 1.09 s | 1.25 s | median | 10 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-batch4-key-lopsided"></a>cpu-party-mean-keygen | 1.79 s | 1.79 s | 1.8 s | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f6-batch4-key-lopsided"></a>cpu-party-mean-offline | 1.24 s | 1.08 s | 1.24 s | median | 10 |
| <a id="cpu-party-mean-online-t7-n10-f6-batch4-key-lopsided"></a>cpu-party-mean-online | 8.51 ms | 7.43 ms | 8.53 ms | median | 10 |
| <a id="cpu-party-offline-t7-n10-f6-batch4-key-lopsided"></a>cpu-party-offline | 1.26 s | 1.1 s | 1.26 s | median | 10 |
| <a id="cpu-party-online-t7-n10-f6-batch4-key-lopsided"></a>cpu-party-online | 8.57 ms | 7.48 ms | 8.59 ms | median | 10 |
| <a id="cpu-party-string-t7-n10-f6-batch4-key-lopsided"></a>cpu-party-string | 55.7 ms | 55.6 ms | 56.3 ms | median | 3 |
| <a id="in-bytes-batch-t7-n10-f6-batch4-key-lopsided"></a>in-bytes-batch | 10.7 MB | 10.7 MB | 10.7 MB | mean | 3 |
| <a id="in-bytes-keygen-t7-n10-f6-batch4-key-lopsided"></a>in-bytes-keygen | 5.59 MB | 5.59 MB | 5.59 MB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f6-batch4-key-lopsided"></a>in-bytes-later | 3.22 MB | 2.68 MB | 3.57 MB | mean | 10 |
| <a id="in-bytes-offline-t7-n10-f6-batch4-key-lopsided"></a>in-bytes-offline | 3.21 MB | 2.67 MB | 3.57 MB | mean | 10 |
| <a id="in-bytes-online-t7-n10-f6-batch4-key-lopsided"></a>in-bytes-online | 5.2 kB | 4.33 kB | 5.77 kB | mean | 10 |
| <a id="rounds-keygen-t7-n10-f6-batch4-key-lopsided"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t7-n10-f6-batch4-key-lopsided"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t7-n10-f6-batch4-key-lopsided"></a>rounds-online | 4.8 | 4 | 5.33 | mean | 10 |
| <a id="store-t7-n10-f6-batch4-key-lopsided"></a>store | 60.8 kB | 60.8 kB | 60.8 kB | mean | 3 |
| <a id="store-pool-t7-n10-f6-batch4-key-lopsided"></a>store-pool | 627 kB | 627 kB | 627 kB | mean | 1 |
| <a id="table-bytes-t7-n10-f6-batch4-key-lopsided"></a>table-bytes | 36.6 MB | 36.6 MB | 36.6 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-batch4-key-lopsided"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-batch4-key-lopsided"></a>verify-time | 190 µs | 189 µs | 190 µs | median | 992 |
| <a id="void-t7-n10-f6-batch4-key-lopsided"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t7-n10-f6-batch4-key-lopsided"></a>wall | 1.37 s | 1.2 s | 1.37 s | median | 10 |
| <a id="wall-first-t7-n10-f6-batch4-key-lopsided"></a>wall-first | 4.09 s | 4.08 s | 4.1 s | median | 3 |
| <a id="wall-keygen-t7-n10-f6-batch4-key-lopsided"></a>wall-keygen | 2.04 s | 2.03 s | 2.11 s | median | 3 |
| <a id="wall-offline-t7-n10-f6-batch4-key-lopsided"></a>wall-offline | 1.35 s | 1.19 s | 1.36 s | median | 10 |
| <a id="wall-online-t7-n10-f6-batch4-key-lopsided"></a>wall-online | 12.8 ms | 11.2 ms | 12.9 ms | median | 10 |

<a id="t7-n10-f6-batch4-key-standard-products-carries"></a>

## t = 7, n = 10, f = 6, batch = 4, key = standard, products = carries

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-batch4-key-standard-products-carries"></a>accept | 0.333 | 0.25 | 0.5 | mean | 12 |
| <a id="bytes-batch-t7-n10-f6-batch4-key-standard-products-carries"></a>bytes-batch | 9.88 MB | 9.88 MB | 9.88 MB | mean | 3 |
| <a id="bytes-first-t7-n10-f6-batch4-key-standard-products-carries"></a>bytes-first | 9.9 MB | 9.9 MB | 9.91 MB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f6-batch4-key-standard-products-carries"></a>bytes-keygen | 4.47 MB | 4.47 MB | 4.47 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f6-batch4-key-standard-products-carries"></a>bytes-later | 7.44 MB | 4.96 MB | 9.92 MB | mean | 4 |
| <a id="bytes-offline-t7-n10-f6-batch4-key-standard-products-carries"></a>bytes-offline | 7.41 MB | 4.94 MB | 9.88 MB | mean | 4 |
| <a id="bytes-online-t7-n10-f6-batch4-key-standard-products-carries"></a>bytes-online | 33.9 kB | 22.6 kB | 45.1 kB | mean | 4 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-batch4-key-standard-products-carries"></a>coordinator-bytes-keygen | 54.8 MB | 54.8 MB | 54.8 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f6-batch4-key-standard-products-carries"></a>coordinator-bytes-later | 54.9 MB | 36.6 MB | 73.1 MB | mean | 4 |
| <a id="coordinator-bytes-offline-t7-n10-f6-batch4-key-standard-products-carries"></a>coordinator-bytes-offline | 54.8 MB | 36.5 MB | 73 MB | mean | 4 |
| <a id="coordinator-bytes-online-t7-n10-f6-batch4-key-standard-products-carries"></a>coordinator-bytes-online | 90.9 kB | 60.6 kB | 121 kB | mean | 4 |
| <a id="cpu-coordinator-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-coordinator | 309 ms | 234 ms | 319 ms | median | 4 |
| <a id="cpu-coordinator-batch-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-coordinator-batch | 304 ms | 301 ms | 310 ms | median | 3 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-coordinator-keygen | 176 ms | 174 ms | 176 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-coordinator-offline | 297 ms | 225 ms | 307 ms | median | 4 |
| <a id="cpu-coordinator-online-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-coordinator-online | 12.1 ms | 9.12 ms | 12.1 ms | median | 4 |
| <a id="cpu-party-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-party | 3.99 s | 3.01 s | 4.03 s | median | 4 |
| <a id="cpu-party-batch-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-party-batch | 3.97 s | 3.94 s | 3.98 s | median | 3 |
| <a id="cpu-party-keygen-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-party-keygen | 1.95 s | 1.94 s | 1.95 s | median | 3 |
| <a id="cpu-party-mean-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-party-mean | 3.94 s | 2.95 s | 3.94 s | median | 4 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-party-mean-keygen | 1.89 s | 1.89 s | 1.9 s | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-party-mean-offline | 3.91 s | 2.93 s | 3.92 s | median | 4 |
| <a id="cpu-party-mean-online-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-party-mean-online | 25.6 ms | 19.2 ms | 26.1 ms | median | 4 |
| <a id="cpu-party-offline-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-party-offline | 3.96 s | 2.99 s | 4 s | median | 4 |
| <a id="cpu-party-online-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-party-online | 26 ms | 19.6 ms | 30.1 ms | median | 4 |
| <a id="cpu-party-string-t7-n10-f6-batch4-key-standard-products-carries"></a>cpu-party-string | 56.8 ms | 55.3 ms | 57.1 ms | median | 3 |
| <a id="in-bytes-batch-t7-n10-f6-batch4-key-standard-products-carries"></a>in-bytes-batch | 10.4 MB | 10.4 MB | 10.4 MB | mean | 3 |
| <a id="in-bytes-keygen-t7-n10-f6-batch4-key-standard-products-carries"></a>in-bytes-keygen | 5.48 MB | 5.48 MB | 5.48 MB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f6-batch4-key-standard-products-carries"></a>in-bytes-later | 7.84 MB | 5.23 MB | 10.5 MB | mean | 4 |
| <a id="in-bytes-offline-t7-n10-f6-batch4-key-standard-products-carries"></a>in-bytes-offline | 7.83 MB | 5.22 MB | 10.4 MB | mean | 4 |
| <a id="in-bytes-online-t7-n10-f6-batch4-key-standard-products-carries"></a>in-bytes-online | 13 kB | 8.66 kB | 17.3 kB | mean | 4 |
| <a id="rounds-keygen-t7-n10-f6-batch4-key-standard-products-carries"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t7-n10-f6-batch4-key-standard-products-carries"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t7-n10-f6-batch4-key-standard-products-carries"></a>rounds-online | 12 | 8 | 16 | mean | 4 |
| <a id="store-t7-n10-f6-batch4-key-standard-products-carries"></a>store | 60.8 kB | 60.8 kB | 60.8 kB | mean | 3 |
| <a id="store-pool-t7-n10-f6-batch4-key-standard-products-carries"></a>store-pool | 627 kB | 627 kB | 627 kB | mean | 1 |
| <a id="table-bytes-t7-n10-f6-batch4-key-standard-products-carries"></a>table-bytes | 36.6 MB | 36.6 MB | 36.6 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-batch4-key-standard-products-carries"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-batch4-key-standard-products-carries"></a>verify-time | 186 µs | 186 µs | 187 µs | median | 992 |
| <a id="void-t7-n10-f6-batch4-key-standard-products-carries"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t7-n10-f6-batch4-key-standard-products-carries"></a>wall | 4.34 s | 3.28 s | 4.39 s | median | 4 |
| <a id="wall-first-t7-n10-f6-batch4-key-standard-products-carries"></a>wall-first | 4.42 s | 4.37 s | 4.43 s | median | 3 |
| <a id="wall-keygen-t7-n10-f6-batch4-key-standard-products-carries"></a>wall-keygen | 2.16 s | 2.16 s | 2.16 s | median | 3 |
| <a id="wall-offline-t7-n10-f6-batch4-key-standard-products-carries"></a>wall-offline | 4.3 s | 3.25 s | 4.35 s | median | 4 |
| <a id="wall-online-t7-n10-f6-batch4-key-standard-products-carries"></a>wall-online | 38.8 ms | 29 ms | 42.7 ms | median | 4 |

<a id="t7-n10-f6-batch4-key-standard"></a>

## t = 7, n = 10, f = 6, batch = 4, key = standard

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-batch4-key-standard"></a>accept | 0.417 | 0.25 | 0.5 | mean | 12 |
| <a id="bytes-batch-t7-n10-f6-batch4-key-standard"></a>bytes-batch | 11.2 MB | 11.2 MB | 11.2 MB | mean | 3 |
| <a id="bytes-first-t7-n10-f6-batch4-key-standard"></a>bytes-first | 11.2 MB | 11.2 MB | 11.2 MB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f6-batch4-key-standard"></a>bytes-keygen | 5.21 MB | 5.21 MB | 5.21 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f6-batch4-key-standard"></a>bytes-later | 6.75 MB | 5.63 MB | 11.3 MB | mean | 5 |
| <a id="bytes-offline-t7-n10-f6-batch4-key-standard"></a>bytes-offline | 6.73 MB | 5.61 MB | 11.2 MB | mean | 5 |
| <a id="bytes-online-t7-n10-f6-batch4-key-standard"></a>bytes-online | 27.1 kB | 22.6 kB | 45.1 kB | mean | 5 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-batch4-key-standard"></a>coordinator-bytes-keygen | 55.4 MB | 55.4 MB | 55.4 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f6-batch4-key-standard"></a>coordinator-bytes-later | 44.6 MB | 37.2 MB | 74.4 MB | mean | 5 |
| <a id="coordinator-bytes-offline-t7-n10-f6-batch4-key-standard"></a>coordinator-bytes-offline | 44.5 MB | 37.1 MB | 74.2 MB | mean | 5 |
| <a id="coordinator-bytes-online-t7-n10-f6-batch4-key-standard"></a>coordinator-bytes-online | 72.7 kB | 60.6 kB | 121 kB | mean | 5 |
| <a id="cpu-coordinator-t7-n10-f6-batch4-key-standard"></a>cpu-coordinator | 152 ms | 148 ms | 224 ms | median | 5 |
| <a id="cpu-coordinator-batch-t7-n10-f6-batch4-key-standard"></a>cpu-coordinator-batch | 283 ms | 279 ms | 287 ms | median | 3 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-batch4-key-standard"></a>cpu-coordinator-keygen | 167 ms | 166 ms | 172 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f6-batch4-key-standard"></a>cpu-coordinator-offline | 146 ms | 142 ms | 214 ms | median | 5 |
| <a id="cpu-coordinator-online-t7-n10-f6-batch4-key-standard"></a>cpu-coordinator-online | 6.24 ms | 6.24 ms | 9.24 ms | median | 5 |
| <a id="cpu-party-t7-n10-f6-batch4-key-standard"></a>cpu-party | 1.96 s | 1.95 s | 2.97 s | median | 5 |
| <a id="cpu-party-batch-t7-n10-f6-batch4-key-standard"></a>cpu-party-batch | 3.84 s | 3.82 s | 3.86 s | median | 3 |
| <a id="cpu-party-keygen-t7-n10-f6-batch4-key-standard"></a>cpu-party-keygen | 1.87 s | 1.87 s | 1.91 s | median | 3 |
| <a id="cpu-party-mean-t7-n10-f6-batch4-key-standard"></a>cpu-party-mean | 1.94 s | 1.93 s | 2.89 s | median | 5 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-batch4-key-standard"></a>cpu-party-mean-keygen | 1.82 s | 1.82 s | 1.86 s | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f6-batch4-key-standard"></a>cpu-party-mean-offline | 1.92 s | 1.92 s | 2.87 s | median | 5 |
| <a id="cpu-party-mean-online-t7-n10-f6-batch4-key-standard"></a>cpu-party-mean-online | 13 ms | 12.9 ms | 19.7 ms | median | 5 |
| <a id="cpu-party-offline-t7-n10-f6-batch4-key-standard"></a>cpu-party-offline | 1.95 s | 1.94 s | 2.95 s | median | 5 |
| <a id="cpu-party-online-t7-n10-f6-batch4-key-standard"></a>cpu-party-online | 14.2 ms | 13.6 ms | 22.6 ms | median | 5 |
| <a id="cpu-party-string-t7-n10-f6-batch4-key-standard"></a>cpu-party-string | 55.7 ms | 55.7 ms | 58.5 ms | median | 3 |
| <a id="in-bytes-batch-t7-n10-f6-batch4-key-standard"></a>in-bytes-batch | 10.7 MB | 10.7 MB | 10.7 MB | mean | 3 |
| <a id="in-bytes-keygen-t7-n10-f6-batch4-key-standard"></a>in-bytes-keygen | 5.56 MB | 5.56 MB | 5.56 MB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f6-batch4-key-standard"></a>in-bytes-later | 6.43 MB | 5.36 MB | 10.7 MB | mean | 5 |
| <a id="in-bytes-offline-t7-n10-f6-batch4-key-standard"></a>in-bytes-offline | 6.42 MB | 5.35 MB | 10.7 MB | mean | 5 |
| <a id="in-bytes-online-t7-n10-f6-batch4-key-standard"></a>in-bytes-online | 10.4 kB | 8.66 kB | 17.3 kB | mean | 5 |
| <a id="rounds-keygen-t7-n10-f6-batch4-key-standard"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t7-n10-f6-batch4-key-standard"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t7-n10-f6-batch4-key-standard"></a>rounds-online | 9.6 | 8 | 16 | mean | 5 |
| <a id="store-t7-n10-f6-batch4-key-standard"></a>store | 60.8 kB | 60.8 kB | 60.8 kB | mean | 3 |
| <a id="store-pool-t7-n10-f6-batch4-key-standard"></a>store-pool | 627 kB | 627 kB | 627 kB | mean | 1 |
| <a id="table-bytes-t7-n10-f6-batch4-key-standard"></a>table-bytes | 36.6 MB | 36.6 MB | 36.6 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-batch4-key-standard"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-batch4-key-standard"></a>verify-time | 190 µs | 189 µs | 190 µs | median | 992 |
| <a id="void-t7-n10-f6-batch4-key-standard"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t7-n10-f6-batch4-key-standard"></a>wall | 2.14 s | 2.12 s | 3.21 s | median | 5 |
| <a id="wall-first-t7-n10-f6-batch4-key-standard"></a>wall-first | 4.26 s | 4.22 s | 4.26 s | median | 3 |
| <a id="wall-keygen-t7-n10-f6-batch4-key-standard"></a>wall-keygen | 2.08 s | 2.08 s | 2.12 s | median | 3 |
| <a id="wall-offline-t7-n10-f6-batch4-key-standard"></a>wall-offline | 2.12 s | 2.1 s | 3.18 s | median | 5 |
| <a id="wall-online-t7-n10-f6-batch4-key-standard"></a>wall-online | 20.6 ms | 20 ms | 32 ms | median | 5 |

<a id="t7-n10-f6-batch4-key-standard-narrow"></a>

## t = 7, n = 10, f = 6, batch = 4, key = standard-narrow

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-batch4-key-standard-narrow"></a>accept | 0.583 | 0.25 | 0.75 | mean | 12 |
| <a id="bytes-batch-t7-n10-f6-batch4-key-standard-narrow"></a>bytes-batch | 11.2 MB | 11.2 MB | 11.2 MB | mean | 3 |
| <a id="bytes-first-t7-n10-f6-batch4-key-standard-narrow"></a>bytes-first | 11.2 MB | 11.2 MB | 11.2 MB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f6-batch4-key-standard-narrow"></a>bytes-keygen | 5.21 MB | 5.21 MB | 5.21 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f6-batch4-key-standard-narrow"></a>bytes-later | 4.82 MB | 3.75 MB | 11.3 MB | mean | 7 |
| <a id="bytes-offline-t7-n10-f6-batch4-key-standard-narrow"></a>bytes-offline | 4.8 MB | 3.74 MB | 11.2 MB | mean | 7 |
| <a id="bytes-online-t7-n10-f6-batch4-key-standard-narrow"></a>bytes-online | 19.3 kB | 15 kB | 45.1 kB | mean | 7 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-batch4-key-standard-narrow"></a>coordinator-bytes-keygen | 55.4 MB | 55.4 MB | 55.4 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f6-batch4-key-standard-narrow"></a>coordinator-bytes-later | 31.9 MB | 24.8 MB | 74.4 MB | mean | 7 |
| <a id="coordinator-bytes-offline-t7-n10-f6-batch4-key-standard-narrow"></a>coordinator-bytes-offline | 31.8 MB | 24.7 MB | 74.2 MB | mean | 7 |
| <a id="coordinator-bytes-online-t7-n10-f6-batch4-key-standard-narrow"></a>coordinator-bytes-online | 52 kB | 40.4 kB | 121 kB | mean | 7 |
| <a id="cpu-coordinator-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-coordinator | 96.5 ms | 96.1 ms | 192 ms | median | 7 |
| <a id="cpu-coordinator-batch-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-coordinator-batch | 276 ms | 275 ms | 276 ms | median | 3 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-coordinator-keygen | 159 ms | 159 ms | 159 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-coordinator-offline | 92.3 ms | 91.9 ms | 184 ms | median | 7 |
| <a id="cpu-coordinator-online-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-coordinator-online | 4.18 ms | 4.17 ms | 8.08 ms | median | 7 |
| <a id="cpu-party-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-party | 1.27 s | 1.27 s | 2.54 s | median | 7 |
| <a id="cpu-party-batch-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-party-batch | 3.72 s | 3.72 s | 3.73 s | median | 3 |
| <a id="cpu-party-keygen-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-party-keygen | 1.79 s | 1.78 s | 1.8 s | median | 3 |
| <a id="cpu-party-mean-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-party-mean | 1.25 s | 1.25 s | 2.5 s | median | 7 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-party-mean-keygen | 1.75 s | 1.74 s | 1.76 s | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-party-mean-offline | 1.24 s | 1.24 s | 2.48 s | median | 7 |
| <a id="cpu-party-mean-online-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-party-mean-online | 8.5 ms | 8.49 ms | 17 ms | median | 7 |
| <a id="cpu-party-offline-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-party-offline | 1.26 s | 1.26 s | 2.52 s | median | 7 |
| <a id="cpu-party-online-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-party-online | 8.51 ms | 8.51 ms | 17 ms | median | 7 |
| <a id="cpu-party-string-t7-n10-f6-batch4-key-standard-narrow"></a>cpu-party-string | 55.8 ms | 55.8 ms | 56 ms | median | 3 |
| <a id="in-bytes-batch-t7-n10-f6-batch4-key-standard-narrow"></a>in-bytes-batch | 10.7 MB | 10.7 MB | 10.7 MB | mean | 3 |
| <a id="in-bytes-keygen-t7-n10-f6-batch4-key-standard-narrow"></a>in-bytes-keygen | 5.56 MB | 5.56 MB | 5.56 MB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f6-batch4-key-standard-narrow"></a>in-bytes-later | 4.59 MB | 3.57 MB | 10.7 MB | mean | 7 |
| <a id="in-bytes-offline-t7-n10-f6-batch4-key-standard-narrow"></a>in-bytes-offline | 4.59 MB | 3.57 MB | 10.7 MB | mean | 7 |
| <a id="in-bytes-online-t7-n10-f6-batch4-key-standard-narrow"></a>in-bytes-online | 7.42 kB | 5.77 kB | 17.3 kB | mean | 7 |
| <a id="rounds-keygen-t7-n10-f6-batch4-key-standard-narrow"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t7-n10-f6-batch4-key-standard-narrow"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t7-n10-f6-batch4-key-standard-narrow"></a>rounds-online | 6.86 | 5.33 | 16 | mean | 7 |
| <a id="store-t7-n10-f6-batch4-key-standard-narrow"></a>store | 60.8 kB | 60.8 kB | 60.8 kB | mean | 3 |
| <a id="store-pool-t7-n10-f6-batch4-key-standard-narrow"></a>store-pool | 627 kB | 627 kB | 627 kB | mean | 1 |
| <a id="table-bytes-t7-n10-f6-batch4-key-standard-narrow"></a>table-bytes | 36.6 MB | 36.6 MB | 36.6 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-batch4-key-standard-narrow"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-batch4-key-standard-narrow"></a>verify-time | 190 µs | 189 µs | 190 µs | median | 992 |
| <a id="void-t7-n10-f6-batch4-key-standard-narrow"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t7-n10-f6-batch4-key-standard-narrow"></a>wall | 1.38 s | 1.38 s | 2.75 s | median | 7 |
| <a id="wall-first-t7-n10-f6-batch4-key-standard-narrow"></a>wall-first | 4.1 s | 4.1 s | 4.11 s | median | 3 |
| <a id="wall-keygen-t7-n10-f6-batch4-key-standard-narrow"></a>wall-keygen | 1.98 s | 1.96 s | 1.99 s | median | 3 |
| <a id="wall-offline-t7-n10-f6-batch4-key-standard-narrow"></a>wall-offline | 1.37 s | 1.36 s | 2.73 s | median | 7 |
| <a id="wall-online-t7-n10-f6-batch4-key-standard-narrow"></a>wall-online | 12.8 ms | 12.8 ms | 25.3 ms | median | 7 |

<a id="t17-n25-f16-batch32-key-lopsided"></a>

## t = 17, n = 25, f = 16, batch = 32, key = lopsided

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-batch32-key-lopsided"></a>accept | 0.615 | 0.562 | 0.656 | mean | 192 |
| <a id="bytes-batch-t17-n25-f16-batch32-key-lopsided"></a>bytes-batch | 61.8 MB | 61.8 MB | 61.8 MB | mean | 6 |
| <a id="bytes-first-t17-n25-f16-batch32-key-lopsided"></a>bytes-first | 61.8 MB | 61.8 MB | 61.9 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f16-batch32-key-lopsided"></a>bytes-keygen | 7.79 MB | 5.84 MB | 11.7 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-batch32-key-lopsided"></a>bytes-later | 3.16 MB | 2.96 MB | 3.45 MB | mean | 118 |
| <a id="bytes-offline-t17-n25-f16-batch32-key-lopsided"></a>bytes-offline | 3.14 MB | 2.94 MB | 3.43 MB | mean | 118 |
| <a id="bytes-online-t17-n25-f16-batch32-key-lopsided"></a>bytes-online | 18.1 kB | 17.2 kB | 19.1 kB | mean | 118 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-batch32-key-lopsided"></a>coordinator-bytes-keygen | 261 MB | 196 MB | 392 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-batch32-key-lopsided"></a>coordinator-bytes-later | 50 MB | 46.8 MB | 54.6 MB | mean | 118 |
| <a id="coordinator-bytes-offline-t17-n25-f16-batch32-key-lopsided"></a>coordinator-bytes-offline | 49.9 MB | 46.7 MB | 54.5 MB | mean | 118 |
| <a id="coordinator-bytes-online-t17-n25-f16-batch32-key-lopsided"></a>coordinator-bytes-online | 118 kB | 112 kB | 125 kB | mean | 118 |
| <a id="cpu-coordinator-t17-n25-f16-batch32-key-lopsided"></a>cpu-coordinator | 154 ms | 151 ms | 163 ms | median | 118 |
| <a id="cpu-coordinator-batch-t17-n25-f16-batch32-key-lopsided"></a>cpu-coordinator-batch | 2.99 s | 2.98 s | 2.99 s | median | 6 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-batch32-key-lopsided"></a>cpu-coordinator-keygen | 401 ms | 379 ms | 578 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f16-batch32-key-lopsided"></a>cpu-coordinator-offline | 148 ms | 145 ms | 157 ms | median | 118 |
| <a id="cpu-coordinator-online-t17-n25-f16-batch32-key-lopsided"></a>cpu-coordinator-online | 5.32 ms | 5.2 ms | 5.46 ms | median | 118 |
| <a id="cpu-party-t17-n25-f16-batch32-key-lopsided"></a>cpu-party | 1.03 s | 1 s | 1.08 s | median | 118 |
| <a id="cpu-party-batch-t17-n25-f16-batch32-key-lopsided"></a>cpu-party-batch | 20.1 s | 20.1 s | 20.2 s | median | 6 |
| <a id="cpu-party-keygen-t17-n25-f16-batch32-key-lopsided"></a>cpu-party-keygen | 2.34 s | 2.3 s | 3.33 s | median | 3 |
| <a id="cpu-party-mean-t17-n25-f16-batch32-key-lopsided"></a>cpu-party-mean | 1.01 s | 989 ms | 1.07 s | median | 118 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-batch32-key-lopsided"></a>cpu-party-mean-keygen | 2.27 s | 2.24 s | 3.27 s | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f16-batch32-key-lopsided"></a>cpu-party-mean-offline | 1 s | 978 ms | 1.06 s | median | 118 |
| <a id="cpu-party-mean-online-t17-n25-f16-batch32-key-lopsided"></a>cpu-party-mean-online | 10.7 ms | 10.5 ms | 11 ms | median | 118 |
| <a id="cpu-party-offline-t17-n25-f16-batch32-key-lopsided"></a>cpu-party-offline | 1.02 s | 991 ms | 1.07 s | median | 118 |
| <a id="cpu-party-online-t17-n25-f16-batch32-key-lopsided"></a>cpu-party-online | 11.3 ms | 11 ms | 11.6 ms | median | 118 |
| <a id="cpu-party-string-t17-n25-f16-batch32-key-lopsided"></a>cpu-party-string | 243 ms | 236 ms | 244 ms | median | 3 |
| <a id="in-bytes-batch-t17-n25-f16-batch32-key-lopsided"></a>in-bytes-batch | 57.8 MB | 57.8 MB | 57.8 MB | mean | 6 |
| <a id="in-bytes-keygen-t17-n25-f16-batch32-key-lopsided"></a>in-bytes-keygen | 10.5 MB | 7.89 MB | 15.8 MB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f16-batch32-key-lopsided"></a>in-bytes-later | 2.95 MB | 2.76 MB | 3.22 MB | mean | 118 |
| <a id="in-bytes-offline-t17-n25-f16-batch32-key-lopsided"></a>in-bytes-offline | 2.94 MB | 2.75 MB | 3.21 MB | mean | 118 |
| <a id="in-bytes-online-t17-n25-f16-batch32-key-lopsided"></a>in-bytes-online | 6.94 kB | 6.6 kB | 7.34 kB | mean | 118 |
| <a id="rounds-keygen-t17-n25-f16-batch32-key-lopsided"></a>rounds-keygen | 41 | 31 | 61 | mean | 3 |
| <a id="rounds-offline-t17-n25-f16-batch32-key-lopsided"></a>rounds-offline | 20 | 20 | 20 | mean | 6 |
| <a id="rounds-online-t17-n25-f16-batch32-key-lopsided"></a>rounds-online | 6.41 | 6.1 | 6.78 | mean | 118 |
| <a id="rounds-online-p90-t17-n25-f16-batch32-key-lopsided"></a>rounds-online-p90 | 12 | 4 | 24 | p90 | 118 |
| <a id="store-t17-n25-f16-batch32-key-lopsided"></a>store | 84.8 kB | 84.8 kB | 84.8 kB | mean | 3 |
| <a id="store-pool-t17-n25-f16-batch32-key-lopsided"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t17-n25-f16-batch32-key-lopsided"></a>table-bytes | 143 MB | 143 MB | 143 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-batch32-key-lopsided"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-batch32-key-lopsided"></a>verify-time | 189 µs | 189 µs | 190 µs | median | 992 |
| <a id="void-t17-n25-f16-batch32-key-lopsided"></a>void | 0.0156 | 0 | 0.0469 | mean | 192 |
| <a id="wall-t17-n25-f16-batch32-key-lopsided"></a>wall | 1.22 s | 1.18 s | 1.28 s | median | 118 |
| <a id="wall-first-t17-n25-f16-batch32-key-lopsided"></a>wall-first | 24 s | 24 s | 24.3 s | median | 3 |
| <a id="wall-keygen-t17-n25-f16-batch32-key-lopsided"></a>wall-keygen | 2.83 s | 2.76 s | 3.99 s | median | 3 |
| <a id="wall-offline-t17-n25-f16-batch32-key-lopsided"></a>wall-offline | 1.2 s | 1.17 s | 1.26 s | median | 118 |
| <a id="wall-online-t17-n25-f16-batch32-key-lopsided"></a>wall-online | 17 ms | 16.6 ms | 17.7 ms | median | 118 |
| <a id="wall-online-p90-t17-n25-f16-batch32-key-lopsided"></a>wall-online-p90 | 30.3 ms | 10.3 ms | 60.5 ms | p90 | 118 |

<a id="t17-n25-f16-batch32-key-standard-products-carries"></a>

## t = 17, n = 25, f = 16, batch = 32, key = standard, products = carries

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-batch32-key-standard-products-carries"></a>accept | 0.568 | 0.531 | 0.609 | mean | 192 |
| <a id="bytes-batch-t17-n25-f16-batch32-key-standard-products-carries"></a>bytes-batch | 57 MB | 57 MB | 57 MB | mean | 6 |
| <a id="bytes-first-t17-n25-f16-batch32-key-standard-products-carries"></a>bytes-first | 57.1 MB | 57 MB | 57.1 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f16-batch32-key-standard-products-carries"></a>bytes-keygen | 5.07 MB | 5.07 MB | 5.07 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-batch32-key-standard-products-carries"></a>bytes-later | 3.16 MB | 2.94 MB | 3.38 MB | mean | 109 |
| <a id="bytes-offline-t17-n25-f16-batch32-key-standard-products-carries"></a>bytes-offline | 3.14 MB | 2.92 MB | 3.35 MB | mean | 109 |
| <a id="bytes-online-t17-n25-f16-batch32-key-standard-products-carries"></a>bytes-online | 19.8 kB | 18.5 kB | 21.2 kB | mean | 109 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-batch32-key-standard-products-carries"></a>coordinator-bytes-keygen | 195 MB | 195 MB | 195 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-batch32-key-standard-products-carries"></a>coordinator-bytes-later | 53.9 MB | 50.2 MB | 57.6 MB | mean | 109 |
| <a id="coordinator-bytes-offline-t17-n25-f16-batch32-key-standard-products-carries"></a>coordinator-bytes-offline | 53.8 MB | 50.1 MB | 57.5 MB | mean | 109 |
| <a id="coordinator-bytes-online-t17-n25-f16-batch32-key-standard-products-carries"></a>coordinator-bytes-online | 129 kB | 121 kB | 139 kB | mean | 109 |
| <a id="cpu-coordinator-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-coordinator | 207 ms | 194 ms | 210 ms | median | 109 |
| <a id="cpu-coordinator-batch-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-coordinator-batch | 3.46 s | 3.45 s | 3.49 s | median | 6 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-coordinator-keygen | 363 ms | 363 ms | 385 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-coordinator-offline | 195 ms | 186 ms | 199 ms | median | 109 |
| <a id="cpu-coordinator-online-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-coordinator-online | 10.5 ms | 7.96 ms | 11 ms | median | 109 |
| <a id="cpu-party-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-party | 1.18 s | 1.13 s | 1.21 s | median | 109 |
| <a id="cpu-party-batch-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-party-batch | 20.8 s | 20.8 s | 20.8 s | median | 6 |
| <a id="cpu-party-keygen-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-party-keygen | 2.26 s | 2.25 s | 2.29 s | median | 3 |
| <a id="cpu-party-mean-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-party-mean | 1.16 s | 1.11 s | 1.19 s | median | 109 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-party-mean-keygen | 2.21 s | 2.2 s | 2.23 s | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-party-mean-offline | 1.15 s | 1.1 s | 1.18 s | median | 109 |
| <a id="cpu-party-mean-online-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-party-mean-online | 11.7 ms | 11.4 ms | 12.2 ms | median | 109 |
| <a id="cpu-party-offline-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-party-offline | 1.16 s | 1.12 s | 1.2 s | median | 109 |
| <a id="cpu-party-online-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-party-online | 12.7 ms | 12.3 ms | 13 ms | median | 109 |
| <a id="cpu-party-string-t17-n25-f16-batch32-key-standard-products-carries"></a>cpu-party-string | 222 ms | 222 ms | 228 ms | median | 3 |
| <a id="in-bytes-batch-t17-n25-f16-batch32-key-standard-products-carries"></a>in-bytes-batch | 57.5 MB | 57.5 MB | 57.5 MB | mean | 6 |
| <a id="in-bytes-keygen-t17-n25-f16-batch32-key-standard-products-carries"></a>in-bytes-keygen | 7.8 MB | 7.8 MB | 7.8 MB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f16-batch32-key-standard-products-carries"></a>in-bytes-later | 3.17 MB | 2.95 MB | 3.39 MB | mean | 109 |
| <a id="in-bytes-offline-t17-n25-f16-batch32-key-standard-products-carries"></a>in-bytes-offline | 3.16 MB | 2.95 MB | 3.38 MB | mean | 109 |
| <a id="in-bytes-online-t17-n25-f16-batch32-key-standard-products-carries"></a>in-bytes-online | 7.59 kB | 7.11 kB | 8.15 kB | mean | 109 |
| <a id="rounds-keygen-t17-n25-f16-batch32-key-standard-products-carries"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t17-n25-f16-batch32-key-standard-products-carries"></a>rounds-offline | 20 | 20 | 20 | mean | 6 |
| <a id="rounds-online-t17-n25-f16-batch32-key-standard-products-carries"></a>rounds-online | 7.01 | 6.56 | 7.53 | mean | 109 |
| <a id="rounds-online-p90-t17-n25-f16-batch32-key-standard-products-carries"></a>rounds-online-p90 | 12 | 4 | 32 | p90 | 109 |
| <a id="store-t17-n25-f16-batch32-key-standard-products-carries"></a>store | 84.8 kB | 84.8 kB | 84.8 kB | mean | 3 |
| <a id="store-pool-t17-n25-f16-batch32-key-standard-products-carries"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t17-n25-f16-batch32-key-standard-products-carries"></a>table-bytes | 143 MB | 143 MB | 143 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-batch32-key-standard-products-carries"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-batch32-key-standard-products-carries"></a>verify-time | 187 µs | 186 µs | 187 µs | median | 992 |
| <a id="void-t17-n25-f16-batch32-key-standard-products-carries"></a>void | 0.00521 | 0 | 0.0156 | mean | 192 |
| <a id="wall-t17-n25-f16-batch32-key-standard-products-carries"></a>wall | 1.41 s | 1.35 s | 1.45 s | median | 109 |
| <a id="wall-first-t17-n25-f16-batch32-key-standard-products-carries"></a>wall-first | 25 s | 25 s | 25 s | median | 3 |
| <a id="wall-keygen-t17-n25-f16-batch32-key-standard-products-carries"></a>wall-keygen | 2.7 s | 2.67 s | 2.75 s | median | 3 |
| <a id="wall-offline-t17-n25-f16-batch32-key-standard-products-carries"></a>wall-offline | 1.38 s | 1.33 s | 1.42 s | median | 109 |
| <a id="wall-online-t17-n25-f16-batch32-key-standard-products-carries"></a>wall-online | 24.5 ms | 21.5 ms | 25 ms | median | 109 |
| <a id="wall-online-p90-t17-n25-f16-batch32-key-standard-products-carries"></a>wall-online-p90 | 34.2 ms | 10.8 ms | 216 ms | p90 | 109 |

<a id="t17-n25-f16-batch32-key-standard"></a>

## t = 17, n = 25, f = 16, batch = 32, key = standard

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-batch32-key-standard"></a>accept | 0.562 | 0.531 | 0.594 | mean | 192 |
| <a id="bytes-batch-t17-n25-f16-batch32-key-standard"></a>bytes-batch | 61.8 MB | 61.8 MB | 61.8 MB | mean | 6 |
| <a id="bytes-first-t17-n25-f16-batch32-key-standard"></a>bytes-first | 61.8 MB | 61.8 MB | 61.8 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f16-batch32-key-standard"></a>bytes-keygen | 5.8 MB | 5.8 MB | 5.8 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-batch32-key-standard"></a>bytes-later | 3.45 MB | 3.27 MB | 3.66 MB | mean | 108 |
| <a id="bytes-offline-t17-n25-f16-batch32-key-standard"></a>bytes-offline | 3.43 MB | 3.25 MB | 3.64 MB | mean | 108 |
| <a id="bytes-online-t17-n25-f16-batch32-key-standard"></a>bytes-online | 19.9 kB | 19 kB | 20.6 kB | mean | 108 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-batch32-key-standard"></a>coordinator-bytes-keygen | 196 MB | 196 MB | 196 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-batch32-key-standard"></a>coordinator-bytes-later | 54.7 MB | 51.8 MB | 57.9 MB | mean | 108 |
| <a id="coordinator-bytes-offline-t17-n25-f16-batch32-key-standard"></a>coordinator-bytes-offline | 54.5 MB | 51.7 MB | 57.7 MB | mean | 108 |
| <a id="coordinator-bytes-online-t17-n25-f16-batch32-key-standard"></a>coordinator-bytes-online | 129 kB | 124 kB | 134 kB | mean | 108 |
| <a id="cpu-coordinator-t17-n25-f16-batch32-key-standard"></a>cpu-coordinator | 176 ms | 171 ms | 182 ms | median | 108 |
| <a id="cpu-coordinator-batch-t17-n25-f16-batch32-key-standard"></a>cpu-coordinator-batch | 3.04 s | 3.03 s | 3.06 s | median | 6 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-batch32-key-standard"></a>cpu-coordinator-keygen | 365 ms | 356 ms | 391 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f16-batch32-key-standard"></a>cpu-coordinator-offline | 168 ms | 164 ms | 174 ms | median | 108 |
| <a id="cpu-coordinator-online-t17-n25-f16-batch32-key-standard"></a>cpu-coordinator-online | 6.4 ms | 5.99 ms | 7.09 ms | median | 108 |
| <a id="cpu-party-t17-n25-f16-batch32-key-standard"></a>cpu-party | 1.14 s | 1.12 s | 1.18 s | median | 108 |
| <a id="cpu-party-batch-t17-n25-f16-batch32-key-standard"></a>cpu-party-batch | 20.4 s | 20.3 s | 20.6 s | median | 6 |
| <a id="cpu-party-keygen-t17-n25-f16-batch32-key-standard"></a>cpu-party-keygen | 2.27 s | 2.26 s | 2.29 s | median | 3 |
| <a id="cpu-party-mean-t17-n25-f16-batch32-key-standard"></a>cpu-party-mean | 1.13 s | 1.11 s | 1.17 s | median | 108 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-batch32-key-standard"></a>cpu-party-mean-keygen | 2.22 s | 2.2 s | 2.23 s | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f16-batch32-key-standard"></a>cpu-party-mean-offline | 1.12 s | 1.1 s | 1.15 s | median | 108 |
| <a id="cpu-party-mean-online-t17-n25-f16-batch32-key-standard"></a>cpu-party-mean-online | 11.9 ms | 11.6 ms | 12 ms | median | 108 |
| <a id="cpu-party-offline-t17-n25-f16-batch32-key-standard"></a>cpu-party-offline | 1.13 s | 1.11 s | 1.17 s | median | 108 |
| <a id="cpu-party-online-t17-n25-f16-batch32-key-standard"></a>cpu-party-online | 12.6 ms | 12.3 ms | 12.7 ms | median | 108 |
| <a id="cpu-party-string-t17-n25-f16-batch32-key-standard"></a>cpu-party-string | 235 ms | 234 ms | 249 ms | median | 3 |
| <a id="in-bytes-batch-t17-n25-f16-batch32-key-standard"></a>in-bytes-batch | 57.8 MB | 57.8 MB | 57.8 MB | mean | 6 |
| <a id="in-bytes-keygen-t17-n25-f16-batch32-key-standard"></a>in-bytes-keygen | 7.88 MB | 7.88 MB | 7.88 MB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f16-batch32-key-standard"></a>in-bytes-later | 3.22 MB | 3.05 MB | 3.41 MB | mean | 108 |
| <a id="in-bytes-offline-t17-n25-f16-batch32-key-standard"></a>in-bytes-offline | 3.21 MB | 3.04 MB | 3.4 MB | mean | 108 |
| <a id="in-bytes-online-t17-n25-f16-batch32-key-standard"></a>in-bytes-online | 7.62 kB | 7.29 kB | 7.9 kB | mean | 108 |
| <a id="rounds-keygen-t17-n25-f16-batch32-key-standard"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t17-n25-f16-batch32-key-standard"></a>rounds-offline | 20 | 20 | 20 | mean | 6 |
| <a id="rounds-online-t17-n25-f16-batch32-key-standard"></a>rounds-online | 7.04 | 6.74 | 7.29 | mean | 108 |
| <a id="rounds-online-p90-t17-n25-f16-batch32-key-standard"></a>rounds-online-p90 | 12 | 4 | 20 | p90 | 108 |
| <a id="store-t17-n25-f16-batch32-key-standard"></a>store | 84.8 kB | 84.8 kB | 84.8 kB | mean | 3 |
| <a id="store-pool-t17-n25-f16-batch32-key-standard"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t17-n25-f16-batch32-key-standard"></a>table-bytes | 143 MB | 143 MB | 143 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-batch32-key-standard"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-batch32-key-standard"></a>verify-time | 188 µs | 188 µs | 188 µs | median | 992 |
| <a id="void-t17-n25-f16-batch32-key-standard"></a>void | 0.0104 | 0 | 0.0312 | mean | 192 |
| <a id="wall-t17-n25-f16-batch32-key-standard"></a>wall | 1.34 s | 1.32 s | 1.39 s | median | 108 |
| <a id="wall-first-t17-n25-f16-batch32-key-standard"></a>wall-first | 24 s | 23.9 s | 24.3 s | median | 3 |
| <a id="wall-keygen-t17-n25-f16-batch32-key-standard"></a>wall-keygen | 2.7 s | 2.68 s | 2.74 s | median | 3 |
| <a id="wall-offline-t17-n25-f16-batch32-key-standard"></a>wall-offline | 1.32 s | 1.3 s | 1.37 s | median | 108 |
| <a id="wall-online-t17-n25-f16-batch32-key-standard"></a>wall-online | 19.7 ms | 19.2 ms | 20.5 ms | median | 108 |
| <a id="wall-online-p90-t17-n25-f16-batch32-key-standard"></a>wall-online-p90 | 31 ms | 15.5 ms | 99.8 ms | p90 | 108 |

<a id="t17-n25-f16-batch32-key-standard-narrow"></a>

## t = 17, n = 25, f = 16, batch = 32, key = standard-narrow

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-batch32-key-standard-narrow"></a>accept | 0.523 | 0.51 | 0.531 | mean | 256 |
| <a id="bytes-batch-t17-n25-f16-batch32-key-standard-narrow"></a>bytes-batch | 61.8 MB | 61.8 MB | 61.8 MB | mean | 8 |
| <a id="bytes-first-t17-n25-f16-batch32-key-standard-narrow"></a>bytes-first | 61.8 MB | 61.8 MB | 61.9 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f16-batch32-key-standard-narrow"></a>bytes-keygen | 5.8 MB | 5.8 MB | 5.8 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-batch32-key-standard-narrow"></a>bytes-later | 3.71 MB | 3.66 MB | 3.81 MB | mean | 134 |
| <a id="bytes-offline-t17-n25-f16-batch32-key-standard-narrow"></a>bytes-offline | 3.69 MB | 3.64 MB | 3.78 MB | mean | 134 |
| <a id="bytes-online-t17-n25-f16-batch32-key-standard-narrow"></a>bytes-online | 21.4 kB | 20.9 kB | 21.9 kB | mean | 134 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-batch32-key-standard-narrow"></a>coordinator-bytes-keygen | 196 MB | 196 MB | 196 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-batch32-key-standard-narrow"></a>coordinator-bytes-later | 58.7 MB | 57.9 MB | 60.2 MB | mean | 134 |
| <a id="coordinator-bytes-offline-t17-n25-f16-batch32-key-standard-narrow"></a>coordinator-bytes-offline | 58.6 MB | 57.7 MB | 60.1 MB | mean | 134 |
| <a id="coordinator-bytes-online-t17-n25-f16-batch32-key-standard-narrow"></a>coordinator-bytes-online | 140 kB | 136 kB | 143 kB | mean | 134 |
| <a id="cpu-coordinator-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-coordinator | 192 ms | 191 ms | 193 ms | median | 134 |
| <a id="cpu-coordinator-batch-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-coordinator-batch | 3.13 s | 3.09 s | 3.14 s | median | 8 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-coordinator-keygen | 365 ms | 360 ms | 390 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-coordinator-offline | 185 ms | 185 ms | 186 ms | median | 134 |
| <a id="cpu-coordinator-online-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-coordinator-online | 6.21 ms | 6.18 ms | 6.3 ms | median | 134 |
| <a id="cpu-party-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-party | 1.23 s | 1.23 s | 1.24 s | median | 134 |
| <a id="cpu-party-batch-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-party-batch | 20.5 s | 20.4 s | 20.5 s | median | 8 |
| <a id="cpu-party-keygen-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-party-keygen | 2.21 s | 2.21 s | 2.25 s | median | 3 |
| <a id="cpu-party-mean-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-party-mean | 1.21 s | 1.21 s | 1.23 s | median | 134 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-party-mean-keygen | 2.17 s | 2.17 s | 2.2 s | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-party-mean-offline | 1.2 s | 1.2 s | 1.21 s | median | 134 |
| <a id="cpu-party-mean-online-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-party-mean-online | 12.6 ms | 12.5 ms | 12.8 ms | median | 134 |
| <a id="cpu-party-offline-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-party-offline | 1.22 s | 1.21 s | 1.23 s | median | 134 |
| <a id="cpu-party-online-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-party-online | 13.1 ms | 13.1 ms | 13.2 ms | median | 134 |
| <a id="cpu-party-string-t17-n25-f16-batch32-key-standard-narrow"></a>cpu-party-string | 222 ms | 222 ms | 229 ms | median | 3 |
| <a id="in-bytes-batch-t17-n25-f16-batch32-key-standard-narrow"></a>in-bytes-batch | 57.8 MB | 57.8 MB | 57.8 MB | mean | 8 |
| <a id="in-bytes-keygen-t17-n25-f16-batch32-key-standard-narrow"></a>in-bytes-keygen | 7.88 MB | 7.88 MB | 7.88 MB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f16-batch32-key-standard-narrow"></a>in-bytes-later | 3.46 MB | 3.41 MB | 3.55 MB | mean | 134 |
| <a id="in-bytes-offline-t17-n25-f16-batch32-key-standard-narrow"></a>in-bytes-offline | 3.45 MB | 3.4 MB | 3.54 MB | mean | 134 |
| <a id="in-bytes-online-t17-n25-f16-batch32-key-standard-narrow"></a>in-bytes-online | 8.21 kB | 8.02 kB | 8.39 kB | mean | 134 |
| <a id="rounds-keygen-t17-n25-f16-batch32-key-standard-narrow"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t17-n25-f16-batch32-key-standard-narrow"></a>rounds-offline | 20 | 20 | 20 | mean | 8 |
| <a id="rounds-online-t17-n25-f16-batch32-key-standard-narrow"></a>rounds-online | 7.58 | 7.41 | 7.76 | mean | 134 |
| <a id="rounds-online-p90-t17-n25-f16-batch32-key-standard-narrow"></a>rounds-online-p90 | 12 | 4 | 32 | p90 | 134 |
| <a id="store-t17-n25-f16-batch32-key-standard-narrow"></a>store | 84.8 kB | 84.8 kB | 84.8 kB | mean | 3 |
| <a id="store-pool-t17-n25-f16-batch32-key-standard-narrow"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t17-n25-f16-batch32-key-standard-narrow"></a>table-bytes | 143 MB | 143 MB | 143 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-batch32-key-standard-narrow"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-batch32-key-standard-narrow"></a>verify-time | 199 µs | 192 µs | 209 µs | median | 992 |
| <a id="void-t17-n25-f16-batch32-key-standard-narrow"></a>void | 0.00781 | 0 | 0.0156 | mean | 256 |
| <a id="wall-t17-n25-f16-batch32-key-standard-narrow"></a>wall | 1.45 s | 1.45 s | 1.47 s | median | 134 |
| <a id="wall-first-t17-n25-f16-batch32-key-standard-narrow"></a>wall-first | 24.5 s | 24.4 s | 24.5 s | median | 3 |
| <a id="wall-keygen-t17-n25-f16-batch32-key-standard-narrow"></a>wall-keygen | 2.64 s | 2.63 s | 2.72 s | median | 3 |
| <a id="wall-offline-t17-n25-f16-batch32-key-standard-narrow"></a>wall-offline | 1.43 s | 1.43 s | 1.45 s | median | 134 |
| <a id="wall-online-t17-n25-f16-batch32-key-standard-narrow"></a>wall-online | 20.6 ms | 20.5 ms | 20.8 ms | median | 134 |
| <a id="wall-online-p90-t17-n25-f16-batch32-key-standard-narrow"></a>wall-online-p90 | 38.2 ms | 15.3 ms | 81.5 ms | p90 | 134 |

<a id="t17-n25-f16-batch4-key-lopsided"></a>

## t = 17, n = 25, f = 16, batch = 4, key = lopsided

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-batch4-key-lopsided"></a>accept | 0.667 | 0.25 | 1 | mean | 12 |
| <a id="bytes-batch-t17-n25-f16-batch4-key-lopsided"></a>bytes-batch | 11.3 MB | 11.3 MB | 11.3 MB | mean | 3 |
| <a id="bytes-first-t17-n25-f16-batch4-key-lopsided"></a>bytes-first | 11.3 MB | 11.3 MB | 11.3 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f16-batch4-key-lopsided"></a>bytes-keygen | 7.79 MB | 5.84 MB | 11.7 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-batch4-key-lopsided"></a>bytes-later | 4.24 MB | 2.83 MB | 11.3 MB | mean | 8 |
| <a id="bytes-offline-t17-n25-f16-batch4-key-lopsided"></a>bytes-offline | 4.23 MB | 2.82 MB | 11.3 MB | mean | 8 |
| <a id="bytes-online-t17-n25-f16-batch4-key-lopsided"></a>bytes-online | 16.9 kB | 11.3 kB | 45.1 kB | mean | 8 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-batch4-key-lopsided"></a>coordinator-bytes-keygen | 261 MB | 196 MB | 392 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-batch4-key-lopsided"></a>coordinator-bytes-later | 74.5 MB | 49.7 MB | 199 MB | mean | 8 |
| <a id="coordinator-bytes-offline-t17-n25-f16-batch4-key-lopsided"></a>coordinator-bytes-offline | 74.4 MB | 49.6 MB | 198 MB | mean | 8 |
| <a id="coordinator-bytes-online-t17-n25-f16-batch4-key-lopsided"></a>coordinator-bytes-online | 110 kB | 73.6 kB | 294 kB | mean | 8 |
| <a id="cpu-coordinator-t17-n25-f16-batch4-key-lopsided"></a>cpu-coordinator | 174 ms | 153 ms | 348 ms | median | 8 |
| <a id="cpu-coordinator-batch-t17-n25-f16-batch4-key-lopsided"></a>cpu-coordinator-batch | 510 ms | 509 ms | 514 ms | median | 3 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-batch4-key-lopsided"></a>cpu-coordinator-keygen | 413 ms | 412 ms | 621 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f16-batch4-key-lopsided"></a>cpu-coordinator-offline | 169 ms | 149 ms | 339 ms | median | 8 |
| <a id="cpu-coordinator-online-t17-n25-f16-batch4-key-lopsided"></a>cpu-coordinator-online | 4.39 ms | 3.88 ms | 8.74 ms | median | 8 |
| <a id="cpu-party-t17-n25-f16-batch4-key-lopsided"></a>cpu-party | 1.41 s | 1.23 s | 2.81 s | median | 8 |
| <a id="cpu-party-batch-t17-n25-f16-batch4-key-lopsided"></a>cpu-party-batch | 4.1 s | 4.1 s | 4.1 s | median | 3 |
| <a id="cpu-party-keygen-t17-n25-f16-batch4-key-lopsided"></a>cpu-party-keygen | 2.44 s | 2.43 s | 3.48 s | median | 3 |
| <a id="cpu-party-mean-t17-n25-f16-batch4-key-lopsided"></a>cpu-party-mean | 1.38 s | 1.21 s | 2.75 s | median | 8 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-batch4-key-lopsided"></a>cpu-party-mean-keygen | 2.39 s | 2.34 s | 3.41 s | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f16-batch4-key-lopsided"></a>cpu-party-mean-offline | 1.37 s | 1.2 s | 2.74 s | median | 8 |
| <a id="cpu-party-mean-online-t17-n25-f16-batch4-key-lopsided"></a>cpu-party-mean-online | 8.85 ms | 7.87 ms | 18 ms | median | 8 |
| <a id="cpu-party-offline-t17-n25-f16-batch4-key-lopsided"></a>cpu-party-offline | 1.4 s | 1.23 s | 2.8 s | median | 8 |
| <a id="cpu-party-online-t17-n25-f16-batch4-key-lopsided"></a>cpu-party-online | 9.48 ms | 9.2 ms | 19.9 ms | median | 8 |
| <a id="cpu-party-string-t17-n25-f16-batch4-key-lopsided"></a>cpu-party-string | 101 ms | 99.8 ms | 104 ms | median | 3 |
| <a id="in-bytes-batch-t17-n25-f16-batch4-key-lopsided"></a>in-bytes-batch | 11.8 MB | 11.8 MB | 11.8 MB | mean | 3 |
| <a id="in-bytes-keygen-t17-n25-f16-batch4-key-lopsided"></a>in-bytes-keygen | 10.5 MB | 7.89 MB | 15.8 MB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f16-batch4-key-lopsided"></a>in-bytes-later | 4.42 MB | 2.95 MB | 11.8 MB | mean | 8 |
| <a id="in-bytes-offline-t17-n25-f16-batch4-key-lopsided"></a>in-bytes-offline | 4.41 MB | 2.94 MB | 11.8 MB | mean | 8 |
| <a id="in-bytes-online-t17-n25-f16-batch4-key-lopsided"></a>in-bytes-online | 6.5 kB | 4.33 kB | 17.3 kB | mean | 8 |
| <a id="rounds-keygen-t17-n25-f16-batch4-key-lopsided"></a>rounds-keygen | 41 | 31 | 61 | mean | 3 |
| <a id="rounds-offline-t17-n25-f16-batch4-key-lopsided"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t17-n25-f16-batch4-key-lopsided"></a>rounds-online | 6 | 4 | 16 | mean | 8 |
| <a id="store-t17-n25-f16-batch4-key-lopsided"></a>store | 84.8 kB | 84.8 kB | 84.8 kB | mean | 3 |
| <a id="store-pool-t17-n25-f16-batch4-key-lopsided"></a>store-pool | 627 kB | 627 kB | 627 kB | mean | 1 |
| <a id="table-bytes-t17-n25-f16-batch4-key-lopsided"></a>table-bytes | 68.1 MB | 68.1 MB | 68.1 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-batch4-key-lopsided"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-batch4-key-lopsided"></a>verify-time | 189 µs | 189 µs | 189 µs | median | 992 |
| <a id="void-t17-n25-f16-batch4-key-lopsided"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t17-n25-f16-batch4-key-lopsided"></a>wall | 1.61 s | 1.42 s | 3.21 s | median | 8 |
| <a id="wall-first-t17-n25-f16-batch4-key-lopsided"></a>wall-first | 4.82 s | 4.8 s | 4.83 s | median | 3 |
| <a id="wall-keygen-t17-n25-f16-batch4-key-lopsided"></a>wall-keygen | 2.92 s | 2.9 s | 4.22 s | median | 3 |
| <a id="wall-offline-t17-n25-f16-batch4-key-lopsided"></a>wall-offline | 1.6 s | 1.4 s | 3.18 s | median | 8 |
| <a id="wall-online-t17-n25-f16-batch4-key-lopsided"></a>wall-online | 13.6 ms | 13.5 ms | 29.1 ms | median | 8 |

<a id="t17-n25-f16-batch4-key-standard-products-carries"></a>

## t = 17, n = 25, f = 16, batch = 4, key = standard, products = carries

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-batch4-key-standard-products-carries"></a>accept | 0.667 | 0.25 | 1 | mean | 12 |
| <a id="bytes-batch-t17-n25-f16-batch4-key-standard-products-carries"></a>bytes-batch | 9.96 MB | 9.96 MB | 9.96 MB | mean | 3 |
| <a id="bytes-first-t17-n25-f16-batch4-key-standard-products-carries"></a>bytes-first | 9.97 MB | 9.97 MB | 9.97 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f16-batch4-key-standard-products-carries"></a>bytes-keygen | 5.07 MB | 5.07 MB | 5.07 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-batch4-key-standard-products-carries"></a>bytes-later | 3.75 MB | 2.5 MB | 10 MB | mean | 8 |
| <a id="bytes-offline-t17-n25-f16-batch4-key-standard-products-carries"></a>bytes-offline | 3.73 MB | 2.49 MB | 9.96 MB | mean | 8 |
| <a id="bytes-online-t17-n25-f16-batch4-key-standard-products-carries"></a>bytes-online | 16.9 kB | 11.3 kB | 45.1 kB | mean | 8 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-batch4-key-standard-products-carries"></a>coordinator-bytes-keygen | 195 MB | 195 MB | 195 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-batch4-key-standard-products-carries"></a>coordinator-bytes-later | 74.1 MB | 49.4 MB | 197 MB | mean | 8 |
| <a id="coordinator-bytes-offline-t17-n25-f16-batch4-key-standard-products-carries"></a>coordinator-bytes-offline | 74 MB | 49.3 MB | 197 MB | mean | 8 |
| <a id="coordinator-bytes-online-t17-n25-f16-batch4-key-standard-products-carries"></a>coordinator-bytes-online | 110 kB | 73.6 kB | 294 kB | mean | 8 |
| <a id="cpu-coordinator-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-coordinator | 191 ms | 169 ms | 382 ms | median | 8 |
| <a id="cpu-coordinator-batch-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-coordinator-batch | 561 ms | 560 ms | 566 ms | median | 3 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-coordinator-keygen | 420 ms | 416 ms | 444 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-coordinator-offline | 187 ms | 165 ms | 373 ms | median | 8 |
| <a id="cpu-coordinator-online-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-coordinator-online | 4.46 ms | 3.92 ms | 8.71 ms | median | 8 |
| <a id="cpu-party-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-party | 1.45 s | 1.27 s | 2.89 s | median | 8 |
| <a id="cpu-party-batch-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-party-batch | 4.23 s | 4.22 s | 4.23 s | median | 3 |
| <a id="cpu-party-keygen-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-party-keygen | 2.36 s | 2.35 s | 2.43 s | median | 3 |
| <a id="cpu-party-mean-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-party-mean | 1.42 s | 1.24 s | 2.83 s | median | 8 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-party-mean-keygen | 2.3 s | 2.29 s | 2.36 s | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-party-mean-offline | 1.41 s | 1.24 s | 2.82 s | median | 8 |
| <a id="cpu-party-mean-online-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-party-mean-online | 8.91 ms | 7.91 ms | 18.2 ms | median | 8 |
| <a id="cpu-party-offline-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-party-offline | 1.44 s | 1.26 s | 2.87 s | median | 8 |
| <a id="cpu-party-online-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-party-online | 9.19 ms | 9.09 ms | 24.2 ms | median | 8 |
| <a id="cpu-party-string-t17-n25-f16-batch4-key-standard-products-carries"></a>cpu-party-string | 96.9 ms | 96.2 ms | 100 ms | median | 3 |
| <a id="in-bytes-batch-t17-n25-f16-batch4-key-standard-products-carries"></a>in-bytes-batch | 11.6 MB | 11.6 MB | 11.6 MB | mean | 3 |
| <a id="in-bytes-keygen-t17-n25-f16-batch4-key-standard-products-carries"></a>in-bytes-keygen | 7.8 MB | 7.8 MB | 7.8 MB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f16-batch4-key-standard-products-carries"></a>in-bytes-later | 4.36 MB | 2.91 MB | 11.6 MB | mean | 8 |
| <a id="in-bytes-offline-t17-n25-f16-batch4-key-standard-products-carries"></a>in-bytes-offline | 4.35 MB | 2.9 MB | 11.6 MB | mean | 8 |
| <a id="in-bytes-online-t17-n25-f16-batch4-key-standard-products-carries"></a>in-bytes-online | 6.5 kB | 4.33 kB | 17.3 kB | mean | 8 |
| <a id="rounds-keygen-t17-n25-f16-batch4-key-standard-products-carries"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t17-n25-f16-batch4-key-standard-products-carries"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t17-n25-f16-batch4-key-standard-products-carries"></a>rounds-online | 6 | 4 | 16 | mean | 8 |
| <a id="store-t17-n25-f16-batch4-key-standard-products-carries"></a>store | 84.8 kB | 84.8 kB | 84.8 kB | mean | 3 |
| <a id="store-pool-t17-n25-f16-batch4-key-standard-products-carries"></a>store-pool | 627 kB | 627 kB | 627 kB | mean | 1 |
| <a id="table-bytes-t17-n25-f16-batch4-key-standard-products-carries"></a>table-bytes | 68.1 MB | 68.1 MB | 68.1 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-batch4-key-standard-products-carries"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-batch4-key-standard-products-carries"></a>verify-time | 187 µs | 186 µs | 187 µs | median | 992 |
| <a id="void-t17-n25-f16-batch4-key-standard-products-carries"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t17-n25-f16-batch4-key-standard-products-carries"></a>wall | 1.68 s | 1.47 s | 3.34 s | median | 8 |
| <a id="wall-first-t17-n25-f16-batch4-key-standard-products-carries"></a>wall-first | 5 s | 4.98 s | 5 s | median | 3 |
| <a id="wall-keygen-t17-n25-f16-batch4-key-standard-products-carries"></a>wall-keygen | 2.87 s | 2.86 s | 2.91 s | median | 3 |
| <a id="wall-offline-t17-n25-f16-batch4-key-standard-products-carries"></a>wall-offline | 1.66 s | 1.46 s | 3.31 s | median | 8 |
| <a id="wall-online-t17-n25-f16-batch4-key-standard-products-carries"></a>wall-online | 14 ms | 13.8 ms | 34.8 ms | median | 8 |

<a id="t17-n25-f16-batch4-key-standard"></a>

## t = 17, n = 25, f = 16, batch = 4, key = standard

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-batch4-key-standard"></a>accept | 0.583 | 0.25 | 0.75 | mean | 12 |
| <a id="bytes-batch-t17-n25-f16-batch4-key-standard"></a>bytes-batch | 11.3 MB | 11.3 MB | 11.3 MB | mean | 3 |
| <a id="bytes-first-t17-n25-f16-batch4-key-standard"></a>bytes-first | 11.3 MB | 11.3 MB | 11.3 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f16-batch4-key-standard"></a>bytes-keygen | 5.8 MB | 5.8 MB | 5.8 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-batch4-key-standard"></a>bytes-later | 4.85 MB | 3.77 MB | 11.3 MB | mean | 7 |
| <a id="bytes-offline-t17-n25-f16-batch4-key-standard"></a>bytes-offline | 4.83 MB | 3.76 MB | 11.3 MB | mean | 7 |
| <a id="bytes-online-t17-n25-f16-batch4-key-standard"></a>bytes-online | 19.3 kB | 15 kB | 45.1 kB | mean | 7 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-batch4-key-standard"></a>coordinator-bytes-keygen | 196 MB | 196 MB | 196 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-batch4-key-standard"></a>coordinator-bytes-later | 85.1 MB | 66.2 MB | 199 MB | mean | 7 |
| <a id="coordinator-bytes-offline-t17-n25-f16-batch4-key-standard"></a>coordinator-bytes-offline | 85 MB | 66.1 MB | 198 MB | mean | 7 |
| <a id="coordinator-bytes-online-t17-n25-f16-batch4-key-standard"></a>coordinator-bytes-online | 126 kB | 98.1 kB | 294 kB | mean | 7 |
| <a id="cpu-coordinator-t17-n25-f16-batch4-key-standard"></a>cpu-coordinator | 177 ms | 176 ms | 359 ms | median | 7 |
| <a id="cpu-coordinator-batch-t17-n25-f16-batch4-key-standard"></a>cpu-coordinator-batch | 518 ms | 514 ms | 523 ms | median | 3 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-batch4-key-standard"></a>cpu-coordinator-keygen | 413 ms | 411 ms | 417 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f16-batch4-key-standard"></a>cpu-coordinator-offline | 173 ms | 171 ms | 351 ms | median | 7 |
| <a id="cpu-coordinator-online-t17-n25-f16-batch4-key-standard"></a>cpu-coordinator-online | 4.49 ms | 4.45 ms | 8.69 ms | median | 7 |
| <a id="cpu-party-t17-n25-f16-batch4-key-standard"></a>cpu-party | 1.46 s | 1.46 s | 2.85 s | median | 7 |
| <a id="cpu-party-batch-t17-n25-f16-batch4-key-standard"></a>cpu-party-batch | 4.23 s | 4.16 s | 4.24 s | median | 3 |
| <a id="cpu-party-keygen-t17-n25-f16-batch4-key-standard"></a>cpu-party-keygen | 2.42 s | 2.41 s | 2.42 s | median | 3 |
| <a id="cpu-party-mean-t17-n25-f16-batch4-key-standard"></a>cpu-party-mean | 1.42 s | 1.42 s | 2.79 s | median | 7 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-batch4-key-standard"></a>cpu-party-mean-keygen | 2.32 s | 2.3 s | 2.34 s | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f16-batch4-key-standard"></a>cpu-party-mean-offline | 1.41 s | 1.41 s | 2.78 s | median | 7 |
| <a id="cpu-party-mean-online-t17-n25-f16-batch4-key-standard"></a>cpu-party-mean-online | 9.23 ms | 9.19 ms | 18.3 ms | median | 7 |
| <a id="cpu-party-offline-t17-n25-f16-batch4-key-standard"></a>cpu-party-offline | 1.45 s | 1.45 s | 2.83 s | median | 7 |
| <a id="cpu-party-online-t17-n25-f16-batch4-key-standard"></a>cpu-party-online | 12.6 ms | 12.4 ms | 26.2 ms | median | 7 |
| <a id="cpu-party-string-t17-n25-f16-batch4-key-standard"></a>cpu-party-string | 111 ms | 108 ms | 111 ms | median | 3 |
| <a id="in-bytes-batch-t17-n25-f16-batch4-key-standard"></a>in-bytes-batch | 11.8 MB | 11.8 MB | 11.8 MB | mean | 3 |
| <a id="in-bytes-keygen-t17-n25-f16-batch4-key-standard"></a>in-bytes-keygen | 7.88 MB | 7.88 MB | 7.88 MB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f16-batch4-key-standard"></a>in-bytes-later | 5.05 MB | 3.93 MB | 11.8 MB | mean | 7 |
| <a id="in-bytes-offline-t17-n25-f16-batch4-key-standard"></a>in-bytes-offline | 5.04 MB | 3.92 MB | 11.8 MB | mean | 7 |
| <a id="in-bytes-online-t17-n25-f16-batch4-key-standard"></a>in-bytes-online | 7.42 kB | 5.77 kB | 17.3 kB | mean | 7 |
| <a id="rounds-keygen-t17-n25-f16-batch4-key-standard"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t17-n25-f16-batch4-key-standard"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t17-n25-f16-batch4-key-standard"></a>rounds-online | 6.86 | 5.33 | 16 | mean | 7 |
| <a id="store-t17-n25-f16-batch4-key-standard"></a>store | 84.8 kB | 84.8 kB | 84.8 kB | mean | 3 |
| <a id="store-pool-t17-n25-f16-batch4-key-standard"></a>store-pool | 627 kB | 627 kB | 627 kB | mean | 1 |
| <a id="table-bytes-t17-n25-f16-batch4-key-standard"></a>table-bytes | 68.1 MB | 68.1 MB | 68.1 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-batch4-key-standard"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-batch4-key-standard"></a>verify-time | 188 µs | 188 µs | 189 µs | median | 992 |
| <a id="void-t17-n25-f16-batch4-key-standard"></a>void | 0 | 0 | 0 | mean | 12 |
| <a id="wall-t17-n25-f16-batch4-key-standard"></a>wall | 1.67 s | 1.66 s | 3.28 s | median | 7 |
| <a id="wall-first-t17-n25-f16-batch4-key-standard"></a>wall-first | 4.91 s | 4.88 s | 4.94 s | median | 3 |
| <a id="wall-keygen-t17-n25-f16-batch4-key-standard"></a>wall-keygen | 2.91 s | 2.88 s | 2.91 s | median | 3 |
| <a id="wall-offline-t17-n25-f16-batch4-key-standard"></a>wall-offline | 1.65 s | 1.64 s | 3.24 s | median | 7 |
| <a id="wall-online-t17-n25-f16-batch4-key-standard"></a>wall-online | 19.6 ms | 19.1 ms | 36.4 ms | median | 7 |

<a id="t17-n25-f16-batch4-key-standard-narrow"></a>

## t = 17, n = 25, f = 16, batch = 4, key = standard-narrow

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-batch4-key-standard-narrow"></a>accept | 0.5 | 0.25 | 0.75 | mean | 16 |
| <a id="bytes-batch-t17-n25-f16-batch4-key-standard-narrow"></a>bytes-batch | 11.3 MB | 11.3 MB | 11.3 MB | mean | 4 |
| <a id="bytes-first-t17-n25-f16-batch4-key-standard-narrow"></a>bytes-first | 15.1 MB | 11.3 MB | 22.6 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f16-batch4-key-standard-narrow"></a>bytes-keygen | 5.8 MB | 5.8 MB | 5.8 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-batch4-key-standard-narrow"></a>bytes-later | 5.66 MB | 3.77 MB | 11.3 MB | mean | 8 |
| <a id="bytes-offline-t17-n25-f16-batch4-key-standard-narrow"></a>bytes-offline | 5.64 MB | 3.76 MB | 11.3 MB | mean | 8 |
| <a id="bytes-online-t17-n25-f16-batch4-key-standard-narrow"></a>bytes-online | 22.6 kB | 15 kB | 45.1 kB | mean | 8 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-batch4-key-standard-narrow"></a>coordinator-bytes-keygen | 196 MB | 196 MB | 196 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-batch4-key-standard-narrow"></a>coordinator-bytes-later | 99.3 MB | 66.2 MB | 199 MB | mean | 8 |
| <a id="coordinator-bytes-offline-t17-n25-f16-batch4-key-standard-narrow"></a>coordinator-bytes-offline | 99.2 MB | 66.1 MB | 198 MB | mean | 8 |
| <a id="coordinator-bytes-online-t17-n25-f16-batch4-key-standard-narrow"></a>coordinator-bytes-online | 147 kB | 98.1 kB | 294 kB | mean | 8 |
| <a id="cpu-coordinator-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-coordinator | 183 ms | 182 ms | 368 ms | median | 8 |
| <a id="cpu-coordinator-batch-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-coordinator-batch | 536 ms | 534 ms | 537 ms | median | 4 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-coordinator-keygen | 415 ms | 412 ms | 416 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-coordinator-offline | 179 ms | 178 ms | 359 ms | median | 8 |
| <a id="cpu-coordinator-online-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-coordinator-online | 4.45 ms | 4.41 ms | 8.72 ms | median | 8 |
| <a id="cpu-party-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-party | 1.48 s | 1.47 s | 2.85 s | median | 8 |
| <a id="cpu-party-batch-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-party-batch | 4.23 s | 4.19 s | 4.28 s | median | 4 |
| <a id="cpu-party-keygen-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-party-keygen | 2.39 s | 2.37 s | 2.47 s | median | 3 |
| <a id="cpu-party-mean-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-party-mean | 1.42 s | 1.42 s | 2.79 s | median | 8 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-party-mean-keygen | 2.3 s | 2.28 s | 2.36 s | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-party-mean-offline | 1.41 s | 1.41 s | 2.77 s | median | 8 |
| <a id="cpu-party-mean-online-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-party-mean-online | 9.18 ms | 9.05 ms | 18.5 ms | median | 8 |
| <a id="cpu-party-offline-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-party-offline | 1.47 s | 1.46 s | 2.83 s | median | 8 |
| <a id="cpu-party-online-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-party-online | 13.6 ms | 11.3 ms | 25.9 ms | median | 8 |
| <a id="cpu-party-string-t17-n25-f16-batch4-key-standard-narrow"></a>cpu-party-string | 95.8 ms | 95.6 ms | 99.5 ms | median | 3 |
| <a id="in-bytes-batch-t17-n25-f16-batch4-key-standard-narrow"></a>in-bytes-batch | 11.8 MB | 11.8 MB | 11.8 MB | mean | 4 |
| <a id="in-bytes-keygen-t17-n25-f16-batch4-key-standard-narrow"></a>in-bytes-keygen | 7.88 MB | 7.88 MB | 7.88 MB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f16-batch4-key-standard-narrow"></a>in-bytes-later | 5.89 MB | 3.93 MB | 11.8 MB | mean | 8 |
| <a id="in-bytes-offline-t17-n25-f16-batch4-key-standard-narrow"></a>in-bytes-offline | 5.88 MB | 3.92 MB | 11.8 MB | mean | 8 |
| <a id="in-bytes-online-t17-n25-f16-batch4-key-standard-narrow"></a>in-bytes-online | 8.66 kB | 5.77 kB | 17.3 kB | mean | 8 |
| <a id="rounds-keygen-t17-n25-f16-batch4-key-standard-narrow"></a>rounds-keygen | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-offline-t17-n25-f16-batch4-key-standard-narrow"></a>rounds-offline | 20 | 20 | 20 | mean | 4 |
| <a id="rounds-online-t17-n25-f16-batch4-key-standard-narrow"></a>rounds-online | 8 | 5.33 | 16 | mean | 8 |
| <a id="store-t17-n25-f16-batch4-key-standard-narrow"></a>store | 84.8 kB | 84.8 kB | 84.8 kB | mean | 3 |
| <a id="store-pool-t17-n25-f16-batch4-key-standard-narrow"></a>store-pool | 627 kB | 627 kB | 627 kB | mean | 1 |
| <a id="table-bytes-t17-n25-f16-batch4-key-standard-narrow"></a>table-bytes | 68.1 MB | 68.1 MB | 68.1 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-batch4-key-standard-narrow"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-batch4-key-standard-narrow"></a>verify-time | 188 µs | 188 µs | 188 µs | median | 992 |
| <a id="void-t17-n25-f16-batch4-key-standard-narrow"></a>void | 0 | 0 | 0 | mean | 16 |
| <a id="wall-t17-n25-f16-batch4-key-standard-narrow"></a>wall | 1.69 s | 1.69 s | 3.3 s | median | 8 |
| <a id="wall-first-t17-n25-f16-batch4-key-standard-narrow"></a>wall-first | 5.03 s | 5.03 s | 7.4 s | median | 3 |
| <a id="wall-keygen-t17-n25-f16-batch4-key-standard-narrow"></a>wall-keygen | 2.9 s | 2.88 s | 2.97 s | median | 3 |
| <a id="wall-offline-t17-n25-f16-batch4-key-standard-narrow"></a>wall-offline | 1.67 s | 1.67 s | 3.26 s | median | 8 |
| <a id="wall-online-t17-n25-f16-batch4-key-standard-narrow"></a>wall-online | 18.6 ms | 16.3 ms | 38.5 ms | median | 8 |

<a id="t67-n100-f66-batch32-key-lopsided"></a>

## t = 67, n = 100, f = 66, batch = 32, key = lopsided

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f66-batch32-key-lopsided"></a>accept | 0.5 | 0.5 | 0.5 | mean | 64 |
| <a id="bytes-batch-t67-n100-f66-batch32-key-lopsided"></a>bytes-batch | 62.6 MB | 62.6 MB | 62.6 MB | mean | 2 |
| <a id="bytes-first-t67-n100-f66-batch32-key-lopsided"></a>bytes-first | 62.6 MB | 62.6 MB | 62.6 MB | mean | 1 |
| <a id="bytes-keygen-t67-n100-f66-batch32-key-lopsided"></a>bytes-keygen | 8.74 MB | 8.74 MB | 8.74 MB | mean | 1 |
| <a id="bytes-later-t67-n100-f66-batch32-key-lopsided"></a>bytes-later | 3.93 MB | 3.93 MB | 3.93 MB | mean | 32 |
| <a id="bytes-offline-t67-n100-f66-batch32-key-lopsided"></a>bytes-offline | 3.91 MB | 3.91 MB | 3.91 MB | mean | 32 |
| <a id="bytes-online-t67-n100-f66-batch32-key-lopsided"></a>bytes-online | 22.6 kB | 22.6 kB | 22.6 kB | mean | 32 |
| <a id="coordinator-bytes-keygen-t67-n100-f66-batch32-key-lopsided"></a>coordinator-bytes-keygen | 1.94 GB | 1.94 GB | 1.94 GB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f66-batch32-key-lopsided"></a>coordinator-bytes-later | 266 MB | 266 MB | 266 MB | mean | 32 |
| <a id="coordinator-bytes-offline-t67-n100-f66-batch32-key-lopsided"></a>coordinator-bytes-offline | 265 MB | 265 MB | 265 MB | mean | 32 |
| <a id="coordinator-bytes-online-t67-n100-f66-batch32-key-lopsided"></a>coordinator-bytes-online | 580 kB | 580 kB | 580 kB | mean | 32 |
| <a id="cpu-coordinator-t67-n100-f66-batch32-key-lopsided"></a>cpu-coordinator | 617 ms | 617 ms | 617 ms | median | 32 |
| <a id="cpu-coordinator-batch-t67-n100-f66-batch32-key-lopsided"></a>cpu-coordinator-batch | 9.61 s | 9.61 s | 9.61 s | median | 2 |
| <a id="cpu-coordinator-keygen-t67-n100-f66-batch32-key-lopsided"></a>cpu-coordinator-keygen | 2.35 s | 2.35 s | 2.35 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f66-batch32-key-lopsided"></a>cpu-coordinator-offline | 601 ms | 601 ms | 601 ms | median | 32 |
| <a id="cpu-coordinator-online-t67-n100-f66-batch32-key-lopsided"></a>cpu-coordinator-online | 16 ms | 16 ms | 16 ms | median | 32 |
| <a id="cpu-party-t67-n100-f66-batch32-key-lopsided"></a>cpu-party | 1.39 s | 1.39 s | 1.39 s | median | 32 |
| <a id="cpu-party-batch-t67-n100-f66-batch32-key-lopsided"></a>cpu-party-batch | 21.8 s | 21.8 s | 21.8 s | median | 2 |
| <a id="cpu-party-keygen-t67-n100-f66-batch32-key-lopsided"></a>cpu-party-keygen | 4.73 s | 4.73 s | 4.73 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f66-batch32-key-lopsided"></a>cpu-party-mean | 1.37 s | 1.37 s | 1.37 s | median | 32 |
| <a id="cpu-party-mean-keygen-t67-n100-f66-batch32-key-lopsided"></a>cpu-party-mean-keygen | 4.4 s | 4.4 s | 4.4 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f66-batch32-key-lopsided"></a>cpu-party-mean-offline | 1.36 s | 1.36 s | 1.36 s | median | 32 |
| <a id="cpu-party-mean-online-t67-n100-f66-batch32-key-lopsided"></a>cpu-party-mean-online | 15.7 ms | 15.7 ms | 15.7 ms | median | 32 |
| <a id="cpu-party-offline-t67-n100-f66-batch32-key-lopsided"></a>cpu-party-offline | 1.38 s | 1.38 s | 1.38 s | median | 32 |
| <a id="cpu-party-online-t67-n100-f66-batch32-key-lopsided"></a>cpu-party-online | 16.6 ms | 16.6 ms | 16.6 ms | median | 32 |
| <a id="cpu-party-string-t67-n100-f66-batch32-key-lopsided"></a>cpu-party-string | 442 ms | 442 ms | 442 ms | median | 1 |
| <a id="in-bytes-batch-t67-n100-f66-batch32-key-lopsided"></a>in-bytes-batch | 63.4 MB | 63.4 MB | 63.4 MB | mean | 2 |
| <a id="in-bytes-keygen-t67-n100-f66-batch32-key-lopsided"></a>in-bytes-keygen | 19.5 MB | 19.5 MB | 19.5 MB | mean | 1 |
| <a id="in-bytes-later-t67-n100-f66-batch32-key-lopsided"></a>in-bytes-later | 3.97 MB | 3.97 MB | 3.97 MB | mean | 32 |
| <a id="in-bytes-offline-t67-n100-f66-batch32-key-lopsided"></a>in-bytes-offline | 3.97 MB | 3.97 MB | 3.97 MB | mean | 32 |
| <a id="in-bytes-online-t67-n100-f66-batch32-key-lopsided"></a>in-bytes-online | 8.66 kB | 8.66 kB | 8.66 kB | mean | 32 |
| <a id="rounds-keygen-t67-n100-f66-batch32-key-lopsided"></a>rounds-keygen | 31 | 31 | 31 | mean | 1 |
| <a id="rounds-offline-t67-n100-f66-batch32-key-lopsided"></a>rounds-offline | 20 | 20 | 20 | mean | 2 |
| <a id="rounds-online-t67-n100-f66-batch32-key-lopsided"></a>rounds-online | 8 | 8 | 8 | mean | 32 |
| <a id="store-t67-n100-f66-batch32-key-lopsided"></a>store | 205 kB | 205 kB | 205 kB | mean | 1 |
| <a id="store-pool-t67-n100-f66-batch32-key-lopsided"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t67-n100-f66-batch32-key-lopsided"></a>table-bytes | 300 MB | 300 MB | 300 MB | mean | 1 |
| <a id="verify-bytes-t67-n100-f66-batch32-key-lopsided"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66-batch32-key-lopsided"></a>verify-time | 188 µs | 188 µs | 188 µs | median | 992 |
| <a id="void-t67-n100-f66-batch32-key-lopsided"></a>void | 0 | 0 | 0 | mean | 64 |
| <a id="wall-t67-n100-f66-batch32-key-lopsided"></a>wall | 2.06 s | 2.06 s | 2.06 s | median | 32 |
| <a id="wall-first-t67-n100-f66-batch32-key-lopsided"></a>wall-first | 33 s | 33 s | 33 s | median | 1 |
| <a id="wall-keygen-t67-n100-f66-batch32-key-lopsided"></a>wall-keygen | 7.22 s | 7.22 s | 7.22 s | median | 1 |
| <a id="wall-offline-t67-n100-f66-batch32-key-lopsided"></a>wall-offline | 2.02 s | 2.02 s | 2.02 s | median | 32 |
| <a id="wall-online-t67-n100-f66-batch32-key-lopsided"></a>wall-online | 37.6 ms | 37.6 ms | 37.6 ms | median | 32 |

<a id="t67-n100-f66-batch32-key-standard"></a>

## t = 67, n = 100, f = 66, batch = 32, key = standard

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f66-batch32-key-standard"></a>accept | 0.479 | 0.479 | 0.479 | mean | 96 |
| <a id="bytes-batch-t67-n100-f66-batch32-key-standard"></a>bytes-batch | 62.6 MB | 62.6 MB | 62.6 MB | mean | 3 |
| <a id="bytes-first-t67-n100-f66-batch32-key-standard"></a>bytes-first | 62.6 MB | 62.6 MB | 62.6 MB | mean | 1 |
| <a id="bytes-keygen-t67-n100-f66-batch32-key-standard"></a>bytes-keygen | 8.7 MB | 8.7 MB | 8.7 MB | mean | 1 |
| <a id="bytes-later-t67-n100-f66-batch32-key-standard"></a>bytes-later | 4.1 MB | 4.1 MB | 4.1 MB | mean | 46 |
| <a id="bytes-offline-t67-n100-f66-batch32-key-standard"></a>bytes-offline | 4.08 MB | 4.08 MB | 4.08 MB | mean | 46 |
| <a id="bytes-online-t67-n100-f66-batch32-key-standard"></a>bytes-online | 23.3 kB | 23.3 kB | 23.3 kB | mean | 46 |
| <a id="coordinator-bytes-keygen-t67-n100-f66-batch32-key-standard"></a>coordinator-bytes-keygen | 1.94 GB | 1.94 GB | 1.94 GB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f66-batch32-key-standard"></a>coordinator-bytes-later | 277 MB | 277 MB | 277 MB | mean | 46 |
| <a id="coordinator-bytes-offline-t67-n100-f66-batch32-key-standard"></a>coordinator-bytes-offline | 277 MB | 277 MB | 277 MB | mean | 46 |
| <a id="coordinator-bytes-online-t67-n100-f66-batch32-key-standard"></a>coordinator-bytes-online | 599 kB | 599 kB | 599 kB | mean | 46 |
| <a id="cpu-coordinator-t67-n100-f66-batch32-key-standard"></a>cpu-coordinator | 633 ms | 633 ms | 633 ms | median | 46 |
| <a id="cpu-coordinator-batch-t67-n100-f66-batch32-key-standard"></a>cpu-coordinator-batch | 9.55 s | 9.55 s | 9.55 s | median | 3 |
| <a id="cpu-coordinator-keygen-t67-n100-f66-batch32-key-standard"></a>cpu-coordinator-keygen | 2.36 s | 2.36 s | 2.36 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f66-batch32-key-standard"></a>cpu-coordinator-offline | 623 ms | 623 ms | 623 ms | median | 46 |
| <a id="cpu-coordinator-online-t67-n100-f66-batch32-key-standard"></a>cpu-coordinator-online | 9.9 ms | 9.9 ms | 9.9 ms | median | 46 |
| <a id="cpu-party-t67-n100-f66-batch32-key-standard"></a>cpu-party | 1.44 s | 1.44 s | 1.44 s | median | 46 |
| <a id="cpu-party-batch-t67-n100-f66-batch32-key-standard"></a>cpu-party-batch | 21.6 s | 21.6 s | 21.6 s | median | 3 |
| <a id="cpu-party-keygen-t67-n100-f66-batch32-key-standard"></a>cpu-party-keygen | 4.6 s | 4.6 s | 4.6 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f66-batch32-key-standard"></a>cpu-party-mean | 1.42 s | 1.42 s | 1.42 s | median | 46 |
| <a id="cpu-party-mean-keygen-t67-n100-f66-batch32-key-standard"></a>cpu-party-mean-keygen | 4.39 s | 4.39 s | 4.39 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f66-batch32-key-standard"></a>cpu-party-mean-offline | 1.4 s | 1.4 s | 1.4 s | median | 46 |
| <a id="cpu-party-mean-online-t67-n100-f66-batch32-key-standard"></a>cpu-party-mean-online | 16.2 ms | 16.2 ms | 16.2 ms | median | 46 |
| <a id="cpu-party-offline-t67-n100-f66-batch32-key-standard"></a>cpu-party-offline | 1.42 s | 1.42 s | 1.42 s | median | 46 |
| <a id="cpu-party-online-t67-n100-f66-batch32-key-standard"></a>cpu-party-online | 17.1 ms | 17.1 ms | 17.1 ms | median | 46 |
| <a id="cpu-party-string-t67-n100-f66-batch32-key-standard"></a>cpu-party-string | 444 ms | 444 ms | 444 ms | median | 1 |
| <a id="in-bytes-batch-t67-n100-f66-batch32-key-standard"></a>in-bytes-batch | 63.4 MB | 63.4 MB | 63.4 MB | mean | 3 |
| <a id="in-bytes-keygen-t67-n100-f66-batch32-key-standard"></a>in-bytes-keygen | 19.5 MB | 19.5 MB | 19.5 MB | mean | 1 |
| <a id="in-bytes-later-t67-n100-f66-batch32-key-standard"></a>in-bytes-later | 4.15 MB | 4.15 MB | 4.15 MB | mean | 46 |
| <a id="in-bytes-offline-t67-n100-f66-batch32-key-standard"></a>in-bytes-offline | 4.14 MB | 4.14 MB | 4.14 MB | mean | 46 |
| <a id="in-bytes-online-t67-n100-f66-batch32-key-standard"></a>in-bytes-online | 8.94 kB | 8.94 kB | 8.94 kB | mean | 46 |
| <a id="rounds-keygen-t67-n100-f66-batch32-key-standard"></a>rounds-keygen | 31 | 31 | 31 | mean | 1 |
| <a id="rounds-offline-t67-n100-f66-batch32-key-standard"></a>rounds-offline | 20 | 20 | 20 | mean | 3 |
| <a id="rounds-online-t67-n100-f66-batch32-key-standard"></a>rounds-online | 8.26 | 8.26 | 8.26 | mean | 46 |
| <a id="store-t67-n100-f66-batch32-key-standard"></a>store | 205 kB | 205 kB | 205 kB | mean | 1 |
| <a id="store-pool-t67-n100-f66-batch32-key-standard"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t67-n100-f66-batch32-key-standard"></a>table-bytes | 300 MB | 300 MB | 300 MB | mean | 1 |
| <a id="verify-bytes-t67-n100-f66-batch32-key-standard"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66-batch32-key-standard"></a>verify-time | 188 µs | 188 µs | 188 µs | median | 992 |
| <a id="void-t67-n100-f66-batch32-key-standard"></a>void | 0.0104 | 0.0104 | 0.0104 | mean | 96 |
| <a id="wall-t67-n100-f66-batch32-key-standard"></a>wall | 2.11 s | 2.11 s | 2.11 s | median | 46 |
| <a id="wall-first-t67-n100-f66-batch32-key-standard"></a>wall-first | 32.8 s | 32.8 s | 32.8 s | median | 1 |
| <a id="wall-keygen-t67-n100-f66-batch32-key-standard"></a>wall-keygen | 7.17 s | 7.17 s | 7.17 s | median | 1 |
| <a id="wall-offline-t67-n100-f66-batch32-key-standard"></a>wall-offline | 2.08 s | 2.08 s | 2.08 s | median | 46 |
| <a id="wall-online-t67-n100-f66-batch32-key-standard"></a>wall-online | 30.9 ms | 30.9 ms | 30.9 ms | median | 46 |

<a id="t67-n100-f66-batch32-key-standard-narrow"></a>

## t = 67, n = 100, f = 66, batch = 32, key = standard-narrow

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f66-batch32-key-standard-narrow"></a>accept | 0.547 | 0.547 | 0.547 | mean | 64 |
| <a id="bytes-batch-t67-n100-f66-batch32-key-standard-narrow"></a>bytes-batch | 62.6 MB | 62.6 MB | 62.6 MB | mean | 2 |
| <a id="bytes-first-t67-n100-f66-batch32-key-standard-narrow"></a>bytes-first | 62.6 MB | 62.6 MB | 62.6 MB | mean | 1 |
| <a id="bytes-keygen-t67-n100-f66-batch32-key-standard-narrow"></a>bytes-keygen | 8.7 MB | 8.7 MB | 8.7 MB | mean | 1 |
| <a id="bytes-later-t67-n100-f66-batch32-key-standard-narrow"></a>bytes-later | 3.6 MB | 3.6 MB | 3.6 MB | mean | 35 |
| <a id="bytes-offline-t67-n100-f66-batch32-key-standard-narrow"></a>bytes-offline | 3.57 MB | 3.57 MB | 3.57 MB | mean | 35 |
| <a id="bytes-online-t67-n100-f66-batch32-key-standard-narrow"></a>bytes-online | 20.6 kB | 20.6 kB | 20.6 kB | mean | 35 |
| <a id="coordinator-bytes-keygen-t67-n100-f66-batch32-key-standard-narrow"></a>coordinator-bytes-keygen | 1.94 GB | 1.94 GB | 1.94 GB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f66-batch32-key-standard-narrow"></a>coordinator-bytes-later | 243 MB | 243 MB | 243 MB | mean | 35 |
| <a id="coordinator-bytes-offline-t67-n100-f66-batch32-key-standard-narrow"></a>coordinator-bytes-offline | 243 MB | 243 MB | 243 MB | mean | 35 |
| <a id="coordinator-bytes-online-t67-n100-f66-batch32-key-standard-narrow"></a>coordinator-bytes-online | 530 kB | 530 kB | 530 kB | mean | 35 |
| <a id="cpu-coordinator-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-coordinator | 564 ms | 564 ms | 564 ms | median | 35 |
| <a id="cpu-coordinator-batch-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-coordinator-batch | 9.62 s | 9.62 s | 9.62 s | median | 2 |
| <a id="cpu-coordinator-keygen-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-coordinator-keygen | 2.34 s | 2.34 s | 2.34 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-coordinator-offline | 550 ms | 550 ms | 550 ms | median | 35 |
| <a id="cpu-coordinator-online-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-coordinator-online | 13.8 ms | 13.8 ms | 13.8 ms | median | 35 |
| <a id="cpu-party-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-party | 1.3 s | 1.3 s | 1.3 s | median | 35 |
| <a id="cpu-party-batch-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-party-batch | 22.2 s | 22.2 s | 22.2 s | median | 2 |
| <a id="cpu-party-keygen-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-party-keygen | 4.64 s | 4.64 s | 4.64 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-party-mean | 1.26 s | 1.26 s | 1.26 s | median | 35 |
| <a id="cpu-party-mean-keygen-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-party-mean-keygen | 4.41 s | 4.41 s | 4.41 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-party-mean-offline | 1.24 s | 1.24 s | 1.24 s | median | 35 |
| <a id="cpu-party-mean-online-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-party-mean-online | 14.4 ms | 14.4 ms | 14.4 ms | median | 35 |
| <a id="cpu-party-offline-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-party-offline | 1.28 s | 1.28 s | 1.28 s | median | 35 |
| <a id="cpu-party-online-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-party-online | 14.8 ms | 14.8 ms | 14.8 ms | median | 35 |
| <a id="cpu-party-string-t67-n100-f66-batch32-key-standard-narrow"></a>cpu-party-string | 438 ms | 438 ms | 438 ms | median | 1 |
| <a id="in-bytes-batch-t67-n100-f66-batch32-key-standard-narrow"></a>in-bytes-batch | 63.4 MB | 63.4 MB | 63.4 MB | mean | 2 |
| <a id="in-bytes-keygen-t67-n100-f66-batch32-key-standard-narrow"></a>in-bytes-keygen | 19.5 MB | 19.5 MB | 19.5 MB | mean | 1 |
| <a id="in-bytes-later-t67-n100-f66-batch32-key-standard-narrow"></a>in-bytes-later | 3.63 MB | 3.63 MB | 3.63 MB | mean | 35 |
| <a id="in-bytes-offline-t67-n100-f66-batch32-key-standard-narrow"></a>in-bytes-offline | 3.63 MB | 3.63 MB | 3.63 MB | mean | 35 |
| <a id="in-bytes-online-t67-n100-f66-batch32-key-standard-narrow"></a>in-bytes-online | 7.92 kB | 7.92 kB | 7.92 kB | mean | 35 |
| <a id="rounds-keygen-t67-n100-f66-batch32-key-standard-narrow"></a>rounds-keygen | 31 | 31 | 31 | mean | 1 |
| <a id="rounds-offline-t67-n100-f66-batch32-key-standard-narrow"></a>rounds-offline | 20 | 20 | 20 | mean | 2 |
| <a id="rounds-online-t67-n100-f66-batch32-key-standard-narrow"></a>rounds-online | 7.31 | 7.31 | 7.31 | mean | 35 |
| <a id="store-t67-n100-f66-batch32-key-standard-narrow"></a>store | 205 kB | 205 kB | 205 kB | mean | 1 |
| <a id="store-pool-t67-n100-f66-batch32-key-standard-narrow"></a>store-pool | 4.87 MB | 4.87 MB | 4.87 MB | mean | 1 |
| <a id="table-bytes-t67-n100-f66-batch32-key-standard-narrow"></a>table-bytes | 300 MB | 300 MB | 300 MB | mean | 1 |
| <a id="verify-bytes-t67-n100-f66-batch32-key-standard-narrow"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66-batch32-key-standard-narrow"></a>verify-time | 189 µs | 188 µs | 189 µs | median | 992 |
| <a id="void-t67-n100-f66-batch32-key-standard-narrow"></a>void | 0 | 0 | 0 | mean | 64 |
| <a id="wall-t67-n100-f66-batch32-key-standard-narrow"></a>wall | 1.91 s | 1.91 s | 1.91 s | median | 35 |
| <a id="wall-first-t67-n100-f66-batch32-key-standard-narrow"></a>wall-first | 33.4 s | 33.4 s | 33.4 s | median | 1 |
| <a id="wall-keygen-t67-n100-f66-batch32-key-standard-narrow"></a>wall-keygen | 7.14 s | 7.14 s | 7.14 s | median | 1 |
| <a id="wall-offline-t67-n100-f66-batch32-key-standard-narrow"></a>wall-offline | 1.88 s | 1.88 s | 1.88 s | median | 35 |
| <a id="wall-online-t67-n100-f66-batch32-key-standard-narrow"></a>wall-online | 30.9 ms | 30.9 ms | 30.9 ms | median | 35 |

<a id="t67-n100-f66-batch4-key-lopsided"></a>

## t = 67, n = 100, f = 66, batch = 4, key = lopsided

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f66-batch4-key-lopsided"></a>accept | 0.25 | 0.25 | 0.25 | mean | 4 |
| <a id="bytes-batch-t67-n100-f66-batch4-key-lopsided"></a>bytes-batch | 11.4 MB | 11.4 MB | 11.4 MB | mean | 1 |
| <a id="bytes-first-t67-n100-f66-batch4-key-lopsided"></a>bytes-first | 11.4 MB | 11.4 MB | 11.4 MB | mean | 1 |
| <a id="bytes-keygen-t67-n100-f66-batch4-key-lopsided"></a>bytes-keygen | 8.74 MB | 8.74 MB | 8.74 MB | mean | 1 |
| <a id="bytes-later-t67-n100-f66-batch4-key-lopsided"></a>bytes-later | 11.5 MB | 11.5 MB | 11.5 MB | mean | 1 |
| <a id="bytes-offline-t67-n100-f66-batch4-key-lopsided"></a>bytes-offline | 11.4 MB | 11.4 MB | 11.4 MB | mean | 1 |
| <a id="bytes-online-t67-n100-f66-batch4-key-lopsided"></a>bytes-online | 45.1 kB | 45.1 kB | 45.1 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t67-n100-f66-batch4-key-lopsided"></a>coordinator-bytes-keygen | 1.94 GB | 1.94 GB | 1.94 GB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f66-batch4-key-lopsided"></a>coordinator-bytes-later | 1.17 GB | 1.17 GB | 1.17 GB | mean | 1 |
| <a id="coordinator-bytes-offline-t67-n100-f66-batch4-key-lopsided"></a>coordinator-bytes-offline | 1.17 GB | 1.17 GB | 1.17 GB | mean | 1 |
| <a id="coordinator-bytes-online-t67-n100-f66-batch4-key-lopsided"></a>coordinator-bytes-online | 1.16 MB | 1.16 MB | 1.16 MB | mean | 1 |
| <a id="cpu-coordinator-t67-n100-f66-batch4-key-lopsided"></a>cpu-coordinator | 1.75 s | 1.75 s | 1.75 s | median | 1 |
| <a id="cpu-coordinator-batch-t67-n100-f66-batch4-key-lopsided"></a>cpu-coordinator-batch | 1.74 s | 1.74 s | 1.74 s | median | 1 |
| <a id="cpu-coordinator-keygen-t67-n100-f66-batch4-key-lopsided"></a>cpu-coordinator-keygen | 2.37 s | 2.37 s | 2.37 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f66-batch4-key-lopsided"></a>cpu-coordinator-offline | 1.74 s | 1.74 s | 1.74 s | median | 1 |
| <a id="cpu-coordinator-online-t67-n100-f66-batch4-key-lopsided"></a>cpu-coordinator-online | 17.9 ms | 17.9 ms | 17.9 ms | median | 1 |
| <a id="cpu-party-t67-n100-f66-batch4-key-lopsided"></a>cpu-party | 5.69 s | 5.69 s | 5.69 s | median | 1 |
| <a id="cpu-party-batch-t67-n100-f66-batch4-key-lopsided"></a>cpu-party-batch | 5.32 s | 5.32 s | 5.32 s | median | 1 |
| <a id="cpu-party-keygen-t67-n100-f66-batch4-key-lopsided"></a>cpu-party-keygen | 4.69 s | 4.69 s | 4.69 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f66-batch4-key-lopsided"></a>cpu-party-mean | 5.55 s | 5.55 s | 5.55 s | median | 1 |
| <a id="cpu-party-mean-keygen-t67-n100-f66-batch4-key-lopsided"></a>cpu-party-mean-keygen | 4.54 s | 4.54 s | 4.54 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f66-batch4-key-lopsided"></a>cpu-party-mean-offline | 5.52 s | 5.52 s | 5.52 s | median | 1 |
| <a id="cpu-party-mean-online-t67-n100-f66-batch4-key-lopsided"></a>cpu-party-mean-online | 31.1 ms | 31.1 ms | 31.1 ms | median | 1 |
| <a id="cpu-party-offline-t67-n100-f66-batch4-key-lopsided"></a>cpu-party-offline | 5.66 s | 5.66 s | 5.66 s | median | 1 |
| <a id="cpu-party-online-t67-n100-f66-batch4-key-lopsided"></a>cpu-party-online | 31.4 ms | 31.4 ms | 31.4 ms | median | 1 |
| <a id="cpu-party-string-t67-n100-f66-batch4-key-lopsided"></a>cpu-party-string | 336 ms | 336 ms | 336 ms | median | 1 |
| <a id="in-bytes-batch-t67-n100-f66-batch4-key-lopsided"></a>in-bytes-batch | 17.5 MB | 17.5 MB | 17.5 MB | mean | 1 |
| <a id="in-bytes-keygen-t67-n100-f66-batch4-key-lopsided"></a>in-bytes-keygen | 19.5 MB | 19.5 MB | 19.5 MB | mean | 1 |
| <a id="in-bytes-later-t67-n100-f66-batch4-key-lopsided"></a>in-bytes-later | 17.5 MB | 17.5 MB | 17.5 MB | mean | 1 |
| <a id="in-bytes-offline-t67-n100-f66-batch4-key-lopsided"></a>in-bytes-offline | 17.5 MB | 17.5 MB | 17.5 MB | mean | 1 |
| <a id="in-bytes-online-t67-n100-f66-batch4-key-lopsided"></a>in-bytes-online | 17.3 kB | 17.3 kB | 17.3 kB | mean | 1 |
| <a id="rounds-keygen-t67-n100-f66-batch4-key-lopsided"></a>rounds-keygen | 31 | 31 | 31 | mean | 1 |
| <a id="rounds-offline-t67-n100-f66-batch4-key-lopsided"></a>rounds-offline | 20 | 20 | 20 | mean | 1 |
| <a id="rounds-online-t67-n100-f66-batch4-key-lopsided"></a>rounds-online | 16 | 16 | 16 | mean | 1 |
| <a id="store-t67-n100-f66-batch4-key-lopsided"></a>store | 205 kB | 205 kB | 205 kB | mean | 1 |
| <a id="store-pool-t67-n100-f66-batch4-key-lopsided"></a>store-pool | 628 kB | 628 kB | 628 kB | mean | 1 |
| <a id="table-bytes-t67-n100-f66-batch4-key-lopsided"></a>table-bytes | 225 MB | 225 MB | 225 MB | mean | 1 |
| <a id="verify-bytes-t67-n100-f66-batch4-key-lopsided"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66-batch4-key-lopsided"></a>verify-time | 188 µs | 188 µs | 188 µs | median | 992 |
| <a id="void-t67-n100-f66-batch4-key-lopsided"></a>void | 0 | 0 | 0 | mean | 4 |
| <a id="wall-t67-n100-f66-batch4-key-lopsided"></a>wall | 7.62 s | 7.62 s | 7.62 s | median | 1 |
| <a id="wall-first-t67-n100-f66-batch4-key-lopsided"></a>wall-first | 7.6 s | 7.6 s | 7.6 s | median | 1 |
| <a id="wall-keygen-t67-n100-f66-batch4-key-lopsided"></a>wall-keygen | 7.28 s | 7.28 s | 7.28 s | median | 1 |
| <a id="wall-offline-t67-n100-f66-batch4-key-lopsided"></a>wall-offline | 7.57 s | 7.57 s | 7.57 s | median | 1 |
| <a id="wall-online-t67-n100-f66-batch4-key-lopsided"></a>wall-online | 50 ms | 50 ms | 50 ms | median | 1 |

<a id="t67-n100-f66-batch4-key-standard"></a>

## t = 67, n = 100, f = 66, batch = 4, key = standard

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f66-batch4-key-standard"></a>accept | 0.25 | 0.25 | 0.25 | mean | 4 |
| <a id="bytes-batch-t67-n100-f66-batch4-key-standard"></a>bytes-batch | 11.4 MB | 11.4 MB | 11.4 MB | mean | 1 |
| <a id="bytes-first-t67-n100-f66-batch4-key-standard"></a>bytes-first | 11.5 MB | 11.5 MB | 11.5 MB | mean | 1 |
| <a id="bytes-keygen-t67-n100-f66-batch4-key-standard"></a>bytes-keygen | 8.7 MB | 8.7 MB | 8.7 MB | mean | 1 |
| <a id="bytes-later-t67-n100-f66-batch4-key-standard"></a>bytes-later | 11.5 MB | 11.5 MB | 11.5 MB | mean | 1 |
| <a id="bytes-offline-t67-n100-f66-batch4-key-standard"></a>bytes-offline | 11.4 MB | 11.4 MB | 11.4 MB | mean | 1 |
| <a id="bytes-online-t67-n100-f66-batch4-key-standard"></a>bytes-online | 45.1 kB | 45.1 kB | 45.1 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t67-n100-f66-batch4-key-standard"></a>coordinator-bytes-keygen | 1.94 GB | 1.94 GB | 1.94 GB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f66-batch4-key-standard"></a>coordinator-bytes-later | 1.17 GB | 1.17 GB | 1.17 GB | mean | 1 |
| <a id="coordinator-bytes-offline-t67-n100-f66-batch4-key-standard"></a>coordinator-bytes-offline | 1.17 GB | 1.17 GB | 1.17 GB | mean | 1 |
| <a id="coordinator-bytes-online-t67-n100-f66-batch4-key-standard"></a>coordinator-bytes-online | 1.16 MB | 1.16 MB | 1.16 MB | mean | 1 |
| <a id="cpu-coordinator-t67-n100-f66-batch4-key-standard"></a>cpu-coordinator | 1.73 s | 1.73 s | 1.73 s | median | 1 |
| <a id="cpu-coordinator-batch-t67-n100-f66-batch4-key-standard"></a>cpu-coordinator-batch | 1.72 s | 1.72 s | 1.72 s | median | 1 |
| <a id="cpu-coordinator-keygen-t67-n100-f66-batch4-key-standard"></a>cpu-coordinator-keygen | 2.36 s | 2.36 s | 2.36 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f66-batch4-key-standard"></a>cpu-coordinator-offline | 1.72 s | 1.72 s | 1.72 s | median | 1 |
| <a id="cpu-coordinator-online-t67-n100-f66-batch4-key-standard"></a>cpu-coordinator-online | 17.8 ms | 17.8 ms | 17.8 ms | median | 1 |
| <a id="cpu-party-t67-n100-f66-batch4-key-standard"></a>cpu-party | 5.69 s | 5.69 s | 5.69 s | median | 1 |
| <a id="cpu-party-batch-t67-n100-f66-batch4-key-standard"></a>cpu-party-batch | 5.35 s | 5.35 s | 5.35 s | median | 1 |
| <a id="cpu-party-keygen-t67-n100-f66-batch4-key-standard"></a>cpu-party-keygen | 4.57 s | 4.57 s | 4.57 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f66-batch4-key-standard"></a>cpu-party-mean | 5.54 s | 5.54 s | 5.54 s | median | 1 |
| <a id="cpu-party-mean-keygen-t67-n100-f66-batch4-key-standard"></a>cpu-party-mean-keygen | 4.47 s | 4.47 s | 4.47 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f66-batch4-key-standard"></a>cpu-party-mean-offline | 5.5 s | 5.5 s | 5.5 s | median | 1 |
| <a id="cpu-party-mean-online-t67-n100-f66-batch4-key-standard"></a>cpu-party-mean-online | 31.2 ms | 31.2 ms | 31.2 ms | median | 1 |
| <a id="cpu-party-offline-t67-n100-f66-batch4-key-standard"></a>cpu-party-offline | 5.66 s | 5.66 s | 5.66 s | median | 1 |
| <a id="cpu-party-online-t67-n100-f66-batch4-key-standard"></a>cpu-party-online | 40.9 ms | 40.9 ms | 40.9 ms | median | 1 |
| <a id="cpu-party-string-t67-n100-f66-batch4-key-standard"></a>cpu-party-string | 313 ms | 313 ms | 313 ms | median | 1 |
| <a id="in-bytes-batch-t67-n100-f66-batch4-key-standard"></a>in-bytes-batch | 17.5 MB | 17.5 MB | 17.5 MB | mean | 1 |
| <a id="in-bytes-keygen-t67-n100-f66-batch4-key-standard"></a>in-bytes-keygen | 19.5 MB | 19.5 MB | 19.5 MB | mean | 1 |
| <a id="in-bytes-later-t67-n100-f66-batch4-key-standard"></a>in-bytes-later | 17.5 MB | 17.5 MB | 17.5 MB | mean | 1 |
| <a id="in-bytes-offline-t67-n100-f66-batch4-key-standard"></a>in-bytes-offline | 17.5 MB | 17.5 MB | 17.5 MB | mean | 1 |
| <a id="in-bytes-online-t67-n100-f66-batch4-key-standard"></a>in-bytes-online | 17.3 kB | 17.3 kB | 17.3 kB | mean | 1 |
| <a id="rounds-keygen-t67-n100-f66-batch4-key-standard"></a>rounds-keygen | 31 | 31 | 31 | mean | 1 |
| <a id="rounds-offline-t67-n100-f66-batch4-key-standard"></a>rounds-offline | 20 | 20 | 20 | mean | 1 |
| <a id="rounds-online-t67-n100-f66-batch4-key-standard"></a>rounds-online | 16 | 16 | 16 | mean | 1 |
| <a id="store-t67-n100-f66-batch4-key-standard"></a>store | 205 kB | 205 kB | 205 kB | mean | 1 |
| <a id="store-pool-t67-n100-f66-batch4-key-standard"></a>store-pool | 628 kB | 628 kB | 628 kB | mean | 1 |
| <a id="table-bytes-t67-n100-f66-batch4-key-standard"></a>table-bytes | 225 MB | 225 MB | 225 MB | mean | 1 |
| <a id="verify-bytes-t67-n100-f66-batch4-key-standard"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66-batch4-key-standard"></a>verify-time | 188 µs | 188 µs | 188 µs | median | 992 |
| <a id="void-t67-n100-f66-batch4-key-standard"></a>void | 0 | 0 | 0 | mean | 4 |
| <a id="wall-t67-n100-f66-batch4-key-standard"></a>wall | 7.57 s | 7.57 s | 7.57 s | median | 1 |
| <a id="wall-first-t67-n100-f66-batch4-key-standard"></a>wall-first | 7.57 s | 7.57 s | 7.57 s | median | 1 |
| <a id="wall-keygen-t67-n100-f66-batch4-key-standard"></a>wall-keygen | 7.02 s | 7.02 s | 7.02 s | median | 1 |
| <a id="wall-offline-t67-n100-f66-batch4-key-standard"></a>wall-offline | 7.51 s | 7.51 s | 7.51 s | median | 1 |
| <a id="wall-online-t67-n100-f66-batch4-key-standard"></a>wall-online | 59.5 ms | 59.5 ms | 59.5 ms | median | 1 |

<a id="t67-n100-f66-batch4-key-standard-narrow"></a>

## t = 67, n = 100, f = 66, batch = 4, key = standard-narrow

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f66-batch4-key-standard-narrow"></a>accept | 0.5 | 0.5 | 0.5 | mean | 4 |
| <a id="bytes-batch-t67-n100-f66-batch4-key-standard-narrow"></a>bytes-batch | 11.4 MB | 11.4 MB | 11.4 MB | mean | 1 |
| <a id="bytes-first-t67-n100-f66-batch4-key-standard-narrow"></a>bytes-first | 11.4 MB | 11.4 MB | 11.4 MB | mean | 1 |
| <a id="bytes-keygen-t67-n100-f66-batch4-key-standard-narrow"></a>bytes-keygen | 8.7 MB | 8.7 MB | 8.7 MB | mean | 1 |
| <a id="bytes-later-t67-n100-f66-batch4-key-standard-narrow"></a>bytes-later | 5.73 MB | 5.73 MB | 5.73 MB | mean | 2 |
| <a id="bytes-offline-t67-n100-f66-batch4-key-standard-narrow"></a>bytes-offline | 5.7 MB | 5.7 MB | 5.7 MB | mean | 2 |
| <a id="bytes-online-t67-n100-f66-batch4-key-standard-narrow"></a>bytes-online | 22.6 kB | 22.6 kB | 22.6 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t67-n100-f66-batch4-key-standard-narrow"></a>coordinator-bytes-keygen | 1.94 GB | 1.94 GB | 1.94 GB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f66-batch4-key-standard-narrow"></a>coordinator-bytes-later | 585 MB | 585 MB | 585 MB | mean | 2 |
| <a id="coordinator-bytes-offline-t67-n100-f66-batch4-key-standard-narrow"></a>coordinator-bytes-offline | 584 MB | 584 MB | 584 MB | mean | 2 |
| <a id="coordinator-bytes-online-t67-n100-f66-batch4-key-standard-narrow"></a>coordinator-bytes-online | 580 kB | 580 kB | 580 kB | mean | 2 |
| <a id="cpu-coordinator-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-coordinator | 898 ms | 898 ms | 898 ms | median | 2 |
| <a id="cpu-coordinator-batch-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-coordinator-batch | 1.78 s | 1.78 s | 1.78 s | median | 1 |
| <a id="cpu-coordinator-keygen-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-coordinator-keygen | 2.46 s | 2.46 s | 2.46 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-coordinator-offline | 888 ms | 888 ms | 888 ms | median | 2 |
| <a id="cpu-coordinator-online-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-coordinator-online | 9.57 ms | 9.57 ms | 9.57 ms | median | 2 |
| <a id="cpu-party-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-party | 2.93 s | 2.93 s | 2.93 s | median | 2 |
| <a id="cpu-party-batch-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-party-batch | 5.47 s | 5.47 s | 5.47 s | median | 1 |
| <a id="cpu-party-keygen-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-party-keygen | 4.61 s | 4.61 s | 4.61 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-party-mean | 2.81 s | 2.81 s | 2.81 s | median | 2 |
| <a id="cpu-party-mean-keygen-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-party-mean-keygen | 4.49 s | 4.49 s | 4.49 s | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-party-mean-offline | 2.8 s | 2.8 s | 2.8 s | median | 2 |
| <a id="cpu-party-mean-online-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-party-mean-online | 15.8 ms | 15.8 ms | 15.8 ms | median | 2 |
| <a id="cpu-party-offline-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-party-offline | 2.92 s | 2.92 s | 2.92 s | median | 2 |
| <a id="cpu-party-online-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-party-online | 16.6 ms | 16.6 ms | 16.6 ms | median | 2 |
| <a id="cpu-party-string-t67-n100-f66-batch4-key-standard-narrow"></a>cpu-party-string | 359 ms | 359 ms | 359 ms | median | 1 |
| <a id="in-bytes-batch-t67-n100-f66-batch4-key-standard-narrow"></a>in-bytes-batch | 17.5 MB | 17.5 MB | 17.5 MB | mean | 1 |
| <a id="in-bytes-keygen-t67-n100-f66-batch4-key-standard-narrow"></a>in-bytes-keygen | 19.5 MB | 19.5 MB | 19.5 MB | mean | 1 |
| <a id="in-bytes-later-t67-n100-f66-batch4-key-standard-narrow"></a>in-bytes-later | 8.76 MB | 8.76 MB | 8.76 MB | mean | 2 |
| <a id="in-bytes-offline-t67-n100-f66-batch4-key-standard-narrow"></a>in-bytes-offline | 8.75 MB | 8.75 MB | 8.75 MB | mean | 2 |
| <a id="in-bytes-online-t67-n100-f66-batch4-key-standard-narrow"></a>in-bytes-online | 8.66 kB | 8.66 kB | 8.66 kB | mean | 2 |
| <a id="rounds-keygen-t67-n100-f66-batch4-key-standard-narrow"></a>rounds-keygen | 31 | 31 | 31 | mean | 1 |
| <a id="rounds-offline-t67-n100-f66-batch4-key-standard-narrow"></a>rounds-offline | 20 | 20 | 20 | mean | 1 |
| <a id="rounds-online-t67-n100-f66-batch4-key-standard-narrow"></a>rounds-online | 8 | 8 | 8 | mean | 2 |
| <a id="store-t67-n100-f66-batch4-key-standard-narrow"></a>store | 205 kB | 205 kB | 205 kB | mean | 1 |
| <a id="store-pool-t67-n100-f66-batch4-key-standard-narrow"></a>store-pool | 628 kB | 628 kB | 628 kB | mean | 1 |
| <a id="table-bytes-t67-n100-f66-batch4-key-standard-narrow"></a>table-bytes | 225 MB | 225 MB | 225 MB | mean | 1 |
| <a id="verify-bytes-t67-n100-f66-batch4-key-standard-narrow"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t67-n100-f66-batch4-key-standard-narrow"></a>verify-time | 189 µs | 188 µs | 190 µs | median | 992 |
| <a id="void-t67-n100-f66-batch4-key-standard-narrow"></a>void | 0 | 0 | 0 | mean | 4 |
| <a id="wall-t67-n100-f66-batch4-key-standard-narrow"></a>wall | 3.99 s | 3.99 s | 3.99 s | median | 2 |
| <a id="wall-first-t67-n100-f66-batch4-key-standard-narrow"></a>wall-first | 7.96 s | 7.96 s | 7.96 s | median | 1 |
| <a id="wall-keygen-t67-n100-f66-batch4-key-standard-narrow"></a>wall-keygen | 7.29 s | 7.29 s | 7.29 s | median | 1 |
| <a id="wall-offline-t67-n100-f66-batch4-key-standard-narrow"></a>wall-offline | 3.96 s | 3.96 s | 3.96 s | median | 2 |
| <a id="wall-online-t67-n100-f66-batch4-key-standard-narrow"></a>wall-online | 27.6 ms | 27.6 ms | 27.6 ms | median | 2 |
