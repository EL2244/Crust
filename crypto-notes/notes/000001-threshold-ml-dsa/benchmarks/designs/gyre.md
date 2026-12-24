# Measured costs: Majority Gyre

A batch lists up to T + f parties, excluding those that were identified or silent. Under faults, the rows on an attempt and rounds-offline come from the batches that list no faulty party. At 3 of 5 the rows cpu-party-mean-keygen and cpu-party-mean-reshare omit the party that the batch does not list, which acts there as a newcomer. See the [page](../../ideas/test-opened/gyre.md), [specification](../../specs/gyre.md), [gyre](../../code/gyre).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *at once*: attempts signed in the same rounds (above 1, accept counts signatures over all attempts spent).

Costs of this design: *store-pool*: the ready attempts of one batch, which a member keeps in memory, at 4 bytes a value; *store-proof*: the proof of a move with its task, which holds both records; parties keep it after a resharing, and at 3 of 5 also after key generation; *bytes-attempt*: bytes sent for one attempt; *bytes-fault*: bytes sent ahead of the message in all batches that failed or listed a faulty party; *rounds-fault*: their rounds ahead of the message; *cpu-party-fault*: this work at the busiest party; *cpu-coordinator-fault*: this work at the coordinator; *attempts-fault*: the attempts that they locked.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh gyre 3-of-4 3-of-5 7-of-10` | measured, 8 | `749216375a63` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh gyre 17-of-25` | measured, 8 | `749216375a63` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh gyre 67-of-100` | measured, 8 | `749216375a63` |

<a id="t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>

## t = 3, n = 4, f = 1, batch = 32, faults = f send false shares, signatures = 20, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>accept | 0.156 | 0.156 | 0.156 | mean | 160 |
| <a id="attempts-fault-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>attempts-fault | 32 | 32 | 32 | mean | 1 |
| <a id="bytes-attempt-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-attempt | 399 kB | 399 kB | 399 kB | mean | 128 |
| <a id="bytes-fault-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-fault | 13.8 MB | 13.8 MB | 13.8 MB | mean | 1 |
| <a id="bytes-first-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-first | 13.8 MB | 13.8 MB | 13.8 MB | mean | 1 |
| <a id="bytes-later-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-later | 2.66 MB | 2.66 MB | 2.66 MB | mean | 25 |
| <a id="bytes-offline-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-offline | 2.6 MB | 2.6 MB | 2.6 MB | mean | 25 |
| <a id="bytes-online-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-online | 60.3 kB | 60.3 kB | 60.3 kB | mean | 25 |
| <a id="coordinator-bytes-later-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>coordinator-bytes-later | 9.04 MB | 9.04 MB | 9.04 MB | mean | 25 |
| <a id="coordinator-bytes-offline-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>coordinator-bytes-offline | 8.87 MB | 8.87 MB | 8.87 MB | mean | 25 |
| <a id="coordinator-bytes-online-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>coordinator-bytes-online | 172 kB | 172 kB | 172 kB | mean | 25 |
| <a id="cpu-coordinator-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator | 125 ms | 125 ms | 125 ms | median | 25 |
| <a id="cpu-coordinator-attempt-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-attempt | 18.8 ms | 18.8 ms | 18.8 ms | median | 128 |
| <a id="cpu-coordinator-fault-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-fault | 672 ms | 672 ms | 672 ms | median | 1 |
| <a id="cpu-coordinator-offline-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-offline | 123 ms | 123 ms | 123 ms | median | 25 |
| <a id="cpu-coordinator-online-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-online | 1.72 ms | 1.72 ms | 1.72 ms | median | 25 |
| <a id="cpu-party-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party | 241 ms | 241 ms | 241 ms | median | 25 |
| <a id="cpu-party-attempt-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-attempt | 37.4 ms | 37.4 ms | 37.4 ms | median | 128 |
| <a id="cpu-party-fault-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-fault | 1.24 s | 1.24 s | 1.24 s | median | 1 |
| <a id="cpu-party-mean-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-mean | 240 ms | 240 ms | 240 ms | median | 25 |
| <a id="cpu-party-mean-offline-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-mean-offline | 238 ms | 238 ms | 238 ms | median | 25 |
| <a id="cpu-party-mean-online-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-mean-online | 1.64 ms | 1.64 ms | 1.64 ms | median | 25 |
| <a id="cpu-party-offline-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-offline | 239 ms | 239 ms | 239 ms | median | 25 |
| <a id="cpu-party-online-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-online | 1.66 ms | 1.66 ms | 1.66 ms | median | 25 |
| <a id="in-bytes-later-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>in-bytes-later | 2.79 MB | 2.79 MB | 2.79 MB | mean | 25 |
| <a id="in-bytes-offline-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>in-bytes-offline | 2.73 MB | 2.73 MB | 2.73 MB | mean | 25 |
| <a id="in-bytes-online-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>in-bytes-online | 57.3 kB | 57.3 kB | 57.3 kB | mean | 25 |
| <a id="rounds-fault-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>rounds-fault | 21 | 21 | 21 | mean | 1 |
| <a id="rounds-offline-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>rounds-online | 15 | 15 | 15 | mean | 25 |
| <a id="store-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>store | 48.4 kB | 48.4 kB | 48.4 kB | mean | 1 |
| <a id="store-pool-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="wall-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall | 372 ms | 372 ms | 372 ms | median | 25 |
| <a id="wall-first-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall-first | 1.93 s | 1.93 s | 1.93 s | median | 1 |
| <a id="wall-offline-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall-offline | 369 ms | 369 ms | 369 ms | median | 25 |
| <a id="wall-online-t3-n4-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall-online | 3.46 ms | 3.46 ms | 3.46 ms | median | 25 |

<a id="t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>

## t = 3, n = 4, f = 1, batch = 32, faults = f silent, signatures = 20, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>accept | 0.156 | 0.156 | 0.156 | mean | 160 |
| <a id="attempts-fault-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>attempts-fault | 32 | 32 | 32 | mean | 1 |
| <a id="bytes-attempt-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-attempt | 399 kB | 399 kB | 399 kB | mean | 128 |
| <a id="bytes-fault-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-fault | 20.9 MB | 20.9 MB | 20.9 MB | mean | 1 |
| <a id="bytes-first-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-first | 21 MB | 21 MB | 21 MB | mean | 1 |
| <a id="bytes-later-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-later | 2.94 MB | 2.94 MB | 2.94 MB | mean | 25 |
| <a id="bytes-offline-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-offline | 2.88 MB | 2.88 MB | 2.88 MB | mean | 25 |
| <a id="bytes-online-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-online | 60.3 kB | 60.3 kB | 60.3 kB | mean | 25 |
| <a id="coordinator-bytes-later-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>coordinator-bytes-later | 8.53 MB | 8.53 MB | 8.53 MB | mean | 25 |
| <a id="coordinator-bytes-offline-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>coordinator-bytes-offline | 8.36 MB | 8.36 MB | 8.36 MB | mean | 25 |
| <a id="coordinator-bytes-online-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>coordinator-bytes-online | 172 kB | 172 kB | 172 kB | mean | 25 |
| <a id="cpu-coordinator-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator | 130 ms | 130 ms | 130 ms | median | 25 |
| <a id="cpu-coordinator-attempt-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-attempt | 19.4 ms | 19.4 ms | 19.4 ms | median | 128 |
| <a id="cpu-coordinator-fault-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-fault | 717 ms | 717 ms | 717 ms | median | 1 |
| <a id="cpu-coordinator-offline-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-offline | 128 ms | 128 ms | 128 ms | median | 25 |
| <a id="cpu-coordinator-online-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-online | 1.76 ms | 1.76 ms | 1.76 ms | median | 25 |
| <a id="cpu-party-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party | 243 ms | 243 ms | 243 ms | median | 25 |
| <a id="cpu-party-attempt-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-attempt | 37.4 ms | 37.4 ms | 37.4 ms | median | 128 |
| <a id="cpu-party-fault-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-fault | 1.26 s | 1.26 s | 1.26 s | median | 1 |
| <a id="cpu-party-mean-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-mean | 240 ms | 240 ms | 240 ms | median | 25 |
| <a id="cpu-party-mean-offline-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-mean-offline | 239 ms | 239 ms | 239 ms | median | 25 |
| <a id="cpu-party-mean-online-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-mean-online | 1.63 ms | 1.63 ms | 1.63 ms | median | 25 |
| <a id="cpu-party-offline-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-offline | 241 ms | 241 ms | 241 ms | median | 25 |
| <a id="cpu-party-online-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-online | 1.65 ms | 1.65 ms | 1.65 ms | median | 25 |
| <a id="in-bytes-later-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>in-bytes-later | 2.79 MB | 2.79 MB | 2.79 MB | mean | 25 |
| <a id="in-bytes-offline-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>in-bytes-offline | 2.73 MB | 2.73 MB | 2.73 MB | mean | 25 |
| <a id="in-bytes-online-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>in-bytes-online | 57.3 kB | 57.3 kB | 57.3 kB | mean | 25 |
| <a id="rounds-fault-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>rounds-fault | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>rounds-online | 15 | 15 | 15 | mean | 25 |
| <a id="store-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>store | 48.4 kB | 48.4 kB | 48.4 kB | mean | 1 |
| <a id="store-pool-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="wall-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>wall | 379 ms | 379 ms | 379 ms | median | 25 |
| <a id="wall-first-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>wall-first | 2 s | 2 s | 2 s | median | 1 |
| <a id="wall-offline-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>wall-offline | 376 ms | 376 ms | 376 ms | median | 25 |
| <a id="wall-online-t3-n4-f1-batch32-faults-f-silent-signatures20-at-once1"></a>wall-online | 3.46 ms | 3.46 ms | 3.46 ms | median | 25 |

<a id="t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>

## t = 3, n = 4, f = 1, batch = 32, faults = f spoil a batch each, signatures = 20, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>accept | 0.188 | 0.188 | 0.188 | mean | 128 |
| <a id="attempts-fault-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>attempts-fault | 0 | 0 | 0 | mean | 1 |
| <a id="bytes-attempt-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-attempt | 399 kB | 399 kB | 399 kB | mean | 128 |
| <a id="bytes-fault-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-fault | 13.8 MB | 13.8 MB | 13.8 MB | mean | 1 |
| <a id="bytes-first-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-first | 26.6 MB | 26.6 MB | 26.6 MB | mean | 1 |
| <a id="bytes-later-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-later | 2.75 MB | 2.75 MB | 2.75 MB | mean | 24 |
| <a id="bytes-offline-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-offline | 2.7 MB | 2.7 MB | 2.7 MB | mean | 24 |
| <a id="bytes-online-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-online | 50.5 kB | 50.5 kB | 50.5 kB | mean | 24 |
| <a id="coordinator-bytes-later-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>coordinator-bytes-later | 9.38 MB | 9.38 MB | 9.38 MB | mean | 24 |
| <a id="coordinator-bytes-offline-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>coordinator-bytes-offline | 9.24 MB | 9.24 MB | 9.24 MB | mean | 24 |
| <a id="coordinator-bytes-online-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>coordinator-bytes-online | 143 kB | 143 kB | 143 kB | mean | 24 |
| <a id="cpu-coordinator-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator | 327 ms | 327 ms | 327 ms | median | 24 |
| <a id="cpu-coordinator-attempt-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-attempt | 18.8 ms | 18.8 ms | 18.8 ms | median | 128 |
| <a id="cpu-coordinator-fault-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-fault | 5.4 s | 5.4 s | 5.4 s | median | 1 |
| <a id="cpu-coordinator-offline-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-offline | 326 ms | 326 ms | 326 ms | median | 24 |
| <a id="cpu-coordinator-online-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-online | 1.46 ms | 1.46 ms | 1.46 ms | median | 24 |
| <a id="cpu-party-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party | 252 ms | 252 ms | 252 ms | median | 24 |
| <a id="cpu-party-attempt-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-attempt | 37.6 ms | 37.6 ms | 37.6 ms | median | 128 |
| <a id="cpu-party-fault-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-fault | 1.24 s | 1.24 s | 1.24 s | median | 1 |
| <a id="cpu-party-mean-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-mean | 250 ms | 250 ms | 250 ms | median | 24 |
| <a id="cpu-party-mean-offline-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-mean-offline | 249 ms | 249 ms | 249 ms | median | 24 |
| <a id="cpu-party-mean-online-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-mean-online | 1.38 ms | 1.38 ms | 1.38 ms | median | 24 |
| <a id="cpu-party-offline-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-offline | 250 ms | 250 ms | 250 ms | median | 24 |
| <a id="cpu-party-online-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-online | 1.4 ms | 1.4 ms | 1.4 ms | median | 24 |
| <a id="in-bytes-later-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>in-bytes-later | 2.89 MB | 2.89 MB | 2.89 MB | mean | 24 |
| <a id="in-bytes-offline-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>in-bytes-offline | 2.84 MB | 2.84 MB | 2.84 MB | mean | 24 |
| <a id="in-bytes-online-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>in-bytes-online | 47.5 kB | 47.5 kB | 47.5 kB | mean | 24 |
| <a id="rounds-fault-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>rounds-fault | 23 | 23 | 23 | mean | 1 |
| <a id="rounds-offline-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>rounds-online | 12.8 | 12.8 | 12.8 | mean | 24 |
| <a id="store-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>store | 48.4 kB | 48.4 kB | 48.4 kB | mean | 1 |
| <a id="store-pool-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="wall-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall | 586 ms | 586 ms | 586 ms | median | 24 |
| <a id="wall-first-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall-first | 8.52 s | 8.52 s | 8.52 s | median | 1 |
| <a id="wall-offline-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall-offline | 583 ms | 583 ms | 583 ms | median | 24 |
| <a id="wall-online-t3-n4-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall-online | 2.93 ms | 2.93 ms | 2.93 ms | median | 24 |

<a id="t3-n4-f1-batch32-at-once1"></a>

## t = 3, n = 4, f = 1, batch = 32, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-batch32-at-once1"></a>accept | 0.219 | 0.208 | 0.229 | mean | 320 |
| <a id="bytes-attempt-t3-n4-f1-batch32-at-once1"></a>bytes-attempt | 431 kB | 431 kB | 431 kB | mean | 320 |
| <a id="bytes-first-t3-n4-f1-batch32-at-once1"></a>bytes-first | 13.8 MB | 13.8 MB | 13.8 MB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-batch32-at-once1"></a>bytes-keygen | 84.8 kB | 84.8 kB | 84.8 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-batch32-at-once1"></a>bytes-later | 2.01 MB | 1.92 MB | 2.12 MB | mean | 70 |
| <a id="bytes-offline-t3-n4-f1-batch32-at-once1"></a>bytes-offline | 1.97 MB | 1.88 MB | 2.07 MB | mean | 70 |
| <a id="bytes-online-t3-n4-f1-batch32-at-once1"></a>bytes-online | 43.9 kB | 42 kB | 46 kB | mean | 70 |
| <a id="bytes-reshare-t3-n4-f1-batch32-at-once1"></a>bytes-reshare | 57.7 kB | 57.7 kB | 57.7 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-batch32-at-once1"></a>coordinator-bytes-keygen | 601 kB | 601 kB | 601 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-batch32-at-once1"></a>coordinator-bytes-later | 9.89 MB | 9.44 MB | 10.4 MB | mean | 70 |
| <a id="coordinator-bytes-offline-t3-n4-f1-batch32-at-once1"></a>coordinator-bytes-offline | 9.72 MB | 9.28 MB | 10.2 MB | mean | 70 |
| <a id="coordinator-bytes-online-t3-n4-f1-batch32-at-once1"></a>coordinator-bytes-online | 164 kB | 157 kB | 173 kB | mean | 70 |
| <a id="coordinator-bytes-reshare-t3-n4-f1-batch32-at-once1"></a>coordinator-bytes-reshare | 626 kB | 626 kB | 626 kB | mean | 3 |
| <a id="cpu-coordinator-t3-n4-f1-batch32-at-once1"></a>cpu-coordinator | 98.8 ms | 98 ms | 102 ms | median | 70 |
| <a id="cpu-coordinator-attempt-t3-n4-f1-batch32-at-once1"></a>cpu-coordinator-attempt | 21.7 ms | 21.3 ms | 22 ms | median | 320 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-batch32-at-once1"></a>cpu-coordinator-keygen | 6.65 ms | 6.35 ms | 6.75 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-batch32-at-once1"></a>cpu-coordinator-offline | 97.2 ms | 96.4 ms | 101 ms | median | 70 |
| <a id="cpu-coordinator-online-t3-n4-f1-batch32-at-once1"></a>cpu-coordinator-online | 1.63 ms | 1.61 ms | 1.67 ms | median | 70 |
| <a id="cpu-coordinator-reshare-t3-n4-f1-batch32-at-once1"></a>cpu-coordinator-reshare | 5.43 ms | 5.42 ms | 5.48 ms | median | 3 |
| <a id="cpu-party-t3-n4-f1-batch32-at-once1"></a>cpu-party | 177 ms | 177 ms | 181 ms | median | 70 |
| <a id="cpu-party-attempt-t3-n4-f1-batch32-at-once1"></a>cpu-party-attempt | 38.4 ms | 38.3 ms | 39.3 ms | median | 320 |
| <a id="cpu-party-keygen-t3-n4-f1-batch32-at-once1"></a>cpu-party-keygen | 11.1 ms | 10.7 ms | 11.9 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-batch32-at-once1"></a>cpu-party-mean | 174 ms | 174 ms | 179 ms | median | 70 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-batch32-at-once1"></a>cpu-party-mean-keygen | 10.6 ms | 10.3 ms | 11.3 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-batch32-at-once1"></a>cpu-party-mean-offline | 173 ms | 173 ms | 178 ms | median | 70 |
| <a id="cpu-party-mean-online-t3-n4-f1-batch32-at-once1"></a>cpu-party-mean-online | 1.19 ms | 1.18 ms | 1.23 ms | median | 70 |
| <a id="cpu-party-mean-reshare-t3-n4-f1-batch32-at-once1"></a>cpu-party-mean-reshare | 14.5 ms | 14.5 ms | 14.7 ms | median | 3 |
| <a id="cpu-party-offline-t3-n4-f1-batch32-at-once1"></a>cpu-party-offline | 176 ms | 176 ms | 180 ms | median | 70 |
| <a id="cpu-party-online-t3-n4-f1-batch32-at-once1"></a>cpu-party-online | 1.23 ms | 1.21 ms | 1.26 ms | median | 70 |
| <a id="cpu-party-reshare-t3-n4-f1-batch32-at-once1"></a>cpu-party-reshare | 15.1 ms | 15.1 ms | 15.4 ms | median | 3 |
| <a id="in-bytes-keygen-t3-n4-f1-batch32-at-once1"></a>in-bytes-keygen | 150 kB | 150 kB | 150 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-batch32-at-once1"></a>in-bytes-later | 2.47 MB | 2.36 MB | 2.6 MB | mean | 70 |
| <a id="in-bytes-offline-t3-n4-f1-batch32-at-once1"></a>in-bytes-offline | 2.43 MB | 2.32 MB | 2.55 MB | mean | 70 |
| <a id="in-bytes-online-t3-n4-f1-batch32-at-once1"></a>in-bytes-online | 41.1 kB | 39.2 kB | 43.1 kB | mean | 70 |
| <a id="in-bytes-reshare-t3-n4-f1-batch32-at-once1"></a>in-bytes-reshare | 157 kB | 157 kB | 157 kB | mean | 3 |
| <a id="rounds-keygen-t3-n4-f1-batch32-at-once1"></a>rounds-keygen | 18 | 18 | 18 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-batch32-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 10 |
| <a id="rounds-online-t3-n4-f1-batch32-at-once1"></a>rounds-online | 11.3 | 10.9 | 11.8 | mean | 70 |
| <a id="rounds-online-p90-t3-n4-f1-batch32-at-once1"></a>rounds-online-p90 | 25.1 | 8.5 | 28 | p90 | 70 |
| <a id="rounds-reshare-t3-n4-f1-batch32-at-once1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t3-n4-f1-batch32-at-once1"></a>store | 48.4 kB | 48.4 kB | 48.4 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-batch32-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="store-proof-t3-n4-f1-batch32-at-once1"></a>store-proof | 104 kB | 104 kB | 104 kB | mean | 3 |
| <a id="wall-t3-n4-f1-batch32-at-once1"></a>wall | 281 ms | 280 ms | 288 ms | median | 70 |
| <a id="wall-first-t3-n4-f1-batch32-at-once1"></a>wall-first | 1.97 s | 1.96 s | 2.07 s | median | 3 |
| <a id="wall-keygen-t3-n4-f1-batch32-at-once1"></a>wall-keygen | 18.5 ms | 17.8 ms | 19.9 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-batch32-at-once1"></a>wall-offline | 278 ms | 277 ms | 285 ms | median | 70 |
| <a id="wall-online-t3-n4-f1-batch32-at-once1"></a>wall-online | 2.9 ms | 2.87 ms | 2.98 ms | median | 70 |
| <a id="wall-online-p90-t3-n4-f1-batch32-at-once1"></a>wall-online-p90 | 6.74 ms | 2.05 ms | 8.63 ms | p90 | 70 |
| <a id="wall-reshare-t3-n4-f1-batch32-at-once1"></a>wall-reshare | 21.5 ms | 21.4 ms | 21.8 ms | median | 3 |

<a id="t3-n4-f1-batch32-at-once4"></a>

## t = 3, n = 4, f = 1, batch = 32, at once = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-batch32-at-once4"></a>accept | 0.156 | 0.156 | 0.156 | mean | 128 |
| <a id="bytes-attempt-t3-n4-f1-batch32-at-once4"></a>bytes-attempt | 431 kB | 431 kB | 431 kB | mean | 128 |
| <a id="bytes-first-t3-n4-f1-batch32-at-once4"></a>bytes-first | 13.8 MB | 13.8 MB | 13.8 MB | mean | 1 |
| <a id="bytes-keygen-t3-n4-f1-batch32-at-once4"></a>bytes-keygen | 84.8 kB | 84.8 kB | 84.8 kB | mean | 1 |
| <a id="bytes-later-t3-n4-f1-batch32-at-once4"></a>bytes-later | 2.82 MB | 2.82 MB | 2.82 MB | mean | 20 |
| <a id="bytes-offline-t3-n4-f1-batch32-at-once4"></a>bytes-offline | 2.76 MB | 2.76 MB | 2.76 MB | mean | 20 |
| <a id="bytes-online-t3-n4-f1-batch32-at-once4"></a>bytes-online | 59.7 kB | 59.7 kB | 59.7 kB | mean | 20 |
| <a id="bytes-reshare-t3-n4-f1-batch32-at-once4"></a>bytes-reshare | 57.7 kB | 57.7 kB | 57.7 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-batch32-at-once4"></a>coordinator-bytes-keygen | 601 kB | 601 kB | 601 kB | mean | 1 |
| <a id="coordinator-bytes-later-t3-n4-f1-batch32-at-once4"></a>coordinator-bytes-later | 13.8 MB | 13.8 MB | 13.8 MB | mean | 20 |
| <a id="coordinator-bytes-offline-t3-n4-f1-batch32-at-once4"></a>coordinator-bytes-offline | 13.6 MB | 13.6 MB | 13.6 MB | mean | 20 |
| <a id="coordinator-bytes-online-t3-n4-f1-batch32-at-once4"></a>coordinator-bytes-online | 206 kB | 206 kB | 206 kB | mean | 20 |
| <a id="coordinator-bytes-reshare-t3-n4-f1-batch32-at-once4"></a>coordinator-bytes-reshare | 626 kB | 626 kB | 626 kB | mean | 1 |
| <a id="cpu-coordinator-t3-n4-f1-batch32-at-once4"></a>cpu-coordinator | 139 ms | 139 ms | 139 ms | median | 20 |
| <a id="cpu-coordinator-attempt-t3-n4-f1-batch32-at-once4"></a>cpu-coordinator-attempt | 21.5 ms | 21.5 ms | 21.5 ms | median | 128 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-batch32-at-once4"></a>cpu-coordinator-keygen | 6.12 ms | 6.12 ms | 6.12 ms | median | 1 |
| <a id="cpu-coordinator-offline-t3-n4-f1-batch32-at-once4"></a>cpu-coordinator-offline | 137 ms | 137 ms | 137 ms | median | 20 |
| <a id="cpu-coordinator-online-t3-n4-f1-batch32-at-once4"></a>cpu-coordinator-online | 2.03 ms | 2.03 ms | 2.03 ms | median | 20 |
| <a id="cpu-coordinator-reshare-t3-n4-f1-batch32-at-once4"></a>cpu-coordinator-reshare | 5.57 ms | 5.57 ms | 5.57 ms | median | 1 |
| <a id="cpu-party-t3-n4-f1-batch32-at-once4"></a>cpu-party | 243 ms | 243 ms | 243 ms | median | 20 |
| <a id="cpu-party-attempt-t3-n4-f1-batch32-at-once4"></a>cpu-party-attempt | 37.8 ms | 37.8 ms | 37.8 ms | median | 128 |
| <a id="cpu-party-keygen-t3-n4-f1-batch32-at-once4"></a>cpu-party-keygen | 10.4 ms | 10.4 ms | 10.4 ms | median | 1 |
| <a id="cpu-party-mean-t3-n4-f1-batch32-at-once4"></a>cpu-party-mean | 240 ms | 240 ms | 240 ms | median | 20 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-batch32-at-once4"></a>cpu-party-mean-keygen | 10.2 ms | 10.2 ms | 10.2 ms | median | 1 |
| <a id="cpu-party-mean-offline-t3-n4-f1-batch32-at-once4"></a>cpu-party-mean-offline | 239 ms | 239 ms | 239 ms | median | 20 |
| <a id="cpu-party-mean-online-t3-n4-f1-batch32-at-once4"></a>cpu-party-mean-online | 1.39 ms | 1.39 ms | 1.39 ms | median | 20 |
| <a id="cpu-party-mean-reshare-t3-n4-f1-batch32-at-once4"></a>cpu-party-mean-reshare | 14.5 ms | 14.5 ms | 14.5 ms | median | 1 |
| <a id="cpu-party-offline-t3-n4-f1-batch32-at-once4"></a>cpu-party-offline | 242 ms | 242 ms | 242 ms | median | 20 |
| <a id="cpu-party-online-t3-n4-f1-batch32-at-once4"></a>cpu-party-online | 1.51 ms | 1.51 ms | 1.51 ms | median | 20 |
| <a id="cpu-party-reshare-t3-n4-f1-batch32-at-once4"></a>cpu-party-reshare | 15.5 ms | 15.5 ms | 15.5 ms | median | 1 |
| <a id="in-bytes-keygen-t3-n4-f1-batch32-at-once4"></a>in-bytes-keygen | 150 kB | 150 kB | 150 kB | mean | 1 |
| <a id="in-bytes-later-t3-n4-f1-batch32-at-once4"></a>in-bytes-later | 3.46 MB | 3.46 MB | 3.46 MB | mean | 20 |
| <a id="in-bytes-offline-t3-n4-f1-batch32-at-once4"></a>in-bytes-offline | 3.4 MB | 3.4 MB | 3.4 MB | mean | 20 |
| <a id="in-bytes-online-t3-n4-f1-batch32-at-once4"></a>in-bytes-online | 51.5 kB | 51.5 kB | 51.5 kB | mean | 20 |
| <a id="in-bytes-reshare-t3-n4-f1-batch32-at-once4"></a>in-bytes-reshare | 157 kB | 157 kB | 157 kB | mean | 1 |
| <a id="rounds-keygen-t3-n4-f1-batch32-at-once4"></a>rounds-keygen | 18 | 18 | 18 | mean | 1 |
| <a id="rounds-offline-t3-n4-f1-batch32-at-once4"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t3-n4-f1-batch32-at-once4"></a>rounds-online | 5.4 | 5.4 | 5.4 | mean | 20 |
| <a id="rounds-reshare-t3-n4-f1-batch32-at-once4"></a>rounds-reshare | 9 | 9 | 9 | mean | 1 |
| <a id="store-t3-n4-f1-batch32-at-once4"></a>store | 48.4 kB | 48.4 kB | 48.4 kB | mean | 1 |
| <a id="store-pool-t3-n4-f1-batch32-at-once4"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="store-proof-t3-n4-f1-batch32-at-once4"></a>store-proof | 104 kB | 104 kB | 104 kB | mean | 1 |
| <a id="wall-t3-n4-f1-batch32-at-once4"></a>wall | 388 ms | 388 ms | 388 ms | median | 20 |
| <a id="wall-first-t3-n4-f1-batch32-at-once4"></a>wall-first | 1.94 s | 1.94 s | 1.94 s | median | 1 |
| <a id="wall-keygen-t3-n4-f1-batch32-at-once4"></a>wall-keygen | 17.6 ms | 17.6 ms | 17.6 ms | median | 1 |
| <a id="wall-offline-t3-n4-f1-batch32-at-once4"></a>wall-offline | 384 ms | 384 ms | 384 ms | median | 20 |
| <a id="wall-online-t3-n4-f1-batch32-at-once4"></a>wall-online | 3.6 ms | 3.6 ms | 3.6 ms | median | 20 |
| <a id="wall-reshare-t3-n4-f1-batch32-at-once4"></a>wall-reshare | 22 ms | 22 ms | 22 ms | median | 1 |

<a id="t3-n4-f1-batch32"></a>

## t = 3, n = 4, f = 1, batch = 32

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-t3-n4-f1-batch32"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>

## t = 3, n = 5, f = 1, batch = 32, faults = f send false shares, signatures = 20, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>accept | 0.219 | 0.219 | 0.219 | mean | 96 |
| <a id="attempts-fault-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>attempts-fault | 32 | 32 | 32 | mean | 1 |
| <a id="bytes-attempt-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-attempt | 431 kB | 431 kB | 431 kB | mean | 64 |
| <a id="bytes-fault-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-fault | 13.8 MB | 13.8 MB | 13.8 MB | mean | 1 |
| <a id="bytes-first-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-first | 13.9 MB | 13.9 MB | 13.9 MB | mean | 1 |
| <a id="bytes-later-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-later | 2.01 MB | 2.01 MB | 2.01 MB | mean | 21 |
| <a id="bytes-offline-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-offline | 1.97 MB | 1.97 MB | 1.97 MB | mean | 21 |
| <a id="bytes-online-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-online | 43.9 kB | 43.9 kB | 43.9 kB | mean | 21 |
| <a id="coordinator-bytes-later-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>coordinator-bytes-later | 9.87 MB | 9.87 MB | 9.87 MB | mean | 21 |
| <a id="coordinator-bytes-offline-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>coordinator-bytes-offline | 9.72 MB | 9.72 MB | 9.72 MB | mean | 21 |
| <a id="coordinator-bytes-online-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>coordinator-bytes-online | 150 kB | 150 kB | 150 kB | mean | 21 |
| <a id="cpu-coordinator-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator | 100 ms | 100 ms | 100 ms | median | 21 |
| <a id="cpu-coordinator-attempt-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-attempt | 21.2 ms | 21.2 ms | 21.2 ms | median | 64 |
| <a id="cpu-coordinator-fault-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-fault | 719 ms | 719 ms | 719 ms | median | 1 |
| <a id="cpu-coordinator-offline-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-offline | 98.9 ms | 98.9 ms | 98.9 ms | median | 21 |
| <a id="cpu-coordinator-online-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-online | 1.52 ms | 1.52 ms | 1.52 ms | median | 21 |
| <a id="cpu-party-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party | 172 ms | 172 ms | 172 ms | median | 21 |
| <a id="cpu-party-attempt-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-attempt | 37.9 ms | 37.9 ms | 37.9 ms | median | 64 |
| <a id="cpu-party-fault-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-fault | 1.22 s | 1.22 s | 1.22 s | median | 1 |
| <a id="cpu-party-mean-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-mean | 171 ms | 171 ms | 171 ms | median | 21 |
| <a id="cpu-party-mean-offline-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-mean-offline | 170 ms | 170 ms | 170 ms | median | 21 |
| <a id="cpu-party-mean-online-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-mean-online | 1.2 ms | 1.2 ms | 1.2 ms | median | 21 |
| <a id="cpu-party-offline-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-offline | 171 ms | 171 ms | 171 ms | median | 21 |
| <a id="cpu-party-online-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-online | 1.23 ms | 1.23 ms | 1.23 ms | median | 21 |
| <a id="in-bytes-later-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>in-bytes-later | 2.47 MB | 2.47 MB | 2.47 MB | mean | 21 |
| <a id="in-bytes-offline-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>in-bytes-offline | 2.43 MB | 2.43 MB | 2.43 MB | mean | 21 |
| <a id="in-bytes-online-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>in-bytes-online | 41 kB | 41 kB | 41 kB | mean | 21 |
| <a id="rounds-fault-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>rounds-fault | 21 | 21 | 21 | mean | 1 |
| <a id="rounds-offline-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 2 |
| <a id="rounds-online-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>rounds-online | 11.3 | 11.3 | 11.3 | mean | 21 |
| <a id="store-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>store | 57.2 kB | 57.2 kB | 57.2 kB | mean | 1 |
| <a id="store-pool-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="wall-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall | 278 ms | 278 ms | 278 ms | median | 21 |
| <a id="wall-first-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall-first | 1.96 s | 1.96 s | 1.96 s | median | 1 |
| <a id="wall-offline-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall-offline | 275 ms | 275 ms | 275 ms | median | 21 |
| <a id="wall-online-t3-n5-f1-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall-online | 2.79 ms | 2.79 ms | 2.79 ms | median | 21 |

<a id="t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>

## t = 3, n = 5, f = 1, batch = 32, faults = f silent, signatures = 20, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>accept | 0.219 | 0.219 | 0.219 | mean | 96 |
| <a id="attempts-fault-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>attempts-fault | 32 | 32 | 32 | mean | 1 |
| <a id="bytes-attempt-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-attempt | 431 kB | 431 kB | 431 kB | mean | 64 |
| <a id="bytes-fault-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-fault | 20.9 MB | 20.9 MB | 20.9 MB | mean | 1 |
| <a id="bytes-first-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-first | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="bytes-later-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-later | 2.35 MB | 2.35 MB | 2.35 MB | mean | 21 |
| <a id="bytes-offline-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-offline | 2.31 MB | 2.31 MB | 2.31 MB | mean | 21 |
| <a id="bytes-online-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-online | 43.9 kB | 43.9 kB | 43.9 kB | mean | 21 |
| <a id="coordinator-bytes-later-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>coordinator-bytes-later | 9.27 MB | 9.27 MB | 9.27 MB | mean | 21 |
| <a id="coordinator-bytes-offline-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>coordinator-bytes-offline | 9.12 MB | 9.12 MB | 9.12 MB | mean | 21 |
| <a id="coordinator-bytes-online-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>coordinator-bytes-online | 150 kB | 150 kB | 150 kB | mean | 21 |
| <a id="cpu-coordinator-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator | 99.6 ms | 99.6 ms | 99.6 ms | median | 21 |
| <a id="cpu-coordinator-attempt-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-attempt | 21.2 ms | 21.2 ms | 21.2 ms | median | 64 |
| <a id="cpu-coordinator-fault-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-fault | 706 ms | 706 ms | 706 ms | median | 1 |
| <a id="cpu-coordinator-offline-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-offline | 98.1 ms | 98.1 ms | 98.1 ms | median | 21 |
| <a id="cpu-coordinator-online-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-online | 1.53 ms | 1.53 ms | 1.53 ms | median | 21 |
| <a id="cpu-party-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party | 177 ms | 177 ms | 177 ms | median | 21 |
| <a id="cpu-party-attempt-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-attempt | 37.9 ms | 37.9 ms | 37.9 ms | median | 64 |
| <a id="cpu-party-fault-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-fault | 1.26 s | 1.26 s | 1.26 s | median | 1 |
| <a id="cpu-party-mean-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-mean | 174 ms | 174 ms | 174 ms | median | 21 |
| <a id="cpu-party-mean-offline-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-mean-offline | 173 ms | 173 ms | 173 ms | median | 21 |
| <a id="cpu-party-mean-online-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-mean-online | 1.21 ms | 1.21 ms | 1.21 ms | median | 21 |
| <a id="cpu-party-offline-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-offline | 175 ms | 175 ms | 175 ms | median | 21 |
| <a id="cpu-party-online-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-online | 1.24 ms | 1.24 ms | 1.24 ms | median | 21 |
| <a id="in-bytes-later-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>in-bytes-later | 2.47 MB | 2.47 MB | 2.47 MB | mean | 21 |
| <a id="in-bytes-offline-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>in-bytes-offline | 2.43 MB | 2.43 MB | 2.43 MB | mean | 21 |
| <a id="in-bytes-online-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>in-bytes-online | 41 kB | 41 kB | 41 kB | mean | 21 |
| <a id="rounds-fault-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>rounds-fault | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 2 |
| <a id="rounds-online-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>rounds-online | 11.3 | 11.3 | 11.3 | mean | 21 |
| <a id="store-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>store | 57.2 kB | 57.2 kB | 57.2 kB | mean | 1 |
| <a id="store-pool-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="wall-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>wall | 279 ms | 279 ms | 279 ms | median | 21 |
| <a id="wall-first-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>wall-first | 1.99 s | 1.99 s | 1.99 s | median | 1 |
| <a id="wall-offline-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>wall-offline | 276 ms | 276 ms | 276 ms | median | 21 |
| <a id="wall-online-t3-n5-f1-batch32-faults-f-silent-signatures20-at-once1"></a>wall-online | 2.81 ms | 2.81 ms | 2.81 ms | median | 21 |

<a id="t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>

## t = 3, n = 5, f = 1, batch = 32, faults = f spoil a batch each, signatures = 20, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>accept | 0.24 | 0.24 | 0.24 | mean | 96 |
| <a id="attempts-fault-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>attempts-fault | 0 | 0 | 0 | mean | 1 |
| <a id="bytes-attempt-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-attempt | 431 kB | 431 kB | 431 kB | mean | 96 |
| <a id="bytes-fault-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-fault | 13.8 MB | 13.8 MB | 13.8 MB | mean | 1 |
| <a id="bytes-first-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-first | 27.6 MB | 27.6 MB | 27.6 MB | mean | 1 |
| <a id="bytes-later-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-later | 2.44 MB | 2.44 MB | 2.44 MB | mean | 23 |
| <a id="bytes-offline-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-offline | 2.4 MB | 2.4 MB | 2.4 MB | mean | 23 |
| <a id="bytes-online-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-online | 40.2 kB | 40.2 kB | 40.2 kB | mean | 23 |
| <a id="coordinator-bytes-later-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>coordinator-bytes-later | 12 MB | 12 MB | 12 MB | mean | 23 |
| <a id="coordinator-bytes-offline-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>coordinator-bytes-offline | 11.8 MB | 11.8 MB | 11.8 MB | mean | 23 |
| <a id="coordinator-bytes-online-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>coordinator-bytes-online | 150 kB | 150 kB | 150 kB | mean | 23 |
| <a id="cpu-coordinator-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator | 327 ms | 327 ms | 327 ms | median | 23 |
| <a id="cpu-coordinator-attempt-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-attempt | 21.1 ms | 21.1 ms | 21.1 ms | median | 96 |
| <a id="cpu-coordinator-fault-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-fault | 5.46 s | 5.46 s | 5.46 s | median | 1 |
| <a id="cpu-coordinator-offline-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-offline | 325 ms | 325 ms | 325 ms | median | 23 |
| <a id="cpu-coordinator-online-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-online | 1.49 ms | 1.49 ms | 1.49 ms | median | 23 |
| <a id="cpu-party-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party | 210 ms | 210 ms | 210 ms | median | 23 |
| <a id="cpu-party-attempt-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-attempt | 37.7 ms | 37.7 ms | 37.7 ms | median | 96 |
| <a id="cpu-party-fault-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-fault | 1.22 s | 1.22 s | 1.22 s | median | 1 |
| <a id="cpu-party-mean-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-mean | 209 ms | 209 ms | 209 ms | median | 23 |
| <a id="cpu-party-mean-offline-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-mean-offline | 208 ms | 208 ms | 208 ms | median | 23 |
| <a id="cpu-party-mean-online-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-mean-online | 1.11 ms | 1.11 ms | 1.11 ms | median | 23 |
| <a id="cpu-party-offline-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-offline | 209 ms | 209 ms | 209 ms | median | 23 |
| <a id="cpu-party-online-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-online | 1.13 ms | 1.13 ms | 1.13 ms | median | 23 |
| <a id="in-bytes-later-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>in-bytes-later | 3 MB | 3 MB | 3 MB | mean | 23 |
| <a id="in-bytes-offline-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>in-bytes-offline | 2.96 MB | 2.96 MB | 2.96 MB | mean | 23 |
| <a id="in-bytes-online-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>in-bytes-online | 37.5 kB | 37.5 kB | 37.5 kB | mean | 23 |
| <a id="rounds-fault-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>rounds-fault | 23 | 23 | 23 | mean | 1 |
| <a id="rounds-offline-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 3 |
| <a id="rounds-online-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>rounds-online | 10.5 | 10.5 | 10.5 | mean | 23 |
| <a id="store-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>store | 57.2 kB | 57.2 kB | 57.2 kB | mean | 1 |
| <a id="store-pool-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="wall-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall | 542 ms | 542 ms | 542 ms | median | 23 |
| <a id="wall-first-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall-first | 8.58 s | 8.58 s | 8.58 s | median | 1 |
| <a id="wall-offline-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall-offline | 539 ms | 539 ms | 539 ms | median | 23 |
| <a id="wall-online-t3-n5-f1-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall-online | 2.66 ms | 2.66 ms | 2.66 ms | median | 23 |

<a id="t3-n5-f1-batch32-at-once1"></a>

## t = 3, n = 5, f = 1, batch = 32, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-batch32-at-once1"></a>accept | 0.174 | 0.172 | 0.18 | mean | 384 |
| <a id="bytes-attempt-t3-n5-f1-batch32-at-once1"></a>bytes-attempt | 431 kB | 431 kB | 431 kB | mean | 384 |
| <a id="bytes-first-t3-n5-f1-batch32-at-once1"></a>bytes-first | 13.9 MB | 13.8 MB | 14 MB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f1-batch32-at-once1"></a>bytes-keygen | 148 kB | 148 kB | 148 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f1-batch32-at-once1"></a>bytes-later | 2.53 MB | 2.45 MB | 2.56 MB | mean | 67 |
| <a id="bytes-offline-t3-n5-f1-batch32-at-once1"></a>bytes-offline | 2.47 MB | 2.4 MB | 2.51 MB | mean | 67 |
| <a id="bytes-online-t3-n5-f1-batch32-at-once1"></a>bytes-online | 54.5 kB | 53 kB | 55.3 kB | mean | 67 |
| <a id="bytes-reshare-t3-n5-f1-batch32-at-once1"></a>bytes-reshare | 63 kB | 63 kB | 63 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-batch32-at-once1"></a>coordinator-bytes-keygen | 1.48 MB | 1.48 MB | 1.48 MB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f1-batch32-at-once1"></a>coordinator-bytes-later | 12.4 MB | 12 MB | 12.6 MB | mean | 67 |
| <a id="coordinator-bytes-offline-t3-n5-f1-batch32-at-once1"></a>coordinator-bytes-offline | 12.2 MB | 11.8 MB | 12.4 MB | mean | 67 |
| <a id="coordinator-bytes-online-t3-n5-f1-batch32-at-once1"></a>coordinator-bytes-online | 206 kB | 200 kB | 209 kB | mean | 67 |
| <a id="coordinator-bytes-reshare-t3-n5-f1-batch32-at-once1"></a>coordinator-bytes-reshare | 800 kB | 800 kB | 800 kB | mean | 3 |
| <a id="cpu-coordinator-t3-n5-f1-batch32-at-once1"></a>cpu-coordinator | 123 ms | 121 ms | 126 ms | median | 67 |
| <a id="cpu-coordinator-attempt-t3-n5-f1-batch32-at-once1"></a>cpu-coordinator-attempt | 20.9 ms | 20.9 ms | 21.3 ms | median | 384 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-batch32-at-once1"></a>cpu-coordinator-keygen | 12.3 ms | 12.3 ms | 12.3 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f1-batch32-at-once1"></a>cpu-coordinator-offline | 121 ms | 119 ms | 124 ms | median | 67 |
| <a id="cpu-coordinator-online-t3-n5-f1-batch32-at-once1"></a>cpu-coordinator-online | 2.01 ms | 1.98 ms | 2.05 ms | median | 67 |
| <a id="cpu-coordinator-reshare-t3-n5-f1-batch32-at-once1"></a>cpu-coordinator-reshare | 6.06 ms | 6.03 ms | 6.06 ms | median | 3 |
| <a id="cpu-party-t3-n5-f1-batch32-at-once1"></a>cpu-party | 221 ms | 216 ms | 222 ms | median | 67 |
| <a id="cpu-party-attempt-t3-n5-f1-batch32-at-once1"></a>cpu-party-attempt | 37.7 ms | 37.7 ms | 37.9 ms | median | 384 |
| <a id="cpu-party-keygen-t3-n5-f1-batch32-at-once1"></a>cpu-party-keygen | 27.1 ms | 27.1 ms | 27.2 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f1-batch32-at-once1"></a>cpu-party-mean | 218 ms | 213 ms | 219 ms | median | 67 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-batch32-at-once1"></a>cpu-party-mean-keygen | 26.4 ms | 26.3 ms | 26.5 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f1-batch32-at-once1"></a>cpu-party-mean-offline | 217 ms | 212 ms | 217 ms | median | 67 |
| <a id="cpu-party-mean-online-t3-n5-f1-batch32-at-once1"></a>cpu-party-mean-online | 1.51 ms | 1.51 ms | 1.55 ms | median | 67 |
| <a id="cpu-party-mean-reshare-t3-n5-f1-batch32-at-once1"></a>cpu-party-mean-reshare | 16 ms | 15.9 ms | 16.1 ms | median | 3 |
| <a id="cpu-party-offline-t3-n5-f1-batch32-at-once1"></a>cpu-party-offline | 219 ms | 214 ms | 220 ms | median | 67 |
| <a id="cpu-party-online-t3-n5-f1-batch32-at-once1"></a>cpu-party-online | 1.54 ms | 1.54 ms | 1.8 ms | median | 67 |
| <a id="cpu-party-reshare-t3-n5-f1-batch32-at-once1"></a>cpu-party-reshare | 16.3 ms | 16.2 ms | 16.4 ms | median | 3 |
| <a id="in-bytes-keygen-t3-n5-f1-batch32-at-once1"></a>in-bytes-keygen | 330 kB | 330 kB | 330 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f1-batch32-at-once1"></a>in-bytes-later | 3.1 MB | 3.01 MB | 3.15 MB | mean | 67 |
| <a id="in-bytes-offline-t3-n5-f1-batch32-at-once1"></a>in-bytes-offline | 3.05 MB | 2.96 MB | 3.09 MB | mean | 67 |
| <a id="in-bytes-online-t3-n5-f1-batch32-at-once1"></a>in-bytes-online | 51.5 kB | 50 kB | 52.3 kB | mean | 67 |
| <a id="in-bytes-reshare-t3-n5-f1-batch32-at-once1"></a>in-bytes-reshare | 170 kB | 170 kB | 170 kB | mean | 3 |
| <a id="rounds-keygen-t3-n5-f1-batch32-at-once1"></a>rounds-keygen | 27 | 27 | 27 | mean | 3 |
| <a id="rounds-offline-t3-n5-f1-batch32-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 12 |
| <a id="rounds-online-t3-n5-f1-batch32-at-once1"></a>rounds-online | 13.6 | 13.3 | 13.8 | mean | 67 |
| <a id="rounds-online-p90-t3-n5-f1-batch32-at-once1"></a>rounds-online-p90 | 24.8 | 12 | 44 | p90 | 67 |
| <a id="rounds-reshare-t3-n5-f1-batch32-at-once1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t3-n5-f1-batch32-at-once1"></a>store | 57.2 kB | 57.2 kB | 57.2 kB | mean | 3 |
| <a id="store-pool-t3-n5-f1-batch32-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="store-proof-t3-n5-f1-batch32-at-once1"></a>store-proof | 126 kB | 126 kB | 126 kB | mean | 3 |
| <a id="wall-t3-n5-f1-batch32-at-once1"></a>wall | 348 ms | 340 ms | 352 ms | median | 67 |
| <a id="wall-first-t3-n5-f1-batch32-at-once1"></a>wall-first | 1.91 s | 1.91 s | 1.91 s | median | 3 |
| <a id="wall-keygen-t3-n5-f1-batch32-at-once1"></a>wall-keygen | 42.1 ms | 41.4 ms | 42.1 ms | median | 3 |
| <a id="wall-offline-t3-n5-f1-batch32-at-once1"></a>wall-offline | 345 ms | 336 ms | 348 ms | median | 67 |
| <a id="wall-online-t3-n5-f1-batch32-at-once1"></a>wall-online | 3.68 ms | 3.65 ms | 3.87 ms | median | 67 |
| <a id="wall-online-p90-t3-n5-f1-batch32-at-once1"></a>wall-online-p90 | 6.92 ms | 3.11 ms | 20.5 ms | p90 | 67 |
| <a id="wall-reshare-t3-n5-f1-batch32-at-once1"></a>wall-reshare | 23.1 ms | 23 ms | 23.4 ms | median | 3 |

<a id="t3-n5-f1-batch32-at-once4"></a>

## t = 3, n = 5, f = 1, batch = 32, at once = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-batch32-at-once4"></a>accept | 0.172 | 0.172 | 0.172 | mean | 128 |
| <a id="bytes-attempt-t3-n5-f1-batch32-at-once4"></a>bytes-attempt | 431 kB | 431 kB | 431 kB | mean | 128 |
| <a id="bytes-first-t3-n5-f1-batch32-at-once4"></a>bytes-first | 13.9 MB | 13.9 MB | 13.9 MB | mean | 1 |
| <a id="bytes-keygen-t3-n5-f1-batch32-at-once4"></a>bytes-keygen | 148 kB | 148 kB | 148 kB | mean | 1 |
| <a id="bytes-later-t3-n5-f1-batch32-at-once4"></a>bytes-later | 2.56 MB | 2.56 MB | 2.56 MB | mean | 22 |
| <a id="bytes-offline-t3-n5-f1-batch32-at-once4"></a>bytes-offline | 2.51 MB | 2.51 MB | 2.51 MB | mean | 22 |
| <a id="bytes-online-t3-n5-f1-batch32-at-once4"></a>bytes-online | 54.5 kB | 54.5 kB | 54.5 kB | mean | 22 |
| <a id="bytes-reshare-t3-n5-f1-batch32-at-once4"></a>bytes-reshare | 63 kB | 63 kB | 63 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-batch32-at-once4"></a>coordinator-bytes-keygen | 1.48 MB | 1.48 MB | 1.48 MB | mean | 1 |
| <a id="coordinator-bytes-later-t3-n5-f1-batch32-at-once4"></a>coordinator-bytes-later | 12.6 MB | 12.6 MB | 12.6 MB | mean | 22 |
| <a id="coordinator-bytes-offline-t3-n5-f1-batch32-at-once4"></a>coordinator-bytes-offline | 12.4 MB | 12.4 MB | 12.4 MB | mean | 22 |
| <a id="coordinator-bytes-online-t3-n5-f1-batch32-at-once4"></a>coordinator-bytes-online | 205 kB | 205 kB | 205 kB | mean | 22 |
| <a id="coordinator-bytes-reshare-t3-n5-f1-batch32-at-once4"></a>coordinator-bytes-reshare | 800 kB | 800 kB | 800 kB | mean | 1 |
| <a id="cpu-coordinator-t3-n5-f1-batch32-at-once4"></a>cpu-coordinator | 126 ms | 126 ms | 126 ms | median | 22 |
| <a id="cpu-coordinator-attempt-t3-n5-f1-batch32-at-once4"></a>cpu-coordinator-attempt | 21.4 ms | 21.4 ms | 21.4 ms | median | 128 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-batch32-at-once4"></a>cpu-coordinator-keygen | 12.5 ms | 12.5 ms | 12.5 ms | median | 1 |
| <a id="cpu-coordinator-offline-t3-n5-f1-batch32-at-once4"></a>cpu-coordinator-offline | 124 ms | 124 ms | 124 ms | median | 22 |
| <a id="cpu-coordinator-online-t3-n5-f1-batch32-at-once4"></a>cpu-coordinator-online | 1.88 ms | 1.88 ms | 1.88 ms | median | 22 |
| <a id="cpu-coordinator-reshare-t3-n5-f1-batch32-at-once4"></a>cpu-coordinator-reshare | 6.83 ms | 6.83 ms | 6.83 ms | median | 1 |
| <a id="cpu-party-t3-n5-f1-batch32-at-once4"></a>cpu-party | 223 ms | 223 ms | 223 ms | median | 22 |
| <a id="cpu-party-attempt-t3-n5-f1-batch32-at-once4"></a>cpu-party-attempt | 38.1 ms | 38.1 ms | 38.1 ms | median | 128 |
| <a id="cpu-party-keygen-t3-n5-f1-batch32-at-once4"></a>cpu-party-keygen | 27.7 ms | 27.7 ms | 27.7 ms | median | 1 |
| <a id="cpu-party-mean-t3-n5-f1-batch32-at-once4"></a>cpu-party-mean | 218 ms | 218 ms | 218 ms | median | 22 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-batch32-at-once4"></a>cpu-party-mean-keygen | 26.7 ms | 26.7 ms | 26.7 ms | median | 1 |
| <a id="cpu-party-mean-offline-t3-n5-f1-batch32-at-once4"></a>cpu-party-mean-offline | 217 ms | 217 ms | 217 ms | median | 22 |
| <a id="cpu-party-mean-online-t3-n5-f1-batch32-at-once4"></a>cpu-party-mean-online | 1.3 ms | 1.3 ms | 1.3 ms | median | 22 |
| <a id="cpu-party-mean-reshare-t3-n5-f1-batch32-at-once4"></a>cpu-party-mean-reshare | 15.8 ms | 15.8 ms | 15.8 ms | median | 1 |
| <a id="cpu-party-offline-t3-n5-f1-batch32-at-once4"></a>cpu-party-offline | 222 ms | 222 ms | 222 ms | median | 22 |
| <a id="cpu-party-online-t3-n5-f1-batch32-at-once4"></a>cpu-party-online | 1.33 ms | 1.33 ms | 1.33 ms | median | 22 |
| <a id="cpu-party-reshare-t3-n5-f1-batch32-at-once4"></a>cpu-party-reshare | 16.1 ms | 16.1 ms | 16.1 ms | median | 1 |
| <a id="in-bytes-keygen-t3-n5-f1-batch32-at-once4"></a>in-bytes-keygen | 330 kB | 330 kB | 330 kB | mean | 1 |
| <a id="in-bytes-later-t3-n5-f1-batch32-at-once4"></a>in-bytes-later | 3.15 MB | 3.15 MB | 3.15 MB | mean | 22 |
| <a id="in-bytes-offline-t3-n5-f1-batch32-at-once4"></a>in-bytes-offline | 3.09 MB | 3.09 MB | 3.09 MB | mean | 22 |
| <a id="in-bytes-online-t3-n5-f1-batch32-at-once4"></a>in-bytes-online | 51.3 kB | 51.3 kB | 51.3 kB | mean | 22 |
| <a id="in-bytes-reshare-t3-n5-f1-batch32-at-once4"></a>in-bytes-reshare | 170 kB | 170 kB | 170 kB | mean | 1 |
| <a id="rounds-keygen-t3-n5-f1-batch32-at-once4"></a>rounds-keygen | 27 | 27 | 27 | mean | 1 |
| <a id="rounds-offline-t3-n5-f1-batch32-at-once4"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t3-n5-f1-batch32-at-once4"></a>rounds-online | 4.95 | 4.95 | 4.95 | mean | 22 |
| <a id="rounds-reshare-t3-n5-f1-batch32-at-once4"></a>rounds-reshare | 9 | 9 | 9 | mean | 1 |
| <a id="store-t3-n5-f1-batch32-at-once4"></a>store | 57.2 kB | 57.2 kB | 57.2 kB | mean | 1 |
| <a id="store-pool-t3-n5-f1-batch32-at-once4"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="store-proof-t3-n5-f1-batch32-at-once4"></a>store-proof | 126 kB | 126 kB | 126 kB | mean | 1 |
| <a id="wall-t3-n5-f1-batch32-at-once4"></a>wall | 351 ms | 351 ms | 351 ms | median | 22 |
| <a id="wall-first-t3-n5-f1-batch32-at-once4"></a>wall-first | 1.92 s | 1.92 s | 1.92 s | median | 1 |
| <a id="wall-keygen-t3-n5-f1-batch32-at-once4"></a>wall-keygen | 42.7 ms | 42.7 ms | 42.7 ms | median | 1 |
| <a id="wall-offline-t3-n5-f1-batch32-at-once4"></a>wall-offline | 348 ms | 348 ms | 348 ms | median | 22 |
| <a id="wall-online-t3-n5-f1-batch32-at-once4"></a>wall-online | 3.23 ms | 3.23 ms | 3.23 ms | median | 22 |
| <a id="wall-reshare-t3-n5-f1-batch32-at-once4"></a>wall-reshare | 23.7 ms | 23.7 ms | 23.7 ms | median | 1 |

<a id="t3-n5-f1-batch32"></a>

## t = 3, n = 5, f = 1, batch = 32

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-t3-n5-f1-batch32"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>

## t = 7, n = 10, f = 3, batch = 32, faults = f send false shares, signatures = 20, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>accept | 0.15 | 0.15 | 0.15 | mean | 160 |
| <a id="attempts-fault-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>attempts-fault | 32 | 32 | 32 | mean | 1 |
| <a id="bytes-attempt-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-attempt | 597 kB | 597 kB | 597 kB | mean | 128 |
| <a id="bytes-fault-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-fault | 18 MB | 18 MB | 18 MB | mean | 1 |
| <a id="bytes-first-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-first | 18 MB | 18 MB | 18 MB | mean | 1 |
| <a id="bytes-later-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-later | 4 MB | 4 MB | 4 MB | mean | 24 |
| <a id="bytes-offline-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-offline | 3.93 MB | 3.93 MB | 3.93 MB | mean | 24 |
| <a id="bytes-online-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-online | 64.8 kB | 64.8 kB | 64.8 kB | mean | 24 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>coordinator-bytes-later | 32.7 MB | 32.7 MB | 32.7 MB | mean | 24 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>coordinator-bytes-offline | 31.5 MB | 31.5 MB | 31.5 MB | mean | 24 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>coordinator-bytes-online | 1.24 MB | 1.24 MB | 1.24 MB | mean | 24 |
| <a id="cpu-coordinator-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator | 224 ms | 224 ms | 224 ms | median | 24 |
| <a id="cpu-coordinator-attempt-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-attempt | 31.7 ms | 31.7 ms | 31.7 ms | median | 128 |
| <a id="cpu-coordinator-fault-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-fault | 1.23 s | 1.23 s | 1.23 s | median | 1 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-offline | 220 ms | 220 ms | 220 ms | median | 24 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-online | 3.99 ms | 3.99 ms | 3.99 ms | median | 24 |
| <a id="cpu-party-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party | 309 ms | 309 ms | 309 ms | median | 24 |
| <a id="cpu-party-attempt-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-attempt | 46.4 ms | 46.4 ms | 46.4 ms | median | 128 |
| <a id="cpu-party-fault-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-fault | 1.46 s | 1.46 s | 1.46 s | median | 1 |
| <a id="cpu-party-mean-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-mean | 304 ms | 304 ms | 304 ms | median | 24 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-mean-offline | 300 ms | 300 ms | 300 ms | median | 24 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-mean-online | 3.32 ms | 3.32 ms | 3.32 ms | median | 24 |
| <a id="cpu-party-offline-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-offline | 305 ms | 305 ms | 305 ms | median | 24 |
| <a id="cpu-party-online-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-online | 3.38 ms | 3.38 ms | 3.38 ms | median | 24 |
| <a id="in-bytes-later-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>in-bytes-later | 4.28 MB | 4.28 MB | 4.28 MB | mean | 24 |
| <a id="in-bytes-offline-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>in-bytes-offline | 4.11 MB | 4.11 MB | 4.11 MB | mean | 24 |
| <a id="in-bytes-online-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>in-bytes-online | 178 kB | 178 kB | 178 kB | mean | 24 |
| <a id="rounds-fault-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>rounds-fault | 21 | 21 | 21 | mean | 1 |
| <a id="rounds-offline-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>rounds-online | 15.5 | 15.5 | 15.5 | mean | 24 |
| <a id="store-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>store | 101 kB | 101 kB | 101 kB | mean | 1 |
| <a id="store-pool-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="wall-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall | 542 ms | 542 ms | 542 ms | median | 24 |
| <a id="wall-first-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall-first | 2.73 s | 2.73 s | 2.73 s | median | 1 |
| <a id="wall-offline-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall-offline | 535 ms | 535 ms | 535 ms | median | 24 |
| <a id="wall-online-t7-n10-f3-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall-online | 7.51 ms | 7.51 ms | 7.51 ms | median | 24 |

<a id="t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>

## t = 7, n = 10, f = 3, batch = 32, faults = f silent, signatures = 20, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>accept | 0.15 | 0.15 | 0.15 | mean | 160 |
| <a id="attempts-fault-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>attempts-fault | 32 | 32 | 32 | mean | 1 |
| <a id="bytes-attempt-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-attempt | 597 kB | 597 kB | 597 kB | mean | 128 |
| <a id="bytes-fault-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-fault | 26.6 MB | 26.6 MB | 26.6 MB | mean | 1 |
| <a id="bytes-first-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-first | 26.6 MB | 26.6 MB | 26.6 MB | mean | 1 |
| <a id="bytes-later-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-later | 4.35 MB | 4.35 MB | 4.35 MB | mean | 24 |
| <a id="bytes-offline-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-offline | 4.29 MB | 4.29 MB | 4.29 MB | mean | 24 |
| <a id="bytes-online-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-online | 64.8 kB | 64.8 kB | 64.8 kB | mean | 24 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>coordinator-bytes-later | 31.1 MB | 31.1 MB | 31.1 MB | mean | 24 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>coordinator-bytes-offline | 29.9 MB | 29.9 MB | 29.9 MB | mean | 24 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>coordinator-bytes-online | 1.24 MB | 1.24 MB | 1.24 MB | mean | 24 |
| <a id="cpu-coordinator-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator | 225 ms | 225 ms | 225 ms | median | 24 |
| <a id="cpu-coordinator-attempt-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-attempt | 31.3 ms | 31.3 ms | 31.3 ms | median | 128 |
| <a id="cpu-coordinator-fault-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-fault | 1.31 s | 1.31 s | 1.31 s | median | 1 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-offline | 221 ms | 221 ms | 221 ms | median | 24 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-online | 3.98 ms | 3.98 ms | 3.98 ms | median | 24 |
| <a id="cpu-party-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party | 315 ms | 315 ms | 315 ms | median | 24 |
| <a id="cpu-party-attempt-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-attempt | 46.1 ms | 46.1 ms | 46.1 ms | median | 128 |
| <a id="cpu-party-fault-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-fault | 1.59 s | 1.59 s | 1.59 s | median | 1 |
| <a id="cpu-party-mean-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-mean | 310 ms | 310 ms | 310 ms | median | 24 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-mean-offline | 307 ms | 307 ms | 307 ms | median | 24 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-mean-online | 3.38 ms | 3.38 ms | 3.38 ms | median | 24 |
| <a id="cpu-party-offline-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-offline | 311 ms | 311 ms | 311 ms | median | 24 |
| <a id="cpu-party-online-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-online | 3.86 ms | 3.86 ms | 3.86 ms | median | 24 |
| <a id="in-bytes-later-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>in-bytes-later | 4.28 MB | 4.28 MB | 4.28 MB | mean | 24 |
| <a id="in-bytes-offline-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>in-bytes-offline | 4.11 MB | 4.11 MB | 4.11 MB | mean | 24 |
| <a id="in-bytes-online-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>in-bytes-online | 178 kB | 178 kB | 178 kB | mean | 24 |
| <a id="rounds-fault-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>rounds-fault | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>rounds-online | 15.5 | 15.5 | 15.5 | mean | 24 |
| <a id="store-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>store | 101 kB | 101 kB | 101 kB | mean | 1 |
| <a id="store-pool-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="wall-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>wall | 553 ms | 553 ms | 553 ms | median | 24 |
| <a id="wall-first-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>wall-first | 2.97 s | 2.97 s | 2.97 s | median | 1 |
| <a id="wall-offline-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>wall-offline | 545 ms | 545 ms | 545 ms | median | 24 |
| <a id="wall-online-t7-n10-f3-batch32-faults-f-silent-signatures20-at-once1"></a>wall-online | 7.96 ms | 7.96 ms | 7.96 ms | median | 24 |

<a id="t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>

## t = 7, n = 10, f = 3, batch = 32, faults = f spoil a batch each, signatures = 20, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>accept | 0.188 | 0.188 | 0.188 | mean | 128 |
| <a id="attempts-fault-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>attempts-fault | 0 | 0 | 0 | mean | 1 |
| <a id="bytes-attempt-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-attempt | 597 kB | 597 kB | 597 kB | mean | 128 |
| <a id="bytes-fault-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-fault | 54.9 MB | 54.9 MB | 54.9 MB | mean | 1 |
| <a id="bytes-first-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-first | 74 MB | 74 MB | 74 MB | mean | 1 |
| <a id="bytes-later-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-later | 5.52 MB | 5.52 MB | 5.52 MB | mean | 24 |
| <a id="bytes-offline-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-offline | 5.47 MB | 5.47 MB | 5.47 MB | mean | 24 |
| <a id="bytes-online-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-online | 52 kB | 52 kB | 52 kB | mean | 24 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>coordinator-bytes-later | 47.2 MB | 47.2 MB | 47.2 MB | mean | 24 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>coordinator-bytes-offline | 46.2 MB | 46.2 MB | 46.2 MB | mean | 24 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>coordinator-bytes-online | 996 kB | 996 kB | 996 kB | mean | 24 |
| <a id="cpu-coordinator-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator | 1.87 s | 1.87 s | 1.87 s | median | 24 |
| <a id="cpu-coordinator-attempt-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-attempt | 31.8 ms | 31.8 ms | 31.8 ms | median | 128 |
| <a id="cpu-coordinator-fault-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-fault | 40.8 s | 40.8 s | 40.8 s | median | 1 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-offline | 1.87 s | 1.87 s | 1.87 s | median | 24 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-online | 3.25 ms | 3.25 ms | 3.25 ms | median | 24 |
| <a id="cpu-party-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party | 430 ms | 430 ms | 430 ms | median | 24 |
| <a id="cpu-party-attempt-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-attempt | 46.9 ms | 46.9 ms | 46.9 ms | median | 128 |
| <a id="cpu-party-fault-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-fault | 4.3 s | 4.3 s | 4.3 s | median | 1 |
| <a id="cpu-party-mean-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-mean | 422 ms | 422 ms | 422 ms | median | 24 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-mean-offline | 419 ms | 419 ms | 419 ms | median | 24 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-mean-online | 2.69 ms | 2.69 ms | 2.69 ms | median | 24 |
| <a id="cpu-party-offline-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-offline | 427 ms | 427 ms | 427 ms | median | 24 |
| <a id="cpu-party-online-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-online | 2.77 ms | 2.77 ms | 2.77 ms | median | 24 |
| <a id="in-bytes-later-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>in-bytes-later | 5.98 MB | 5.98 MB | 5.98 MB | mean | 24 |
| <a id="in-bytes-offline-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>in-bytes-offline | 5.83 MB | 5.83 MB | 5.83 MB | mean | 24 |
| <a id="in-bytes-online-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>in-bytes-online | 142 kB | 142 kB | 142 kB | mean | 24 |
| <a id="rounds-fault-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>rounds-fault | 69 | 69 | 69 | mean | 1 |
| <a id="rounds-offline-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>rounds-online | 12.8 | 12.8 | 12.8 | mean | 24 |
| <a id="store-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>store | 101 kB | 101 kB | 101 kB | mean | 1 |
| <a id="store-pool-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="wall-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall | 2.31 s | 2.31 s | 2.31 s | median | 24 |
| <a id="wall-first-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall-first | 47.7 s | 47.7 s | 47.7 s | median | 1 |
| <a id="wall-offline-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall-offline | 2.31 s | 2.31 s | 2.31 s | median | 24 |
| <a id="wall-online-t7-n10-f3-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall-online | 6.11 ms | 6.11 ms | 6.11 ms | median | 24 |

<a id="t7-n10-f3-batch32-at-once1"></a>

## t = 7, n = 10, f = 3, batch = 32, at once = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch32-at-once1"></a>accept | 0.167 | 0.135 | 0.195 | mean | 448 |
| <a id="bytes-attempt-t7-n10-f3-batch32-at-once1"></a>bytes-attempt | 562 kB | 562 kB | 562 kB | mean | 448 |
| <a id="bytes-first-t7-n10-f3-batch32-at-once1"></a>bytes-first | 18 MB | 18 MB | 18.1 MB | mean | 3 |
| <a id="bytes-keygen-t7-n10-f3-batch32-at-once1"></a>bytes-keygen | 126 kB | 126 kB | 126 kB | mean | 3 |
| <a id="bytes-later-t7-n10-f3-batch32-at-once1"></a>bytes-later | 3.41 MB | 2.93 MB | 4.22 MB | mean | 75 |
| <a id="bytes-offline-t7-n10-f3-batch32-at-once1"></a>bytes-offline | 3.36 MB | 2.88 MB | 4.15 MB | mean | 75 |
| <a id="bytes-online-t7-n10-f3-batch32-at-once1"></a>bytes-online | 59.3 kB | 51.1 kB | 72.8 kB | mean | 75 |
| <a id="bytes-reshare-t7-n10-f3-batch32-at-once1"></a>bytes-reshare | 113 kB | 113 kB | 113 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-batch32-at-once1"></a>coordinator-bytes-keygen | 3.27 MB | 3.27 MB | 3.27 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch32-at-once1"></a>coordinator-bytes-later | 42.5 MB | 36.4 MB | 52.6 MB | mean | 75 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch32-at-once1"></a>coordinator-bytes-offline | 40.9 MB | 35.1 MB | 50.6 MB | mean | 75 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch32-at-once1"></a>coordinator-bytes-online | 1.62 MB | 1.39 MB | 1.99 MB | mean | 75 |
| <a id="coordinator-bytes-reshare-t7-n10-f3-batch32-at-once1"></a>coordinator-bytes-reshare | 4.08 MB | 4.08 MB | 4.08 MB | mean | 3 |
| <a id="cpu-coordinator-t7-n10-f3-batch32-at-once1"></a>cpu-coordinator | 207 ms | 202 ms | 247 ms | median | 75 |
| <a id="cpu-coordinator-attempt-t7-n10-f3-batch32-at-once1"></a>cpu-coordinator-attempt | 37.9 ms | 37.9 ms | 38 ms | median | 448 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-batch32-at-once1"></a>cpu-coordinator-keygen | 14.8 ms | 14.8 ms | 14.9 ms | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch32-at-once1"></a>cpu-coordinator-offline | 202 ms | 198 ms | 242 ms | median | 75 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch32-at-once1"></a>cpu-coordinator-online | 4.54 ms | 4.47 ms | 5.4 ms | median | 75 |
| <a id="cpu-coordinator-reshare-t7-n10-f3-batch32-at-once1"></a>cpu-coordinator-reshare | 16.7 ms | 16.7 ms | 16.7 ms | median | 3 |
| <a id="cpu-party-t7-n10-f3-batch32-at-once1"></a>cpu-party | 243 ms | 238 ms | 289 ms | median | 75 |
| <a id="cpu-party-attempt-t7-n10-f3-batch32-at-once1"></a>cpu-party-attempt | 44.8 ms | 44.8 ms | 45 ms | median | 448 |
| <a id="cpu-party-keygen-t7-n10-f3-batch32-at-once1"></a>cpu-party-keygen | 18 ms | 17.9 ms | 18.1 ms | median | 3 |
| <a id="cpu-party-mean-t7-n10-f3-batch32-at-once1"></a>cpu-party-mean | 237 ms | 232 ms | 282 ms | median | 75 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-batch32-at-once1"></a>cpu-party-mean-keygen | 17.4 ms | 17.3 ms | 17.4 ms | median | 3 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch32-at-once1"></a>cpu-party-mean-offline | 234 ms | 230 ms | 279 ms | median | 75 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch32-at-once1"></a>cpu-party-mean-online | 2.73 ms | 2.69 ms | 3.23 ms | median | 75 |
| <a id="cpu-party-mean-reshare-t7-n10-f3-batch32-at-once1"></a>cpu-party-mean-reshare | 34.5 ms | 33.8 ms | 35.1 ms | median | 3 |
| <a id="cpu-party-offline-t7-n10-f3-batch32-at-once1"></a>cpu-party-offline | 241 ms | 235 ms | 286 ms | median | 75 |
| <a id="cpu-party-online-t7-n10-f3-batch32-at-once1"></a>cpu-party-online | 2.81 ms | 2.77 ms | 3.32 ms | median | 75 |
| <a id="cpu-party-reshare-t7-n10-f3-batch32-at-once1"></a>cpu-party-reshare | 44.1 ms | 39.3 ms | 50.9 ms | median | 3 |
| <a id="in-bytes-keygen-t7-n10-f3-batch32-at-once1"></a>in-bytes-keygen | 327 kB | 327 kB | 327 kB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f3-batch32-at-once1"></a>in-bytes-later | 4.25 MB | 3.64 MB | 5.26 MB | mean | 75 |
| <a id="in-bytes-offline-t7-n10-f3-batch32-at-once1"></a>in-bytes-offline | 4.09 MB | 3.51 MB | 5.06 MB | mean | 75 |
| <a id="in-bytes-online-t7-n10-f3-batch32-at-once1"></a>in-bytes-online | 162 kB | 139 kB | 199 kB | mean | 75 |
| <a id="in-bytes-reshare-t7-n10-f3-batch32-at-once1"></a>in-bytes-reshare | 408 kB | 408 kB | 408 kB | mean | 3 |
| <a id="rounds-keygen-t7-n10-f3-batch32-at-once1"></a>rounds-keygen | 18 | 18 | 18 | mean | 3 |
| <a id="rounds-offline-t7-n10-f3-batch32-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 14 |
| <a id="rounds-online-t7-n10-f3-batch32-at-once1"></a>rounds-online | 14.1 | 12.4 | 17 | mean | 75 |
| <a id="rounds-online-p90-t7-n10-f3-batch32-at-once1"></a>rounds-online-p90 | 30.6 | 10 | 77 | p90 | 75 |
| <a id="rounds-reshare-t7-n10-f3-batch32-at-once1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t7-n10-f3-batch32-at-once1"></a>store | 101 kB | 101 kB | 101 kB | mean | 3 |
| <a id="store-pool-t7-n10-f3-batch32-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="store-proof-t7-n10-f3-batch32-at-once1"></a>store-proof | 248 kB | 248 kB | 248 kB | mean | 3 |
| <a id="wall-t7-n10-f3-batch32-at-once1"></a>wall | 460 ms | 451 ms | 549 ms | median | 75 |
| <a id="wall-first-t7-n10-f3-batch32-at-once1"></a>wall-first | 2.74 s | 2.72 s | 2.76 s | median | 3 |
| <a id="wall-keygen-t7-n10-f3-batch32-at-once1"></a>wall-keygen | 33.8 ms | 33.8 ms | 34.3 ms | median | 3 |
| <a id="wall-offline-t7-n10-f3-batch32-at-once1"></a>wall-offline | 452 ms | 444 ms | 541 ms | median | 75 |
| <a id="wall-online-t7-n10-f3-batch32-at-once1"></a>wall-online | 7.47 ms | 7.37 ms | 8.86 ms | median | 75 |
| <a id="wall-online-p90-t7-n10-f3-batch32-at-once1"></a>wall-online-p90 | 19.8 ms | 5.66 ms | 49.5 ms | p90 | 75 |
| <a id="wall-reshare-t7-n10-f3-batch32-at-once1"></a>wall-reshare | 62.5 ms | 57.2 ms | 69.1 ms | median | 3 |

<a id="t7-n10-f3-batch32-at-once4"></a>

## t = 7, n = 10, f = 3, batch = 32, at once = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-batch32-at-once4"></a>accept | 0.164 | 0.164 | 0.164 | mean | 128 |
| <a id="bytes-attempt-t7-n10-f3-batch32-at-once4"></a>bytes-attempt | 562 kB | 562 kB | 562 kB | mean | 128 |
| <a id="bytes-first-t7-n10-f3-batch32-at-once4"></a>bytes-first | 18 MB | 18 MB | 18 MB | mean | 1 |
| <a id="bytes-keygen-t7-n10-f3-batch32-at-once4"></a>bytes-keygen | 126 kB | 126 kB | 126 kB | mean | 1 |
| <a id="bytes-later-t7-n10-f3-batch32-at-once4"></a>bytes-later | 3.48 MB | 3.48 MB | 3.48 MB | mean | 21 |
| <a id="bytes-offline-t7-n10-f3-batch32-at-once4"></a>bytes-offline | 3.42 MB | 3.42 MB | 3.42 MB | mean | 21 |
| <a id="bytes-online-t7-n10-f3-batch32-at-once4"></a>bytes-online | 57.8 kB | 57.8 kB | 57.8 kB | mean | 21 |
| <a id="bytes-reshare-t7-n10-f3-batch32-at-once4"></a>bytes-reshare | 113 kB | 113 kB | 113 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-batch32-at-once4"></a>coordinator-bytes-keygen | 3.27 MB | 3.27 MB | 3.27 MB | mean | 1 |
| <a id="coordinator-bytes-later-t7-n10-f3-batch32-at-once4"></a>coordinator-bytes-later | 43.3 MB | 43.3 MB | 43.3 MB | mean | 21 |
| <a id="coordinator-bytes-offline-t7-n10-f3-batch32-at-once4"></a>coordinator-bytes-offline | 41.7 MB | 41.7 MB | 41.7 MB | mean | 21 |
| <a id="coordinator-bytes-online-t7-n10-f3-batch32-at-once4"></a>coordinator-bytes-online | 1.56 MB | 1.56 MB | 1.56 MB | mean | 21 |
| <a id="coordinator-bytes-reshare-t7-n10-f3-batch32-at-once4"></a>coordinator-bytes-reshare | 4.08 MB | 4.08 MB | 4.08 MB | mean | 1 |
| <a id="cpu-coordinator-t7-n10-f3-batch32-at-once4"></a>cpu-coordinator | 235 ms | 235 ms | 235 ms | median | 21 |
| <a id="cpu-coordinator-attempt-t7-n10-f3-batch32-at-once4"></a>cpu-coordinator-attempt | 37.8 ms | 37.8 ms | 37.8 ms | median | 128 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-batch32-at-once4"></a>cpu-coordinator-keygen | 14.9 ms | 14.9 ms | 14.9 ms | median | 1 |
| <a id="cpu-coordinator-offline-t7-n10-f3-batch32-at-once4"></a>cpu-coordinator-offline | 230 ms | 230 ms | 230 ms | median | 21 |
| <a id="cpu-coordinator-online-t7-n10-f3-batch32-at-once4"></a>cpu-coordinator-online | 4.74 ms | 4.74 ms | 4.74 ms | median | 21 |
| <a id="cpu-coordinator-reshare-t7-n10-f3-batch32-at-once4"></a>cpu-coordinator-reshare | 16.8 ms | 16.8 ms | 16.8 ms | median | 1 |
| <a id="cpu-party-t7-n10-f3-batch32-at-once4"></a>cpu-party | 274 ms | 274 ms | 274 ms | median | 21 |
| <a id="cpu-party-attempt-t7-n10-f3-batch32-at-once4"></a>cpu-party-attempt | 44.6 ms | 44.6 ms | 44.6 ms | median | 128 |
| <a id="cpu-party-keygen-t7-n10-f3-batch32-at-once4"></a>cpu-party-keygen | 17.8 ms | 17.8 ms | 17.8 ms | median | 1 |
| <a id="cpu-party-mean-t7-n10-f3-batch32-at-once4"></a>cpu-party-mean | 268 ms | 268 ms | 268 ms | median | 21 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-batch32-at-once4"></a>cpu-party-mean-keygen | 17.3 ms | 17.3 ms | 17.3 ms | median | 1 |
| <a id="cpu-party-mean-offline-t7-n10-f3-batch32-at-once4"></a>cpu-party-mean-offline | 266 ms | 266 ms | 266 ms | median | 21 |
| <a id="cpu-party-mean-online-t7-n10-f3-batch32-at-once4"></a>cpu-party-mean-online | 2.61 ms | 2.61 ms | 2.61 ms | median | 21 |
| <a id="cpu-party-mean-reshare-t7-n10-f3-batch32-at-once4"></a>cpu-party-mean-reshare | 33.6 ms | 33.6 ms | 33.6 ms | median | 1 |
| <a id="cpu-party-offline-t7-n10-f3-batch32-at-once4"></a>cpu-party-offline | 272 ms | 272 ms | 272 ms | median | 21 |
| <a id="cpu-party-online-t7-n10-f3-batch32-at-once4"></a>cpu-party-online | 2.66 ms | 2.66 ms | 2.66 ms | median | 21 |
| <a id="cpu-party-reshare-t7-n10-f3-batch32-at-once4"></a>cpu-party-reshare | 35 ms | 35 ms | 35 ms | median | 1 |
| <a id="in-bytes-keygen-t7-n10-f3-batch32-at-once4"></a>in-bytes-keygen | 327 kB | 327 kB | 327 kB | mean | 1 |
| <a id="in-bytes-later-t7-n10-f3-batch32-at-once4"></a>in-bytes-later | 4.33 MB | 4.33 MB | 4.33 MB | mean | 21 |
| <a id="in-bytes-offline-t7-n10-f3-batch32-at-once4"></a>in-bytes-offline | 4.17 MB | 4.17 MB | 4.17 MB | mean | 21 |
| <a id="in-bytes-online-t7-n10-f3-batch32-at-once4"></a>in-bytes-online | 156 kB | 156 kB | 156 kB | mean | 21 |
| <a id="in-bytes-reshare-t7-n10-f3-batch32-at-once4"></a>in-bytes-reshare | 408 kB | 408 kB | 408 kB | mean | 1 |
| <a id="rounds-keygen-t7-n10-f3-batch32-at-once4"></a>rounds-keygen | 18 | 18 | 18 | mean | 1 |
| <a id="rounds-offline-t7-n10-f3-batch32-at-once4"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t7-n10-f3-batch32-at-once4"></a>rounds-online | 5.14 | 5.14 | 5.14 | mean | 21 |
| <a id="rounds-reshare-t7-n10-f3-batch32-at-once4"></a>rounds-reshare | 9 | 9 | 9 | mean | 1 |
| <a id="store-t7-n10-f3-batch32-at-once4"></a>store | 101 kB | 101 kB | 101 kB | mean | 1 |
| <a id="store-pool-t7-n10-f3-batch32-at-once4"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="store-proof-t7-n10-f3-batch32-at-once4"></a>store-proof | 248 kB | 248 kB | 248 kB | mean | 1 |
| <a id="wall-t7-n10-f3-batch32-at-once4"></a>wall | 519 ms | 519 ms | 519 ms | median | 21 |
| <a id="wall-first-t7-n10-f3-batch32-at-once4"></a>wall-first | 2.69 s | 2.69 s | 2.69 s | median | 1 |
| <a id="wall-keygen-t7-n10-f3-batch32-at-once4"></a>wall-keygen | 34 ms | 34 ms | 34 ms | median | 1 |
| <a id="wall-offline-t7-n10-f3-batch32-at-once4"></a>wall-offline | 511 ms | 511 ms | 511 ms | median | 21 |
| <a id="wall-online-t7-n10-f3-batch32-at-once4"></a>wall-online | 7.44 ms | 7.44 ms | 7.44 ms | median | 21 |
| <a id="wall-reshare-t7-n10-f3-batch32-at-once4"></a>wall-reshare | 54.5 ms | 54.5 ms | 54.5 ms | median | 1 |

<a id="t7-n10-f3-batch32"></a>

## t = 7, n = 10, f = 3, batch = 32

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-t7-n10-f3-batch32"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>

## t = 17, n = 25, f = 8, batch = 32, faults = f send false shares, signatures = 20, at once = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>accept | 0.125 | 0.125 | 0.125 | mean | 192 |
| <a id="attempts-fault-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>attempts-fault | 32 | 32 | 32 | mean | 1 |
| <a id="bytes-attempt-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-attempt | 707 kB | 707 kB | 707 kB | mean | 160 |
| <a id="bytes-fault-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-fault | 19.9 MB | 19.9 MB | 19.9 MB | mean | 1 |
| <a id="bytes-first-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-first | 20 MB | 20 MB | 20 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-later | 5.62 MB | 5.62 MB | 5.62 MB | mean | 24 |
| <a id="bytes-offline-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-offline | 5.54 MB | 5.54 MB | 5.54 MB | mean | 24 |
| <a id="bytes-online-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>bytes-online | 83.3 kB | 83.3 kB | 83.3 kB | mean | 24 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>coordinator-bytes-later | 116 MB | 116 MB | 116 MB | mean | 24 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>coordinator-bytes-offline | 106 MB | 106 MB | 106 MB | mean | 24 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>coordinator-bytes-online | 9.67 MB | 9.67 MB | 9.67 MB | mean | 24 |
| <a id="cpu-coordinator-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator | 549 ms | 549 ms | 549 ms | median | 24 |
| <a id="cpu-coordinator-attempt-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-attempt | 64 ms | 64 ms | 64 ms | median | 160 |
| <a id="cpu-coordinator-fault-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-fault | 2.59 s | 2.59 s | 2.59 s | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-offline | 534 ms | 534 ms | 534 ms | median | 24 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-coordinator-online | 14.6 ms | 14.6 ms | 14.6 ms | median | 24 |
| <a id="cpu-party-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party | 491 ms | 491 ms | 491 ms | median | 24 |
| <a id="cpu-party-attempt-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-attempt | 60.7 ms | 60.7 ms | 60.7 ms | median | 160 |
| <a id="cpu-party-fault-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-fault | 1.84 s | 1.84 s | 1.84 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-mean | 486 ms | 486 ms | 486 ms | median | 24 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-mean-offline | 476 ms | 476 ms | 476 ms | median | 24 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-mean-online | 10.5 ms | 10.5 ms | 10.5 ms | median | 24 |
| <a id="cpu-party-offline-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-offline | 480 ms | 480 ms | 480 ms | median | 24 |
| <a id="cpu-party-online-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>cpu-party-online | 10.8 ms | 10.8 ms | 10.8 ms | median | 24 |
| <a id="in-bytes-later-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>in-bytes-later | 6.33 MB | 6.33 MB | 6.33 MB | mean | 24 |
| <a id="in-bytes-offline-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>in-bytes-offline | 5.76 MB | 5.76 MB | 5.76 MB | mean | 24 |
| <a id="in-bytes-online-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>in-bytes-online | 568 kB | 568 kB | 568 kB | mean | 24 |
| <a id="rounds-fault-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>rounds-fault | 21 | 21 | 21 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 5 |
| <a id="rounds-online-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>rounds-online | 18.2 | 18.2 | 18.2 | mean | 24 |
| <a id="store-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>store | 233 kB | 233 kB | 233 kB | mean | 1 |
| <a id="store-pool-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="wall-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall | 1.06 s | 1.06 s | 1.06 s | median | 24 |
| <a id="wall-first-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall-first | 4.54 s | 4.54 s | 4.54 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall-offline | 1.04 s | 1.04 s | 1.04 s | median | 24 |
| <a id="wall-online-t17-n25-f8-batch32-faults-f-send-false-shares-signatures20-at-once1"></a>wall-online | 25.7 ms | 25.7 ms | 25.7 ms | median | 24 |

<a id="t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>

## t = 17, n = 25, f = 8, batch = 32, faults = f silent, signatures = 20, at once = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>accept | 0.125 | 0.125 | 0.125 | mean | 192 |
| <a id="attempts-fault-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>attempts-fault | 32 | 32 | 32 | mean | 1 |
| <a id="bytes-attempt-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-attempt | 707 kB | 707 kB | 707 kB | mean | 160 |
| <a id="bytes-fault-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-fault | 29 MB | 29 MB | 29 MB | mean | 1 |
| <a id="bytes-first-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-first | 29.1 MB | 29.1 MB | 29.1 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-later | 6 MB | 6 MB | 6 MB | mean | 24 |
| <a id="bytes-offline-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-offline | 5.92 MB | 5.92 MB | 5.92 MB | mean | 24 |
| <a id="bytes-online-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>bytes-online | 83.3 kB | 83.3 kB | 83.3 kB | mean | 24 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>coordinator-bytes-later | 111 MB | 111 MB | 111 MB | mean | 24 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>coordinator-bytes-offline | 102 MB | 102 MB | 102 MB | mean | 24 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>coordinator-bytes-online | 9.66 MB | 9.66 MB | 9.66 MB | mean | 24 |
| <a id="cpu-coordinator-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator | 562 ms | 562 ms | 562 ms | median | 24 |
| <a id="cpu-coordinator-attempt-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-attempt | 64.1 ms | 64.1 ms | 64.1 ms | median | 160 |
| <a id="cpu-coordinator-fault-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-fault | 2.89 s | 2.89 s | 2.89 s | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-offline | 548 ms | 548 ms | 548 ms | median | 24 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-coordinator-online | 14.7 ms | 14.7 ms | 14.7 ms | median | 24 |
| <a id="cpu-party-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party | 514 ms | 514 ms | 514 ms | median | 24 |
| <a id="cpu-party-attempt-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-attempt | 61.1 ms | 61.1 ms | 61.1 ms | median | 160 |
| <a id="cpu-party-fault-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-fault | 2.31 s | 2.31 s | 2.31 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-mean | 505 ms | 505 ms | 505 ms | median | 24 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-mean-offline | 495 ms | 495 ms | 495 ms | median | 24 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-mean-online | 10.3 ms | 10.3 ms | 10.3 ms | median | 24 |
| <a id="cpu-party-offline-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-offline | 504 ms | 504 ms | 504 ms | median | 24 |
| <a id="cpu-party-online-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>cpu-party-online | 10.6 ms | 10.6 ms | 10.6 ms | median | 24 |
| <a id="in-bytes-later-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>in-bytes-later | 6.33 MB | 6.33 MB | 6.33 MB | mean | 24 |
| <a id="in-bytes-offline-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>in-bytes-offline | 5.76 MB | 5.76 MB | 5.76 MB | mean | 24 |
| <a id="in-bytes-online-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>in-bytes-online | 568 kB | 568 kB | 568 kB | mean | 24 |
| <a id="rounds-fault-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>rounds-fault | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 5 |
| <a id="rounds-online-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>rounds-online | 18.2 | 18.2 | 18.2 | mean | 24 |
| <a id="store-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>store | 233 kB | 233 kB | 233 kB | mean | 1 |
| <a id="store-pool-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="wall-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>wall | 1.1 s | 1.1 s | 1.1 s | median | 24 |
| <a id="wall-first-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>wall-first | 5.31 s | 5.31 s | 5.31 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>wall-offline | 1.08 s | 1.08 s | 1.08 s | median | 24 |
| <a id="wall-online-t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1"></a>wall-online | 25.4 ms | 25.4 ms | 25.4 ms | median | 24 |

<a id="t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>

## t = 17, n = 25, f = 8, batch = 32, faults = f spoil a batch each, signatures = 20, at once = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>accept | 0.144 | 0.144 | 0.144 | mean | 160 |
| <a id="attempts-fault-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>attempts-fault | 0 | 0 | 0 | mean | 1 |
| <a id="bytes-attempt-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-attempt | 707 kB | 707 kB | 707 kB | mean | 160 |
| <a id="bytes-fault-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-fault | 167 MB | 167 MB | 167 MB | mean | 1 |
| <a id="bytes-first-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-first | 190 MB | 190 MB | 190 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-later | 12.3 MB | 12.3 MB | 12.3 MB | mean | 23 |
| <a id="bytes-offline-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-offline | 12.2 MB | 12.2 MB | 12.2 MB | mean | 23 |
| <a id="bytes-online-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>bytes-online | 72.1 kB | 72.1 kB | 72.1 kB | mean | 23 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>coordinator-bytes-later | 270 MB | 270 MB | 270 MB | mean | 23 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>coordinator-bytes-offline | 262 MB | 262 MB | 262 MB | mean | 23 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>coordinator-bytes-online | 8.4 MB | 8.4 MB | 8.4 MB | mean | 23 |
| <a id="cpu-coordinator-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator | 14.6 s | 14.6 s | 14.6 s | median | 23 |
| <a id="cpu-coordinator-attempt-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-attempt | 64.7 ms | 64.7 ms | 64.7 ms | median | 160 |
| <a id="cpu-coordinator-fault-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-fault | 325 s | 325 s | 325 s | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-offline | 14.6 s | 14.6 s | 14.6 s | median | 23 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-coordinator-online | 12.5 ms | 12.5 ms | 12.5 ms | median | 23 |
| <a id="cpu-party-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party | 1.07 s | 1.07 s | 1.07 s | median | 23 |
| <a id="cpu-party-attempt-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-attempt | 61.2 ms | 61.2 ms | 61.2 ms | median | 160 |
| <a id="cpu-party-fault-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-fault | 14.7 s | 14.7 s | 14.7 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-mean | 1.06 s | 1.06 s | 1.06 s | median | 23 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-mean-offline | 1.05 s | 1.05 s | 1.05 s | median | 23 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-mean-online | 9.01 ms | 9.01 ms | 9.01 ms | median | 23 |
| <a id="cpu-party-offline-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-offline | 1.07 s | 1.07 s | 1.07 s | median | 23 |
| <a id="cpu-party-online-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>cpu-party-online | 9.28 ms | 9.28 ms | 9.28 ms | median | 23 |
| <a id="in-bytes-later-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>in-bytes-later | 13.7 MB | 13.7 MB | 13.7 MB | mean | 23 |
| <a id="in-bytes-offline-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>in-bytes-offline | 13.2 MB | 13.2 MB | 13.2 MB | mean | 23 |
| <a id="in-bytes-online-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>in-bytes-online | 494 kB | 494 kB | 494 kB | mean | 23 |
| <a id="rounds-fault-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>rounds-fault | 184 | 184 | 184 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 5 |
| <a id="rounds-online-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>rounds-online | 16.1 | 16.1 | 16.1 | mean | 23 |
| <a id="store-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>store | 233 kB | 233 kB | 233 kB | mean | 1 |
| <a id="store-pool-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="wall-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall | 15.8 s | 15.8 s | 15.8 s | median | 23 |
| <a id="wall-first-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall-first | 346 s | 346 s | 346 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall-offline | 15.7 s | 15.7 s | 15.7 s | median | 23 |
| <a id="wall-online-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1"></a>wall-online | 21.9 ms | 21.9 ms | 21.9 ms | median | 23 |

<a id="t17-n25-f8-batch32-at-once1"></a>

## t = 17, n = 25, f = 8, batch = 32, at once = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch32-at-once1"></a>accept | 0.198 | 0.188 | 0.211 | mean | 384 |
| <a id="bytes-attempt-t17-n25-f8-batch32-at-once1"></a>bytes-attempt | 621 kB | 621 kB | 621 kB | mean | 384 |
| <a id="bytes-first-t17-n25-f8-batch32-at-once1"></a>bytes-first | 19.9 MB | 19.9 MB | 20 MB | mean | 3 |
| <a id="bytes-keygen-t17-n25-f8-batch32-at-once1"></a>bytes-keygen | 171 kB | 171 kB | 171 kB | mean | 3 |
| <a id="bytes-later-t17-n25-f8-batch32-at-once1"></a>bytes-later | 3.19 MB | 3 MB | 3.37 MB | mean | 76 |
| <a id="bytes-offline-t17-n25-f8-batch32-at-once1"></a>bytes-offline | 3.14 MB | 2.94 MB | 3.31 MB | mean | 76 |
| <a id="bytes-online-t17-n25-f8-batch32-at-once1"></a>bytes-online | 55.9 kB | 52.6 kB | 58.8 kB | mean | 76 |
| <a id="bytes-reshare-t17-n25-f8-batch32-at-once1"></a>bytes-reshare | 255 kB | 255 kB | 255 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch32-at-once1"></a>coordinator-bytes-keygen | 18.4 MB | 18.4 MB | 18.4 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch32-at-once1"></a>coordinator-bytes-later | 105 MB | 98.4 MB | 111 MB | mean | 76 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch32-at-once1"></a>coordinator-bytes-offline | 95.8 MB | 89.9 MB | 101 MB | mean | 76 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch32-at-once1"></a>coordinator-bytes-online | 9.12 MB | 8.56 MB | 9.62 MB | mean | 76 |
| <a id="coordinator-bytes-reshare-t17-n25-f8-batch32-at-once1"></a>coordinator-bytes-reshare | 27.4 MB | 27.4 MB | 27.4 MB | mean | 3 |
| <a id="cpu-coordinator-t17-n25-f8-batch32-at-once1"></a>cpu-coordinator | 427 ms | 411 ms | 440 ms | median | 76 |
| <a id="cpu-coordinator-attempt-t17-n25-f8-batch32-at-once1"></a>cpu-coordinator-attempt | 80.5 ms | 80.4 ms | 81.4 ms | median | 384 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch32-at-once1"></a>cpu-coordinator-keygen | 41.3 ms | 41.2 ms | 43.6 ms | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch32-at-once1"></a>cpu-coordinator-offline | 412 ms | 397 ms | 425 ms | median | 76 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch32-at-once1"></a>cpu-coordinator-online | 14.9 ms | 14.1 ms | 15 ms | median | 76 |
| <a id="cpu-coordinator-reshare-t17-n25-f8-batch32-at-once1"></a>cpu-coordinator-reshare | 64.3 ms | 64.2 ms | 64.4 ms | median | 3 |
| <a id="cpu-party-t17-n25-f8-batch32-at-once1"></a>cpu-party | 300 ms | 286 ms | 306 ms | median | 76 |
| <a id="cpu-party-attempt-t17-n25-f8-batch32-at-once1"></a>cpu-party-attempt | 57 ms | 56.5 ms | 57.2 ms | median | 384 |
| <a id="cpu-party-keygen-t17-n25-f8-batch32-at-once1"></a>cpu-party-keygen | 38.2 ms | 37.9 ms | 39 ms | median | 3 |
| <a id="cpu-party-mean-t17-n25-f8-batch32-at-once1"></a>cpu-party-mean | 292 ms | 280 ms | 298 ms | median | 76 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch32-at-once1"></a>cpu-party-mean-keygen | 36.9 ms | 36.8 ms | 37.7 ms | median | 3 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch32-at-once1"></a>cpu-party-mean-offline | 285 ms | 273 ms | 291 ms | median | 76 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch32-at-once1"></a>cpu-party-mean-online | 6.81 ms | 6.56 ms | 6.98 ms | median | 76 |
| <a id="cpu-party-mean-reshare-t17-n25-f8-batch32-at-once1"></a>cpu-party-mean-reshare | 90 ms | 89.7 ms | 90.7 ms | median | 3 |
| <a id="cpu-party-offline-t17-n25-f8-batch32-at-once1"></a>cpu-party-offline | 294 ms | 280 ms | 299 ms | median | 76 |
| <a id="cpu-party-online-t17-n25-f8-batch32-at-once1"></a>cpu-party-online | 7.11 ms | 6.82 ms | 7.66 ms | median | 76 |
| <a id="cpu-party-reshare-t17-n25-f8-batch32-at-once1"></a>cpu-party-reshare | 104 ms | 97.7 ms | 111 ms | median | 3 |
| <a id="in-bytes-keygen-t17-n25-f8-batch32-at-once1"></a>in-bytes-keygen | 734 kB | 734 kB | 734 kB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f8-batch32-at-once1"></a>in-bytes-later | 4.2 MB | 3.94 MB | 4.43 MB | mean | 76 |
| <a id="in-bytes-offline-t17-n25-f8-batch32-at-once1"></a>in-bytes-offline | 3.83 MB | 3.59 MB | 4.04 MB | mean | 76 |
| <a id="in-bytes-online-t17-n25-f8-batch32-at-once1"></a>in-bytes-online | 365 kB | 342 kB | 385 kB | mean | 76 |
| <a id="in-bytes-reshare-t17-n25-f8-batch32-at-once1"></a>in-bytes-reshare | 1.09 MB | 1.09 MB | 1.09 MB | mean | 3 |
| <a id="rounds-keygen-t17-n25-f8-batch32-at-once1"></a>rounds-keygen | 18 | 18 | 18 | mean | 3 |
| <a id="rounds-offline-t17-n25-f8-batch32-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 12 |
| <a id="rounds-online-t17-n25-f8-batch32-at-once1"></a>rounds-online | 12.2 | 11.6 | 12.8 | mean | 76 |
| <a id="rounds-online-p90-t17-n25-f8-batch32-at-once1"></a>rounds-online-p90 | 23 | 10 | 54 | p90 | 76 |
| <a id="rounds-reshare-t17-n25-f8-batch32-at-once1"></a>rounds-reshare | 9 | 9 | 9 | mean | 3 |
| <a id="store-t17-n25-f8-batch32-at-once1"></a>store | 233 kB | 233 kB | 233 kB | mean | 3 |
| <a id="store-pool-t17-n25-f8-batch32-at-once1"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="store-proof-t17-n25-f8-batch32-at-once1"></a>store-proof | 616 kB | 616 kB | 616 kB | mean | 3 |
| <a id="wall-t17-n25-f8-batch32-at-once1"></a>wall | 762 ms | 722 ms | 775 ms | median | 76 |
| <a id="wall-first-t17-n25-f8-batch32-at-once1"></a>wall-first | 4.53 s | 4.5 s | 4.67 s | median | 3 |
| <a id="wall-keygen-t17-n25-f8-batch32-at-once1"></a>wall-keygen | 82.1 ms | 81.4 ms | 85.3 ms | median | 3 |
| <a id="wall-offline-t17-n25-f8-batch32-at-once1"></a>wall-offline | 740 ms | 701 ms | 752 ms | median | 76 |
| <a id="wall-online-t17-n25-f8-batch32-at-once1"></a>wall-online | 22.1 ms | 21 ms | 23.2 ms | median | 76 |
| <a id="wall-online-p90-t17-n25-f8-batch32-at-once1"></a>wall-online-p90 | 48.9 ms | 16.8 ms | 104 ms | p90 | 76 |
| <a id="wall-reshare-t17-n25-f8-batch32-at-once1"></a>wall-reshare | 172 ms | 166 ms | 193 ms | median | 3 |

<a id="t17-n25-f8-batch32-at-once4"></a>

## t = 17, n = 25, f = 8, batch = 32, at once = 4

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-batch32-at-once4"></a>accept | 0.156 | 0.156 | 0.156 | mean | 128 |
| <a id="bytes-attempt-t17-n25-f8-batch32-at-once4"></a>bytes-attempt | 621 kB | 621 kB | 621 kB | mean | 128 |
| <a id="bytes-first-t17-n25-f8-batch32-at-once4"></a>bytes-first | 19.9 MB | 19.9 MB | 19.9 MB | mean | 1 |
| <a id="bytes-keygen-t17-n25-f8-batch32-at-once4"></a>bytes-keygen | 171 kB | 171 kB | 171 kB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-batch32-at-once4"></a>bytes-later | 4.04 MB | 4.04 MB | 4.04 MB | mean | 20 |
| <a id="bytes-offline-t17-n25-f8-batch32-at-once4"></a>bytes-offline | 3.97 MB | 3.97 MB | 3.97 MB | mean | 20 |
| <a id="bytes-online-t17-n25-f8-batch32-at-once4"></a>bytes-online | 62.6 kB | 62.6 kB | 62.6 kB | mean | 20 |
| <a id="bytes-reshare-t17-n25-f8-batch32-at-once4"></a>bytes-reshare | 255 kB | 255 kB | 255 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-batch32-at-once4"></a>coordinator-bytes-keygen | 18.4 MB | 18.4 MB | 18.4 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-batch32-at-once4"></a>coordinator-bytes-later | 133 MB | 133 MB | 133 MB | mean | 20 |
| <a id="coordinator-bytes-offline-t17-n25-f8-batch32-at-once4"></a>coordinator-bytes-offline | 121 MB | 121 MB | 121 MB | mean | 20 |
| <a id="coordinator-bytes-online-t17-n25-f8-batch32-at-once4"></a>coordinator-bytes-online | 11.3 MB | 11.3 MB | 11.3 MB | mean | 20 |
| <a id="coordinator-bytes-reshare-t17-n25-f8-batch32-at-once4"></a>coordinator-bytes-reshare | 27.4 MB | 27.4 MB | 27.4 MB | mean | 1 |
| <a id="cpu-coordinator-t17-n25-f8-batch32-at-once4"></a>cpu-coordinator | 525 ms | 525 ms | 525 ms | median | 20 |
| <a id="cpu-coordinator-attempt-t17-n25-f8-batch32-at-once4"></a>cpu-coordinator-attempt | 79.5 ms | 79.5 ms | 79.5 ms | median | 128 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-batch32-at-once4"></a>cpu-coordinator-keygen | 41.6 ms | 41.6 ms | 41.6 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-batch32-at-once4"></a>cpu-coordinator-offline | 509 ms | 509 ms | 509 ms | median | 20 |
| <a id="cpu-coordinator-online-t17-n25-f8-batch32-at-once4"></a>cpu-coordinator-online | 16.2 ms | 16.2 ms | 16.2 ms | median | 20 |
| <a id="cpu-coordinator-reshare-t17-n25-f8-batch32-at-once4"></a>cpu-coordinator-reshare | 64.5 ms | 64.5 ms | 64.5 ms | median | 1 |
| <a id="cpu-party-t17-n25-f8-batch32-at-once4"></a>cpu-party | 373 ms | 373 ms | 373 ms | median | 20 |
| <a id="cpu-party-attempt-t17-n25-f8-batch32-at-once4"></a>cpu-party-attempt | 57.1 ms | 57.1 ms | 57.1 ms | median | 128 |
| <a id="cpu-party-keygen-t17-n25-f8-batch32-at-once4"></a>cpu-party-keygen | 38.2 ms | 38.2 ms | 38.2 ms | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-batch32-at-once4"></a>cpu-party-mean | 362 ms | 362 ms | 362 ms | median | 20 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-batch32-at-once4"></a>cpu-party-mean-keygen | 37 ms | 37 ms | 37 ms | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-batch32-at-once4"></a>cpu-party-mean-offline | 354 ms | 354 ms | 354 ms | median | 20 |
| <a id="cpu-party-mean-online-t17-n25-f8-batch32-at-once4"></a>cpu-party-mean-online | 7.28 ms | 7.28 ms | 7.28 ms | median | 20 |
| <a id="cpu-party-mean-reshare-t17-n25-f8-batch32-at-once4"></a>cpu-party-mean-reshare | 91.3 ms | 91.3 ms | 91.3 ms | median | 1 |
| <a id="cpu-party-offline-t17-n25-f8-batch32-at-once4"></a>cpu-party-offline | 366 ms | 366 ms | 366 ms | median | 20 |
| <a id="cpu-party-online-t17-n25-f8-batch32-at-once4"></a>cpu-party-online | 7.4 ms | 7.4 ms | 7.4 ms | median | 20 |
| <a id="cpu-party-reshare-t17-n25-f8-batch32-at-once4"></a>cpu-party-reshare | 108 ms | 108 ms | 108 ms | median | 1 |
| <a id="in-bytes-keygen-t17-n25-f8-batch32-at-once4"></a>in-bytes-keygen | 734 kB | 734 kB | 734 kB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-batch32-at-once4"></a>in-bytes-later | 5.3 MB | 5.3 MB | 5.3 MB | mean | 20 |
| <a id="in-bytes-offline-t17-n25-f8-batch32-at-once4"></a>in-bytes-offline | 4.85 MB | 4.85 MB | 4.85 MB | mean | 20 |
| <a id="in-bytes-online-t17-n25-f8-batch32-at-once4"></a>in-bytes-online | 451 kB | 451 kB | 451 kB | mean | 20 |
| <a id="in-bytes-reshare-t17-n25-f8-batch32-at-once4"></a>in-bytes-reshare | 1.09 MB | 1.09 MB | 1.09 MB | mean | 1 |
| <a id="rounds-keygen-t17-n25-f8-batch32-at-once4"></a>rounds-keygen | 18 | 18 | 18 | mean | 1 |
| <a id="rounds-offline-t17-n25-f8-batch32-at-once4"></a>rounds-offline | 21 | 21 | 21 | mean | 4 |
| <a id="rounds-online-t17-n25-f8-batch32-at-once4"></a>rounds-online | 5.25 | 5.25 | 5.25 | mean | 20 |
| <a id="rounds-reshare-t17-n25-f8-batch32-at-once4"></a>rounds-reshare | 9 | 9 | 9 | mean | 1 |
| <a id="store-t17-n25-f8-batch32-at-once4"></a>store | 233 kB | 233 kB | 233 kB | mean | 1 |
| <a id="store-pool-t17-n25-f8-batch32-at-once4"></a>store-pool | 918 kB | 918 kB | 918 kB | mean | 1 |
| <a id="store-proof-t17-n25-f8-batch32-at-once4"></a>store-proof | 616 kB | 616 kB | 616 kB | mean | 1 |
| <a id="wall-t17-n25-f8-batch32-at-once4"></a>wall | 922 ms | 922 ms | 922 ms | median | 20 |
| <a id="wall-first-t17-n25-f8-batch32-at-once4"></a>wall-first | 4.5 s | 4.5 s | 4.5 s | median | 1 |
| <a id="wall-keygen-t17-n25-f8-batch32-at-once4"></a>wall-keygen | 81.8 ms | 81.8 ms | 81.8 ms | median | 1 |
| <a id="wall-offline-t17-n25-f8-batch32-at-once4"></a>wall-offline | 899 ms | 899 ms | 899 ms | median | 20 |
| <a id="wall-online-t17-n25-f8-batch32-at-once4"></a>wall-online | 23.8 ms | 23.8 ms | 23.8 ms | median | 20 |
| <a id="wall-reshare-t17-n25-f8-batch32-at-once4"></a>wall-reshare | 182 ms | 182 ms | 182 ms | median | 1 |

<a id="t17-n25-f8-batch32"></a>

## t = 17, n = 25, f = 8, batch = 32

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-t17-n25-f8-batch32"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |

<a id="t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>

## t = 67, n = 100, f = 33, batch = 16, faults = f send false shares, signatures = 5, at once = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>accept | 0.219 | 0.219 | 0.219 | mean | 32 |
| <a id="attempts-fault-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>attempts-fault | 16 | 16 | 16 | mean | 1 |
| <a id="bytes-attempt-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>bytes-attempt | 779 kB | 779 kB | 779 kB | mean | 16 |
| <a id="bytes-fault-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>bytes-fault | 10.6 MB | 10.6 MB | 10.6 MB | mean | 1 |
| <a id="bytes-first-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>bytes-first | 10.6 MB | 10.6 MB | 10.6 MB | mean | 1 |
| <a id="bytes-later-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>bytes-later | 3.36 MB | 3.36 MB | 3.36 MB | mean | 7 |
| <a id="bytes-offline-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>bytes-offline | 3.29 MB | 3.29 MB | 3.29 MB | mean | 7 |
| <a id="bytes-online-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>bytes-online | 70.4 kB | 70.4 kB | 70.4 kB | mean | 7 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>coordinator-bytes-later | 426 MB | 426 MB | 426 MB | mean | 7 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>coordinator-bytes-offline | 338 MB | 338 MB | 338 MB | mean | 7 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>coordinator-bytes-online | 87.5 MB | 87.5 MB | 87.5 MB | mean | 7 |
| <a id="cpu-coordinator-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-coordinator | 1.32 s | 1.32 s | 1.32 s | median | 7 |
| <a id="cpu-coordinator-attempt-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-coordinator-attempt | 234 ms | 234 ms | 234 ms | median | 16 |
| <a id="cpu-coordinator-fault-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-coordinator-fault | 4.88 s | 4.88 s | 4.88 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-coordinator-offline | 1.23 s | 1.23 s | 1.23 s | median | 7 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-coordinator-online | 93.2 ms | 93.2 ms | 93.2 ms | median | 7 |
| <a id="cpu-party-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-party | 615 ms | 615 ms | 615 ms | median | 7 |
| <a id="cpu-party-attempt-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-party-attempt | 135 ms | 135 ms | 135 ms | median | 16 |
| <a id="cpu-party-fault-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-party-fault | 1.91 s | 1.91 s | 1.91 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-party-mean | 601 ms | 601 ms | 601 ms | median | 7 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-party-mean-offline | 558 ms | 558 ms | 558 ms | median | 7 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-party-mean-online | 43.4 ms | 43.4 ms | 43.4 ms | median | 7 |
| <a id="cpu-party-offline-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-party-offline | 572 ms | 572 ms | 572 ms | median | 7 |
| <a id="cpu-party-online-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>cpu-party-online | 44.4 ms | 44.4 ms | 44.4 ms | median | 7 |
| <a id="in-bytes-later-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>in-bytes-later | 5.32 MB | 5.32 MB | 5.32 MB | mean | 7 |
| <a id="in-bytes-offline-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>in-bytes-offline | 4.02 MB | 4.02 MB | 4.02 MB | mean | 7 |
| <a id="in-bytes-online-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>in-bytes-online | 1.3 MB | 1.3 MB | 1.3 MB | mean | 7 |
| <a id="rounds-fault-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>rounds-fault | 21 | 21 | 21 | mean | 1 |
| <a id="rounds-offline-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>rounds-online | 11.4 | 11.4 | 11.4 | mean | 7 |
| <a id="store-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>store | 892 kB | 892 kB | 892 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>store-pool | 459 kB | 459 kB | 459 kB | mean | 1 |
| <a id="wall-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>wall | 1.99 s | 1.99 s | 1.99 s | median | 7 |
| <a id="wall-first-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>wall-first | 6.96 s | 6.96 s | 6.96 s | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>wall-offline | 1.85 s | 1.85 s | 1.85 s | median | 7 |
| <a id="wall-online-t67-n100-f33-batch16-faults-f-send-false-shares-signatures5-at-once1"></a>wall-online | 144 ms | 144 ms | 144 ms | median | 7 |

<a id="t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>

## t = 67, n = 100, f = 33, batch = 16, faults = f silent, signatures = 5, at once = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>accept | 0.219 | 0.219 | 0.219 | mean | 32 |
| <a id="attempts-fault-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>attempts-fault | 16 | 16 | 16 | mean | 1 |
| <a id="bytes-attempt-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>bytes-attempt | 779 kB | 779 kB | 779 kB | mean | 16 |
| <a id="bytes-fault-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>bytes-fault | 15.3 MB | 15.3 MB | 15.3 MB | mean | 1 |
| <a id="bytes-first-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>bytes-first | 15.3 MB | 15.3 MB | 15.3 MB | mean | 1 |
| <a id="bytes-later-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>bytes-later | 4.04 MB | 4.04 MB | 4.04 MB | mean | 7 |
| <a id="bytes-offline-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>bytes-offline | 3.97 MB | 3.97 MB | 3.97 MB | mean | 7 |
| <a id="bytes-online-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>bytes-online | 70.4 kB | 70.4 kB | 70.4 kB | mean | 7 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>coordinator-bytes-later | 395 MB | 395 MB | 395 MB | mean | 7 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>coordinator-bytes-offline | 308 MB | 308 MB | 308 MB | mean | 7 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>coordinator-bytes-online | 87.3 MB | 87.3 MB | 87.3 MB | mean | 7 |
| <a id="cpu-coordinator-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-coordinator | 1.52 s | 1.52 s | 1.52 s | median | 7 |
| <a id="cpu-coordinator-attempt-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-coordinator-attempt | 235 ms | 235 ms | 235 ms | median | 16 |
| <a id="cpu-coordinator-fault-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-coordinator-fault | 6.19 s | 6.19 s | 6.19 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-coordinator-offline | 1.42 s | 1.42 s | 1.42 s | median | 7 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-coordinator-online | 101 ms | 101 ms | 101 ms | median | 7 |
| <a id="cpu-party-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-party | 757 ms | 757 ms | 757 ms | median | 7 |
| <a id="cpu-party-attempt-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-party-attempt | 134 ms | 134 ms | 134 ms | median | 16 |
| <a id="cpu-party-fault-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-party-fault | 2.89 s | 2.89 s | 2.89 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-party-mean | 740 ms | 740 ms | 740 ms | median | 7 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-party-mean-offline | 697 ms | 697 ms | 697 ms | median | 7 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-party-mean-online | 42.8 ms | 42.8 ms | 42.8 ms | median | 7 |
| <a id="cpu-party-offline-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-party-offline | 715 ms | 715 ms | 715 ms | median | 7 |
| <a id="cpu-party-online-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>cpu-party-online | 43.7 ms | 43.7 ms | 43.7 ms | median | 7 |
| <a id="in-bytes-later-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>in-bytes-later | 5.32 MB | 5.32 MB | 5.32 MB | mean | 7 |
| <a id="in-bytes-offline-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>in-bytes-offline | 4.02 MB | 4.02 MB | 4.02 MB | mean | 7 |
| <a id="in-bytes-online-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>in-bytes-online | 1.3 MB | 1.3 MB | 1.3 MB | mean | 7 |
| <a id="rounds-fault-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>rounds-fault | 22 | 22 | 22 | mean | 1 |
| <a id="rounds-offline-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 1 |
| <a id="rounds-online-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>rounds-online | 11.4 | 11.4 | 11.4 | mean | 7 |
| <a id="store-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>store | 892 kB | 892 kB | 892 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>store-pool | 459 kB | 459 kB | 459 kB | mean | 1 |
| <a id="wall-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>wall | 2.33 s | 2.33 s | 2.33 s | median | 7 |
| <a id="wall-first-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>wall-first | 9.26 s | 9.26 s | 9.26 s | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>wall-offline | 2.18 s | 2.18 s | 2.18 s | median | 7 |
| <a id="wall-online-t67-n100-f33-batch16-faults-f-silent-signatures5-at-once1"></a>wall-online | 148 ms | 148 ms | 148 ms | median | 7 |

<a id="t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>

## t = 67, n = 100, f = 33, batch = 16, faults = one spoils a batch, signatures = 5, at once = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>accept | 0.156 | 0.156 | 0.156 | mean | 32 |
| <a id="attempts-fault-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>attempts-fault | 0 | 0 | 0 | mean | 1 |
| <a id="bytes-attempt-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>bytes-attempt | 665 kB | 665 kB | 665 kB | mean | 32 |
| <a id="bytes-fault-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>bytes-fault | 10.6 MB | 10.6 MB | 10.6 MB | mean | 1 |
| <a id="bytes-first-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>bytes-first | 21.4 MB | 21.4 MB | 21.4 MB | mean | 1 |
| <a id="bytes-later-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>bytes-later | 6.48 MB | 6.48 MB | 6.48 MB | mean | 5 |
| <a id="bytes-offline-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>bytes-offline | 6.37 MB | 6.37 MB | 6.37 MB | mean | 5 |
| <a id="bytes-online-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>bytes-online | 104 kB | 104 kB | 104 kB | mean | 5 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>coordinator-bytes-later | 1.05 GB | 1.05 GB | 1.05 GB | mean | 5 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>coordinator-bytes-offline | 868 MB | 868 MB | 868 MB | mean | 5 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>coordinator-bytes-online | 182 MB | 182 MB | 182 MB | mean | 5 |
| <a id="cpu-coordinator-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-coordinator | 37.5 s | 37.5 s | 37.5 s | median | 5 |
| <a id="cpu-coordinator-attempt-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-coordinator-attempt | 317 ms | 317 ms | 317 ms | median | 32 |
| <a id="cpu-coordinator-fault-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-coordinator-fault | 176 s | 176 s | 176 s | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-coordinator-offline | 37.3 s | 37.3 s | 37.3 s | median | 5 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-coordinator-online | 224 ms | 224 ms | 224 ms | median | 5 |
| <a id="cpu-party-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-party | 1.18 s | 1.18 s | 1.18 s | median | 5 |
| <a id="cpu-party-attempt-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-party-attempt | 117 ms | 117 ms | 117 ms | median | 32 |
| <a id="cpu-party-fault-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-party-fault | 1.9 s | 1.9 s | 1.9 s | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-party-mean | 1.15 s | 1.15 s | 1.15 s | median | 5 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-party-mean-offline | 1.09 s | 1.09 s | 1.09 s | median | 5 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-party-mean-online | 60 ms | 60 ms | 60 ms | median | 5 |
| <a id="cpu-party-offline-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-party-offline | 1.12 s | 1.12 s | 1.12 s | median | 5 |
| <a id="cpu-party-online-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>cpu-party-online | 61.3 ms | 61.3 ms | 61.3 ms | median | 5 |
| <a id="in-bytes-later-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>in-bytes-later | 10.6 MB | 10.6 MB | 10.6 MB | mean | 5 |
| <a id="in-bytes-offline-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>in-bytes-offline | 8.73 MB | 8.73 MB | 8.73 MB | mean | 5 |
| <a id="in-bytes-online-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>in-bytes-online | 1.84 MB | 1.84 MB | 1.84 MB | mean | 5 |
| <a id="rounds-fault-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>rounds-fault | 23 | 23 | 23 | mean | 1 |
| <a id="rounds-offline-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 2 |
| <a id="rounds-online-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>rounds-online | 15.2 | 15.2 | 15.2 | mean | 5 |
| <a id="store-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>store | 892 kB | 892 kB | 892 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>store-pool | 459 kB | 459 kB | 459 kB | mean | 1 |
| <a id="wall-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>wall | 38.8 s | 38.8 s | 38.8 s | median | 5 |
| <a id="wall-first-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>wall-first | 186 s | 186 s | 186 s | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>wall-offline | 38.5 s | 38.5 s | 38.5 s | median | 5 |
| <a id="wall-online-t67-n100-f33-batch16-faults-one-spoils-a-batch-signatures5-at-once1"></a>wall-online | 295 ms | 295 ms | 295 ms | median | 5 |

<a id="t67-n100-f33-batch16-at-once1"></a>

## t = 67, n = 100, f = 33, batch = 16, at once = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch16-at-once1"></a>accept | 0.125 | 0.104 | 0.156 | mean | 80 |
| <a id="bytes-attempt-t67-n100-f33-batch16-at-once1"></a>bytes-attempt | 662 kB | 662 kB | 662 kB | mean | 80 |
| <a id="bytes-first-t67-n100-f33-batch16-at-once1"></a>bytes-first | 10.6 MB | 10.6 MB | 10.6 MB | mean | 2 |
| <a id="bytes-keygen-t67-n100-f33-batch16-at-once1"></a>bytes-keygen | 326 kB | 326 kB | 326 kB | mean | 2 |
| <a id="bytes-later-t67-n100-f33-batch16-at-once1"></a>bytes-later | 5.43 MB | 4.34 MB | 6.51 MB | mean | 10 |
| <a id="bytes-offline-t67-n100-f33-batch16-at-once1"></a>bytes-offline | 5.3 MB | 4.24 MB | 6.36 MB | mean | 10 |
| <a id="bytes-online-t67-n100-f33-batch16-at-once1"></a>bytes-online | 129 kB | 104 kB | 154 kB | mean | 10 |
| <a id="bytes-reshare-t67-n100-f33-batch16-at-once1"></a>bytes-reshare | 975 kB | 975 kB | 975 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch16-at-once1"></a>coordinator-bytes-keygen | 323 MB | 323 MB | 323 MB | mean | 2 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch16-at-once1"></a>coordinator-bytes-later | 959 MB | 767 MB | 1.15 GB | mean | 10 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch16-at-once1"></a>coordinator-bytes-offline | 729 MB | 583 MB | 875 MB | mean | 10 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch16-at-once1"></a>coordinator-bytes-online | 230 MB | 184 MB | 276 MB | mean | 10 |
| <a id="coordinator-bytes-reshare-t67-n100-f33-batch16-at-once1"></a>coordinator-bytes-reshare | 564 MB | 564 MB | 564 MB | mean | 2 |
| <a id="cpu-coordinator-t67-n100-f33-batch16-at-once1"></a>cpu-coordinator | 2.96 s | 2.63 s | 3.28 s | median | 10 |
| <a id="cpu-coordinator-attempt-t67-n100-f33-batch16-at-once1"></a>cpu-coordinator-attempt | 330 ms | 326 ms | 333 ms | median | 80 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch16-at-once1"></a>cpu-coordinator-keygen | 325 ms | 303 ms | 348 ms | median | 2 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch16-at-once1"></a>cpu-coordinator-offline | 2.65 s | 2.35 s | 2.94 s | median | 10 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch16-at-once1"></a>cpu-coordinator-online | 309 ms | 277 ms | 341 ms | median | 10 |
| <a id="cpu-coordinator-reshare-t67-n100-f33-batch16-at-once1"></a>cpu-coordinator-reshare | 761 ms | 758 ms | 765 ms | median | 2 |
| <a id="cpu-party-t67-n100-f33-batch16-at-once1"></a>cpu-party | 1.02 s | 918 ms | 1.12 s | median | 10 |
| <a id="cpu-party-attempt-t67-n100-f33-batch16-at-once1"></a>cpu-party-attempt | 118 ms | 118 ms | 118 ms | median | 80 |
| <a id="cpu-party-keygen-t67-n100-f33-batch16-at-once1"></a>cpu-party-keygen | 204 ms | 202 ms | 207 ms | median | 2 |
| <a id="cpu-party-mean-t67-n100-f33-batch16-at-once1"></a>cpu-party-mean | 984 ms | 884 ms | 1.08 s | median | 10 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch16-at-once1"></a>cpu-party-mean-keygen | 192 ms | 192 ms | 193 ms | median | 2 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch16-at-once1"></a>cpu-party-mean-offline | 908 ms | 816 ms | 1 s | median | 10 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch16-at-once1"></a>cpu-party-mean-online | 75.2 ms | 67.6 ms | 82.8 ms | median | 10 |
| <a id="cpu-party-mean-reshare-t67-n100-f33-batch16-at-once1"></a>cpu-party-mean-reshare | 558 ms | 557 ms | 559 ms | median | 2 |
| <a id="cpu-party-offline-t67-n100-f33-batch16-at-once1"></a>cpu-party-offline | 946 ms | 850 ms | 1.04 s | median | 10 |
| <a id="cpu-party-online-t67-n100-f33-batch16-at-once1"></a>cpu-party-online | 77.7 ms | 70.2 ms | 85.2 ms | median | 10 |
| <a id="cpu-party-reshare-t67-n100-f33-batch16-at-once1"></a>cpu-party-reshare | 610 ms | 599 ms | 620 ms | median | 2 |
| <a id="in-bytes-keygen-t67-n100-f33-batch16-at-once1"></a>in-bytes-keygen | 3.23 MB | 3.23 MB | 3.23 MB | mean | 2 |
| <a id="in-bytes-later-t67-n100-f33-batch16-at-once1"></a>in-bytes-later | 9.59 MB | 7.67 MB | 11.5 MB | mean | 10 |
| <a id="in-bytes-offline-t67-n100-f33-batch16-at-once1"></a>in-bytes-offline | 7.29 MB | 5.83 MB | 8.75 MB | mean | 10 |
| <a id="in-bytes-online-t67-n100-f33-batch16-at-once1"></a>in-bytes-online | 2.3 MB | 1.84 MB | 2.76 MB | mean | 10 |
| <a id="in-bytes-reshare-t67-n100-f33-batch16-at-once1"></a>in-bytes-reshare | 5.64 MB | 5.64 MB | 5.64 MB | mean | 2 |
| <a id="rounds-keygen-t67-n100-f33-batch16-at-once1"></a>rounds-keygen | 18 | 18 | 18 | mean | 2 |
| <a id="rounds-offline-t67-n100-f33-batch16-at-once1"></a>rounds-offline | 21 | 21 | 21 | mean | 5 |
| <a id="rounds-online-t67-n100-f33-batch16-at-once1"></a>rounds-online | 18.5 | 15.2 | 21.8 | mean | 10 |
| <a id="rounds-reshare-t67-n100-f33-batch16-at-once1"></a>rounds-reshare | 9 | 9 | 9 | mean | 2 |
| <a id="store-t67-n100-f33-batch16-at-once1"></a>store | 892 kB | 892 kB | 892 kB | mean | 2 |
| <a id="store-pool-t67-n100-f33-batch16-at-once1"></a>store-pool | 459 kB | 459 kB | 459 kB | mean | 1 |
| <a id="store-proof-t67-n100-f33-batch16-at-once1"></a>store-proof | 2.6 MB | 2.6 MB | 2.6 MB | mean | 2 |
| <a id="wall-t67-n100-f33-batch16-at-once1"></a>wall | 4.11 s | 3.66 s | 4.55 s | median | 10 |
| <a id="wall-first-t67-n100-f33-batch16-at-once1"></a>wall-first | 7.52 s | 7.45 s | 7.6 s | median | 2 |
| <a id="wall-keygen-t67-n100-f33-batch16-at-once1"></a>wall-keygen | 547 ms | 532 ms | 563 ms | median | 2 |
| <a id="wall-offline-t67-n100-f33-batch16-at-once1"></a>wall-offline | 3.71 s | 3.31 s | 4.12 s | median | 10 |
| <a id="wall-online-t67-n100-f33-batch16-at-once1"></a>wall-online | 397 ms | 356 ms | 437 ms | median | 10 |
| <a id="wall-reshare-t67-n100-f33-batch16-at-once1"></a>wall-reshare | 1.43 s | 1.41 s | 1.45 s | median | 2 |

<a id="t67-n100-f33-batch16-at-once4"></a>

## t = 67, n = 100, f = 33, batch = 16, at once = 4

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t67-n100-f33-batch16-at-once4"></a>accept | 0.219 | 0.219 | 0.219 | mean | 32 |
| <a id="bytes-attempt-t67-n100-f33-batch16-at-once4"></a>bytes-attempt | 662 kB | 662 kB | 662 kB | mean | 32 |
| <a id="bytes-first-t67-n100-f33-batch16-at-once4"></a>bytes-first | 10.6 MB | 10.6 MB | 10.6 MB | mean | 1 |
| <a id="bytes-keygen-t67-n100-f33-batch16-at-once4"></a>bytes-keygen | 326 kB | 326 kB | 326 kB | mean | 1 |
| <a id="bytes-later-t67-n100-f33-batch16-at-once4"></a>bytes-later | 3.08 MB | 3.08 MB | 3.08 MB | mean | 7 |
| <a id="bytes-offline-t67-n100-f33-batch16-at-once4"></a>bytes-offline | 3.03 MB | 3.03 MB | 3.03 MB | mean | 7 |
| <a id="bytes-online-t67-n100-f33-batch16-at-once4"></a>bytes-online | 53.3 kB | 53.3 kB | 53.3 kB | mean | 7 |
| <a id="bytes-reshare-t67-n100-f33-batch16-at-once4"></a>bytes-reshare | 975 kB | 975 kB | 975 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t67-n100-f33-batch16-at-once4"></a>coordinator-bytes-keygen | 323 MB | 323 MB | 323 MB | mean | 1 |
| <a id="coordinator-bytes-later-t67-n100-f33-batch16-at-once4"></a>coordinator-bytes-later | 553 MB | 553 MB | 553 MB | mean | 7 |
| <a id="coordinator-bytes-offline-t67-n100-f33-batch16-at-once4"></a>coordinator-bytes-offline | 417 MB | 417 MB | 417 MB | mean | 7 |
| <a id="coordinator-bytes-online-t67-n100-f33-batch16-at-once4"></a>coordinator-bytes-online | 137 MB | 137 MB | 137 MB | mean | 7 |
| <a id="coordinator-bytes-reshare-t67-n100-f33-batch16-at-once4"></a>coordinator-bytes-reshare | 564 MB | 564 MB | 564 MB | mean | 1 |
| <a id="cpu-coordinator-t67-n100-f33-batch16-at-once4"></a>cpu-coordinator | 1.66 s | 1.66 s | 1.66 s | median | 7 |
| <a id="cpu-coordinator-attempt-t67-n100-f33-batch16-at-once4"></a>cpu-coordinator-attempt | 322 ms | 322 ms | 322 ms | median | 32 |
| <a id="cpu-coordinator-keygen-t67-n100-f33-batch16-at-once4"></a>cpu-coordinator-keygen | 287 ms | 287 ms | 287 ms | median | 1 |
| <a id="cpu-coordinator-offline-t67-n100-f33-batch16-at-once4"></a>cpu-coordinator-offline | 1.47 s | 1.47 s | 1.47 s | median | 7 |
| <a id="cpu-coordinator-online-t67-n100-f33-batch16-at-once4"></a>cpu-coordinator-online | 186 ms | 186 ms | 186 ms | median | 7 |
| <a id="cpu-coordinator-reshare-t67-n100-f33-batch16-at-once4"></a>cpu-coordinator-reshare | 761 ms | 761 ms | 761 ms | median | 1 |
| <a id="cpu-party-t67-n100-f33-batch16-at-once4"></a>cpu-party | 564 ms | 564 ms | 564 ms | median | 7 |
| <a id="cpu-party-attempt-t67-n100-f33-batch16-at-once4"></a>cpu-party-attempt | 115 ms | 115 ms | 115 ms | median | 32 |
| <a id="cpu-party-keygen-t67-n100-f33-batch16-at-once4"></a>cpu-party-keygen | 199 ms | 199 ms | 199 ms | median | 1 |
| <a id="cpu-party-mean-t67-n100-f33-batch16-at-once4"></a>cpu-party-mean | 552 ms | 552 ms | 552 ms | median | 7 |
| <a id="cpu-party-mean-keygen-t67-n100-f33-batch16-at-once4"></a>cpu-party-mean-keygen | 192 ms | 192 ms | 192 ms | median | 1 |
| <a id="cpu-party-mean-offline-t67-n100-f33-batch16-at-once4"></a>cpu-party-mean-offline | 515 ms | 515 ms | 515 ms | median | 7 |
| <a id="cpu-party-mean-online-t67-n100-f33-batch16-at-once4"></a>cpu-party-mean-online | 37.6 ms | 37.6 ms | 37.6 ms | median | 7 |
| <a id="cpu-party-mean-reshare-t67-n100-f33-batch16-at-once4"></a>cpu-party-mean-reshare | 552 ms | 552 ms | 552 ms | median | 1 |
| <a id="cpu-party-offline-t67-n100-f33-batch16-at-once4"></a>cpu-party-offline | 527 ms | 527 ms | 527 ms | median | 7 |
| <a id="cpu-party-online-t67-n100-f33-batch16-at-once4"></a>cpu-party-online | 38.6 ms | 38.6 ms | 38.6 ms | median | 7 |
| <a id="cpu-party-reshare-t67-n100-f33-batch16-at-once4"></a>cpu-party-reshare | 574 ms | 574 ms | 574 ms | median | 1 |
| <a id="in-bytes-keygen-t67-n100-f33-batch16-at-once4"></a>in-bytes-keygen | 3.23 MB | 3.23 MB | 3.23 MB | mean | 1 |
| <a id="in-bytes-later-t67-n100-f33-batch16-at-once4"></a>in-bytes-later | 5.53 MB | 5.53 MB | 5.53 MB | mean | 7 |
| <a id="in-bytes-offline-t67-n100-f33-batch16-at-once4"></a>in-bytes-offline | 4.17 MB | 4.17 MB | 4.17 MB | mean | 7 |
| <a id="in-bytes-online-t67-n100-f33-batch16-at-once4"></a>in-bytes-online | 1.37 MB | 1.37 MB | 1.37 MB | mean | 7 |
| <a id="in-bytes-reshare-t67-n100-f33-batch16-at-once4"></a>in-bytes-reshare | 5.64 MB | 5.64 MB | 5.64 MB | mean | 1 |
| <a id="rounds-keygen-t67-n100-f33-batch16-at-once4"></a>rounds-keygen | 18 | 18 | 18 | mean | 1 |
| <a id="rounds-offline-t67-n100-f33-batch16-at-once4"></a>rounds-offline | 21 | 21 | 21 | mean | 2 |
| <a id="rounds-online-t67-n100-f33-batch16-at-once4"></a>rounds-online | 4.29 | 4.29 | 4.29 | mean | 7 |
| <a id="rounds-reshare-t67-n100-f33-batch16-at-once4"></a>rounds-reshare | 9 | 9 | 9 | mean | 1 |
| <a id="store-t67-n100-f33-batch16-at-once4"></a>store | 892 kB | 892 kB | 892 kB | mean | 1 |
| <a id="store-pool-t67-n100-f33-batch16-at-once4"></a>store-pool | 459 kB | 459 kB | 459 kB | mean | 1 |
| <a id="store-proof-t67-n100-f33-batch16-at-once4"></a>store-proof | 2.6 MB | 2.6 MB | 2.6 MB | mean | 1 |
| <a id="wall-t67-n100-f33-batch16-at-once4"></a>wall | 2.27 s | 2.27 s | 2.27 s | median | 7 |
| <a id="wall-first-t67-n100-f33-batch16-at-once4"></a>wall-first | 7.39 s | 7.39 s | 7.39 s | median | 1 |
| <a id="wall-keygen-t67-n100-f33-batch16-at-once4"></a>wall-keygen | 503 ms | 503 ms | 503 ms | median | 1 |
| <a id="wall-offline-t67-n100-f33-batch16-at-once4"></a>wall-offline | 2.04 s | 2.04 s | 2.04 s | median | 7 |
| <a id="wall-online-t67-n100-f33-batch16-at-once4"></a>wall-online | 226 ms | 226 ms | 226 ms | median | 7 |
| <a id="wall-reshare-t67-n100-f33-batch16-at-once4"></a>wall-reshare | 1.35 s | 1.35 s | 1.35 s | median | 1 |

<a id="t67-n100-f33-batch16"></a>

## t = 67, n = 100, f = 33, batch = 16

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-t67-n100-f33-batch16"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
