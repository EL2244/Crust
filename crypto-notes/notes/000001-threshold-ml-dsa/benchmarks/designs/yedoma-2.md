# Measured costs: Yedoma

T approve, and all N answer after the message, except at 7 of 10, where T do. Rows count the steady state, and the batch that fills the pool has its own rows. Bytes, rounds and times per signature vary with the row attempts-used, whose mean by design is 5.14 with one attempt at a time. The tables scale these rows, but not those with eight attempts at once. The scaling also covers the steps after the message that a signature makes once, so scaled rounds and bytes after the message lie up to 6% off the design's figures. At 9 of 25 the single run passed 0.26 of its attempts, so there scaled rounds, bytes and party time lie about a tenth above these figures, and bytes and path after the message more than a quarter above. Rows with guards are those of the sealed form. See the [page](../../ideas/test-hidden/yedoma.md), [specification](../../specs/yedoma.md), [yedoma](../../code/yedoma).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *guards*: the sealed form, with all its guards (yes) or the lean ones; *online*: parties that answer after the message, of whom T approve; *at-once*: attempts of one run after the message (above 1, the last run on a batch takes what is left, and no pass rate is given, since a run drops its other attempts at the first pass); *ahead*: nonces are made one batch ahead; *streams*: the generator of long streams; *slots*: gates that one message carries, with all holders online.

Costs of this design: *kept-used*: kept parts of nonces that runs have spent; *gates-used*: masks of the low part that runs have spent; *bands-used*: rounds that open places in doubt; *void-used*: attempts that their batch has closed; *bytes-fill*: bytes sent until the pool is full, in one batch, or in two if nonces are made ahead (in-bytes-fill, rounds-fill and cpu-party-fill sum in the same way); *bytes-attempt*: bytes sent for one attempt; *in-bytes-attempt*: bytes received for one attempt; *store-pool*: the pool of ready attempts, counted as if packed, with planes of bits in whole words (in memory it takes about 1.8 times as much).

This page has parts: [1](yedoma.md), 2.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh yedoma 2-of-3 5-of-9 3-of-7 5-of-13 ahead=yes at-once=1` | measured, 8 | `c43cfa9d38c0` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh yedoma guards=lean 2-of-4 3-of-7 4-of-10 5-of-13` | measured, 8 | `c43cfa9d38c0` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh yedoma guards=yes 3-of-7 4-of-10 5-of-13 7-of-10` | measured, 8 | `c43cfa9d38c0` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh yedoma 3-of-7 4-of-10 5-of-13 7-of-10` | measured, 8 | `c43cfa9d38c0` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh yedoma guards=yes 9-of-17` | measured, 8 | `c43cfa9d38c0` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh yedoma 9-of-17` | measured, 8 | `c43cfa9d38c0` |
| <a id="run-9"></a>9 | `taskset -c 0-7 bash code/bench.sh yedoma streams=keccak 9-of-17 at-once=1 batches=2 runs=5 firsts=0` | measured, 8 | `c43cfa9d38c0` |
| <a id="run-10"></a>10 | `taskset -c 0-24 bash code/bench.sh yedoma 9-of-25 batches=8 runs=1` | measured, 25 | `c43cfa9d38c0` |

<a id="t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 4, n = 10, f = 3, online = 10, batch = 32, slots = 4, at-once = 1, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>accept | 0.207 | 0.181 | 0.234 | mean | 632 |
| <a id="attempts-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>attempts-used | 4.82 | 4.27 | 5.52 | mean | 131 |
| <a id="bands-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bands-used | 0.0763 | 0.069 | 0.0822 | mean | 131 |
| <a id="bytes-attempt-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-attempt | 14.5 kB | 14.5 kB | 14.6 kB | mean | 632 |
| <a id="bytes-fill-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-fill | 497 kB | 497 kB | 497 kB | mean | 2 |
| <a id="bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-keygen | 51.3 kB | 51.3 kB | 51.3 kB | mean | 2 |
| <a id="bytes-later-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-later | 70.2 kB | 62.5 kB | 79.8 kB | mean | 131 |
| <a id="bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-offline | 61.1 kB | 54 kB | 69.9 kB | mean | 131 |
| <a id="bytes-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-online | 9.08 kB | 8.45 kB | 9.88 kB | mean | 131 |
| <a id="coordinator-bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-keygen | 1.87 MB | 1.87 MB | 1.87 MB | mean | 2 |
| <a id="coordinator-bytes-later-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-later | 3.12 MB | 2.76 MB | 3.58 MB | mean | 131 |
| <a id="coordinator-bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-offline | 3.01 MB | 2.65 MB | 3.46 MB | mean | 131 |
| <a id="coordinator-bytes-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-online | 115 kB | 107 kB | 125 kB | mean | 131 |
| <a id="cpu-coordinator-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator | 7.26 ms | 6.8 ms | 7.72 ms | median | 131 |
| <a id="cpu-coordinator-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-keygen | 7.76 ms | 7.74 ms | 7.78 ms | median | 2 |
| <a id="cpu-coordinator-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-offline | 5.36 ms | 5 ms | 5.71 ms | median | 131 |
| <a id="cpu-coordinator-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-online | 1.91 ms | 1.8 ms | 2.01 ms | median | 131 |
| <a id="cpu-party-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party | 40.5 ms | 37.9 ms | 43.1 ms | median | 131 |
| <a id="cpu-party-fill-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-fill | 273 ms | 271 ms | 274 ms | median | 2 |
| <a id="cpu-party-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-keygen | 29.5 ms | 28.7 ms | 30.4 ms | median | 2 |
| <a id="cpu-party-mean-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean | 39.7 ms | 37.1 ms | 42.2 ms | median | 131 |
| <a id="cpu-party-mean-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-keygen | 28.3 ms | 27.6 ms | 29 ms | median | 2 |
| <a id="cpu-party-mean-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-offline | 33.8 ms | 31.6 ms | 36 ms | median | 131 |
| <a id="cpu-party-mean-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-online | 5.85 ms | 5.49 ms | 6.21 ms | median | 131 |
| <a id="cpu-party-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-offline | 34.3 ms | 32.1 ms | 36.5 ms | median | 131 |
| <a id="cpu-party-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-online | 6.28 ms | 5.89 ms | 6.66 ms | median | 131 |
| <a id="gates-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>gates-used | 1 | 1 | 1 | mean | 131 |
| <a id="in-bytes-attempt-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-attempt | 64.8 kB | 64.6 kB | 65.1 kB | mean | 632 |
| <a id="in-bytes-fill-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-fill | 2.41 MB | 2.41 MB | 2.41 MB | mean | 2 |
| <a id="in-bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-keygen | 187 kB | 187 kB | 187 kB | mean | 2 |
| <a id="in-bytes-later-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-later | 313 kB | 276 kB | 359 kB | mean | 131 |
| <a id="in-bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-offline | 301 kB | 265 kB | 346 kB | mean | 131 |
| <a id="in-bytes-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-online | 11.5 kB | 10.7 kB | 12.5 kB | mean | 131 |
| <a id="kept-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>kept-used | 1.71 | 1.4 | 2.1 | mean | 131 |
| <a id="rounds-fill-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-fill | 125 | 125 | 125 | mean | 2 |
| <a id="rounds-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-offline | 125 | 125 | 125 | mean | 20 |
| <a id="rounds-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online | 21 | 18.8 | 23.9 | mean | 131 |
| <a id="rounds-online-p90-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online-p90 | 35 | 17 | 85 | p90 | 131 |
| <a id="store-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>store | 31.7 kB | 31.7 kB | 31.7 kB | mean | 2 |
| <a id="store-pool-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>store-pool | 959 kB | 959 kB | 959 kB | mean | 1 |
| <a id="verify-bytes-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>void-used | 0 | 0 | 0 | mean | 131 |
| <a id="wall-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall | 52.3 ms | 48.8 ms | 55.7 ms | median | 131 |
| <a id="wall-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-keygen | 38.6 ms | 37.6 ms | 39.7 ms | median | 2 |
| <a id="wall-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-offline | 42.7 ms | 39.9 ms | 45.4 ms | median | 131 |
| <a id="wall-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online | 9.61 ms | 8.96 ms | 10.3 ms | median | 131 |
| <a id="wall-online-p90-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online-p90 | 16 ms | 7.32 ms | 42.4 ms | p90 | 131 |

<a id="t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 4, n = 10, f = 3, online = 10, batch = 32, slots = 4, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>accept | 0.196 | 0.191 | 0.2 | mean | 639 |
| <a id="attempts-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 5.12 | 5 | 5.25 | mean | 125 |
| <a id="bands-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.072 | 0.0469 | 0.0984 | mean | 125 |
| <a id="bytes-attempt-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 15.3 kB | 15.2 kB | 15.4 kB | mean | 640 |
| <a id="bytes-fill-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 531 kB | 531 kB | 531 kB | mean | 2 |
| <a id="bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 68.8 kB | 68.8 kB | 68.8 kB | mean | 2 |
| <a id="bytes-later-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 78.3 kB | 77 kB | 79.7 kB | mean | 125 |
| <a id="bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 69.2 kB | 68 kB | 70.5 kB | mean | 125 |
| <a id="bytes-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 9.13 kB | 9.07 kB | 9.19 kB | mean | 125 |
| <a id="coordinator-bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 1.87 MB | 1.87 MB | 1.87 MB | mean | 2 |
| <a id="coordinator-bytes-later-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 3.26 MB | 3.19 MB | 3.32 MB | mean | 125 |
| <a id="coordinator-bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 3.14 MB | 3.08 MB | 3.2 MB | mean | 125 |
| <a id="coordinator-bytes-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 117 kB | 116 kB | 118 kB | mean | 125 |
| <a id="cpu-coordinator-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 8.97 ms | 8.84 ms | 9.1 ms | median | 125 |
| <a id="cpu-coordinator-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 9.21 ms | 9.16 ms | 9.25 ms | median | 2 |
| <a id="cpu-coordinator-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 7.03 ms | 6.91 ms | 7.14 ms | median | 125 |
| <a id="cpu-coordinator-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.94 ms | 1.93 ms | 1.96 ms | median | 125 |
| <a id="cpu-party-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 42 ms | 41.6 ms | 42.4 ms | median | 125 |
| <a id="cpu-party-fill-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 280 ms | 279 ms | 282 ms | median | 2 |
| <a id="cpu-party-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 34.1 ms | 33.4 ms | 34.7 ms | median | 2 |
| <a id="cpu-party-mean-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 40.9 ms | 40.6 ms | 41.2 ms | median | 125 |
| <a id="cpu-party-mean-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 31.8 ms | 31.6 ms | 31.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 35.3 ms | 35 ms | 35.6 ms | median | 125 |
| <a id="cpu-party-mean-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 5.63 ms | 5.62 ms | 5.64 ms | median | 125 |
| <a id="cpu-party-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 36.1 ms | 35.8 ms | 36.4 ms | median | 125 |
| <a id="cpu-party-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 6.17 ms | 6.15 ms | 6.2 ms | median | 125 |
| <a id="gates-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1.01 | 1 | 1.02 | mean | 125 |
| <a id="in-bytes-attempt-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 63.7 kB | 63.5 kB | 64 kB | mean | 640 |
| <a id="in-bytes-fill-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 2.41 MB | 2.41 MB | 2.41 MB | mean | 2 |
| <a id="in-bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 187 kB | 187 kB | 187 kB | mean | 2 |
| <a id="in-bytes-later-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 326 kB | 320 kB | 333 kB | mean | 125 |
| <a id="in-bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 315 kB | 308 kB | 321 kB | mean | 125 |
| <a id="in-bytes-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 11.7 kB | 11.6 kB | 11.8 kB | mean | 125 |
| <a id="kept-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 1.6 | 1.57 | 1.62 | mean | 125 |
| <a id="rounds-fill-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 125 | 125 | 125 | mean | 2 |
| <a id="rounds-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 125 | 125 | 125 | mean | 20 |
| <a id="rounds-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 21.7 | 21.3 | 22 | mean | 125 |
| <a id="rounds-online-p90-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 42.2 | 16 | 81 | p90 | 125 |
| <a id="store-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 31.7 kB | 31.7 kB | 31.7 kB | mean | 2 |
| <a id="store-pool-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 959 kB | 959 kB | 959 kB | mean | 1 |
| <a id="verify-bytes-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0.008 | 0 | 0.0164 | mean | 125 |
| <a id="wall-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 54.2 ms | 54.1 ms | 54.3 ms | median | 125 |
| <a id="wall-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 45.2 ms | 44.4 ms | 46 ms | median | 2 |
| <a id="wall-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 45.5 ms | 45.4 ms | 45.6 ms | median | 125 |
| <a id="wall-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 8.68 ms | 8.65 ms | 8.7 ms | median | 125 |
| <a id="wall-online-p90-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 14.6 ms | 6.83 ms | 33.6 ms | p90 | 125 |

<a id="t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 4, n = 10, f = 3, online = 10, batch = 32, slots = 4, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>accept | 0.246 | 0.235 | 0.256 | mean | 622 |
| <a id="attempts-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>attempts-used | 4.07 | 3.9 | 4.25 | mean | 153 |
| <a id="bands-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.0719 | 0.0625 | 0.0822 | mean | 153 |
| <a id="bytes-attempt-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 14.4 kB | 14.4 kB | 14.4 kB | mean | 622 |
| <a id="bytes-fill-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 496 kB | 496 kB | 496 kB | mean | 2 |
| <a id="bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 50.4 kB | 50.4 kB | 50.4 kB | mean | 2 |
| <a id="bytes-later-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-later | 58.4 kB | 56 kB | 61 kB | mean | 153 |
| <a id="bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 51.7 kB | 49.3 kB | 54.4 kB | mean | 153 |
| <a id="bytes-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-online | 6.79 kB | 6.71 kB | 6.88 kB | mean | 153 |
| <a id="coordinator-bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.87 MB | 1.87 MB | 1.87 MB | mean | 2 |
| <a id="coordinator-bytes-later-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.66 MB | 2.54 MB | 2.78 MB | mean | 153 |
| <a id="coordinator-bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.55 MB | 2.44 MB | 2.67 MB | mean | 153 |
| <a id="coordinator-bytes-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 105 kB | 103 kB | 108 kB | mean | 153 |
| <a id="cpu-coordinator-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 5.82 ms | 5.67 ms | 5.97 ms | median | 153 |
| <a id="cpu-coordinator-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 7.26 ms | 7.26 ms | 7.26 ms | median | 2 |
| <a id="cpu-coordinator-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 4.24 ms | 4.12 ms | 4.35 ms | median | 153 |
| <a id="cpu-coordinator-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.59 ms | 1.55 ms | 1.62 ms | median | 153 |
| <a id="cpu-party-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party | 35.1 ms | 34.3 ms | 36 ms | median | 153 |
| <a id="cpu-party-fill-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 281 ms | 278 ms | 284 ms | median | 2 |
| <a id="cpu-party-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 31.4 ms | 31.3 ms | 31.5 ms | median | 2 |
| <a id="cpu-party-mean-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 33.8 ms | 33.1 ms | 34.6 ms | median | 153 |
| <a id="cpu-party-mean-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 30.2 ms | 30.1 ms | 30.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 29 ms | 28.3 ms | 29.7 ms | median | 153 |
| <a id="cpu-party-mean-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 4.83 ms | 4.77 ms | 4.88 ms | median | 153 |
| <a id="cpu-party-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 29.8 ms | 29 ms | 30.5 ms | median | 153 |
| <a id="cpu-party-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 5.43 ms | 5.36 ms | 5.5 ms | median | 153 |
| <a id="gates-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 153 |
| <a id="in-bytes-attempt-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 65.4 kB | 65.3 kB | 65.6 kB | mean | 622 |
| <a id="in-bytes-fill-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 2.41 MB | 2.41 MB | 2.41 MB | mean | 2 |
| <a id="in-bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 187 kB | 187 kB | 187 kB | mean | 2 |
| <a id="in-bytes-later-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 266 kB | 255 kB | 279 kB | mean | 153 |
| <a id="in-bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 256 kB | 244 kB | 268 kB | mean | 153 |
| <a id="in-bytes-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 10.5 kB | 10.3 kB | 10.8 kB | mean | 153 |
| <a id="kept-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>kept-used | 1.42 | 1.38 | 1.48 | mean | 153 |
| <a id="rounds-fill-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 125 | 125 | 125 | mean | 2 |
| <a id="rounds-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 125 | 125 | 125 | mean | 20 |
| <a id="rounds-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online | 19.2 | 18.6 | 19.9 | mean | 153 |
| <a id="rounds-online-p90-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 34 | 15 | 59 | p90 | 153 |
| <a id="store-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>store | 31 kB | 31 kB | 31 kB | mean | 2 |
| <a id="store-pool-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>store-pool | 959 kB | 959 kB | 959 kB | mean | 1 |
| <a id="verify-bytes-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 153 |
| <a id="wall-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>wall | 43.5 ms | 42.5 ms | 44.4 ms | median | 153 |
| <a id="wall-keygen-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 40.6 ms | 40.5 ms | 40.7 ms | median | 2 |
| <a id="wall-offline-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-offline | 36 ms | 35.1 ms | 36.9 ms | median | 153 |
| <a id="wall-online-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online | 7.47 ms | 7.41 ms | 7.52 ms | median | 153 |
| <a id="wall-online-p90-t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 12.5 ms | 6.1 ms | 21.3 ms | p90 | 153 |

<a id="t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 4, n = 10, f = 3, online = 10, batch = 8, slots = 4, at-once = 1, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-first | 157 kB | 142 kB | 247 kB | mean | 8 |
| <a id="wall-first-t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-first | 137 ms | 136 ms | 138 ms | median | 8 |

<a id="t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 4, n = 10, f = 3, online = 10, batch = 8, slots = 4, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 177 kB | 176 kB | 180 kB | mean | 8 |
| <a id="wall-first-t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 145 ms | 143 ms | 147 ms | median | 8 |

<a id="t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 4, n = 10, f = 3, online = 10, batch = 8, slots = 4, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-first | 141 kB | 140 kB | 142 kB | mean | 8 |
| <a id="wall-first-t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-first | 142 ms | 141 ms | 143 ms | median | 8 |

<a id="t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 4, n = 10, f = 3, online = 10, batch = 32, slots = 4, at-once = 8, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>attempts-used | 10.5 | 9.7 | 11.4 | mean | 61 |
| <a id="bands-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bands-used | 0.0164 | 0 | 0.0303 | mean | 61 |
| <a id="bytes-attempt-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-attempt | 13.2 kB | 13.2 kB | 13.2 kB | mean | 640 |
| <a id="bytes-fill-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-fill | 497 kB | 497 kB | 497 kB | mean | 2 |
| <a id="bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-keygen | 51.3 kB | 51.3 kB | 51.3 kB | mean | 2 |
| <a id="bytes-later-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-later | 139 kB | 128 kB | 151 kB | mean | 61 |
| <a id="bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-offline | 129 kB | 119 kB | 141 kB | mean | 61 |
| <a id="bytes-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-online | 9.46 kB | 9.16 kB | 9.8 kB | mean | 61 |
| <a id="coordinator-bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-keygen | 1.87 MB | 1.87 MB | 1.87 MB | mean | 2 |
| <a id="coordinator-bytes-later-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-later | 6.59 MB | 6.13 MB | 7.14 MB | mean | 61 |
| <a id="coordinator-bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-offline | 6.41 MB | 5.95 MB | 6.95 MB | mean | 61 |
| <a id="coordinator-bytes-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-online | 185 kB | 178 kB | 194 kB | mean | 61 |
| <a id="cpu-coordinator-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator | 13.9 ms | 13.3 ms | 14.5 ms | median | 61 |
| <a id="cpu-coordinator-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-keygen | 7.88 ms | 7.84 ms | 7.92 ms | median | 2 |
| <a id="cpu-coordinator-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-offline | 11.9 ms | 11.3 ms | 12.4 ms | median | 61 |
| <a id="cpu-coordinator-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-online | 2.01 ms | 1.98 ms | 2.04 ms | median | 61 |
| <a id="cpu-party-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party | 80.8 ms | 77.9 ms | 83.7 ms | median | 61 |
| <a id="cpu-party-fill-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-fill | 278 ms | 277 ms | 279 ms | median | 2 |
| <a id="cpu-party-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-keygen | 34.3 ms | 33.1 ms | 35.5 ms | median | 2 |
| <a id="cpu-party-mean-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean | 78.9 ms | 76.2 ms | 81.5 ms | median | 61 |
| <a id="cpu-party-mean-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-keygen | 30.5 ms | 30.5 ms | 30.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-offline | 71.2 ms | 68.7 ms | 73.7 ms | median | 61 |
| <a id="cpu-party-mean-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-online | 7.66 ms | 7.49 ms | 7.82 ms | median | 61 |
| <a id="cpu-party-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-offline | 72.8 ms | 70.1 ms | 75.4 ms | median | 61 |
| <a id="cpu-party-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-online | 8.2 ms | 8.01 ms | 8.39 ms | median | 61 |
| <a id="gates-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>gates-used | 1.02 | 1 | 1.03 | mean | 61 |
| <a id="in-bytes-attempt-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-attempt | 63 kB | 62.7 kB | 63.3 kB | mean | 640 |
| <a id="in-bytes-fill-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-fill | 2.41 MB | 2.41 MB | 2.41 MB | mean | 2 |
| <a id="in-bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-keygen | 187 kB | 187 kB | 187 kB | mean | 2 |
| <a id="in-bytes-later-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-later | 661 kB | 613 kB | 716 kB | mean | 61 |
| <a id="in-bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-offline | 642 kB | 596 kB | 697 kB | mean | 61 |
| <a id="in-bytes-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-online | 18.5 kB | 17.8 kB | 19.4 kB | mean | 61 |
| <a id="kept-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>kept-used | 3.33 | 3.18 | 3.5 | mean | 61 |
| <a id="rounds-fill-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-fill | 125 | 125 | 125 | mean | 2 |
| <a id="rounds-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-offline | 125 | 125 | 125 | mean | 20 |
| <a id="rounds-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online | 10.4 | 9.94 | 10.9 | mean | 61 |
| <a id="rounds-online-p90-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online-p90 | 14 | 9 | 18 | p90 | 61 |
| <a id="store-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>store | 31.7 kB | 31.7 kB | 31.7 kB | mean | 2 |
| <a id="store-pool-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>store-pool | 959 kB | 959 kB | 959 kB | mean | 1 |
| <a id="verify-bytes-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>void-used | 0.0328 | 0 | 0.0606 | mean | 61 |
| <a id="wall-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall | 100 ms | 96.2 ms | 104 ms | median | 61 |
| <a id="wall-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-keygen | 43.8 ms | 42.7 ms | 44.9 ms | median | 2 |
| <a id="wall-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-offline | 88.6 ms | 85.2 ms | 92 ms | median | 61 |
| <a id="wall-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online | 11.4 ms | 11 ms | 11.8 ms | median | 61 |
| <a id="wall-online-p90-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online-p90 | 16.2 ms | 10 ms | 25 ms | p90 | 61 |

<a id="t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 4, n = 10, f = 3, online = 10, batch = 32, slots = 4, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 9.14 | 8.65 | 9.7 | mean | 70 |
| <a id="bands-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.0714 | 0.027 | 0.121 | mean | 70 |
| <a id="bytes-attempt-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 14.3 kB | 14.2 kB | 14.4 kB | mean | 640 |
| <a id="bytes-fill-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 531 kB | 531 kB | 531 kB | mean | 2 |
| <a id="bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 68.8 kB | 68.8 kB | 68.8 kB | mean | 2 |
| <a id="bytes-later-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 131 kB | 125 kB | 138 kB | mean | 70 |
| <a id="bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 122 kB | 116 kB | 129 kB | mean | 70 |
| <a id="bytes-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 8.87 kB | 8.59 kB | 9.19 kB | mean | 70 |
| <a id="coordinator-bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 1.87 MB | 1.87 MB | 1.87 MB | mean | 2 |
| <a id="coordinator-bytes-later-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 5.75 MB | 5.45 MB | 6.08 MB | mean | 70 |
| <a id="coordinator-bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 5.58 MB | 5.29 MB | 5.9 MB | mean | 70 |
| <a id="coordinator-bytes-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 168 kB | 162 kB | 175 kB | mean | 70 |
| <a id="cpu-coordinator-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 14 ms | 13.4 ms | 14.7 ms | median | 70 |
| <a id="cpu-coordinator-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 8.99 ms | 8.99 ms | 9 ms | median | 2 |
| <a id="cpu-coordinator-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 12.2 ms | 11.6 ms | 12.8 ms | median | 70 |
| <a id="cpu-coordinator-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.83 ms | 1.79 ms | 1.86 ms | median | 70 |
| <a id="cpu-party-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 69.8 ms | 67.8 ms | 71.8 ms | median | 70 |
| <a id="cpu-party-fill-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 282 ms | 279 ms | 285 ms | median | 2 |
| <a id="cpu-party-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 31.4 ms | 30.6 ms | 32.1 ms | median | 2 |
| <a id="cpu-party-mean-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 68.5 ms | 66.7 ms | 70.4 ms | median | 70 |
| <a id="cpu-party-mean-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 30.1 ms | 29.5 ms | 30.8 ms | median | 2 |
| <a id="cpu-party-mean-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 61.9 ms | 60.2 ms | 63.6 ms | median | 70 |
| <a id="cpu-party-mean-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 6.61 ms | 6.45 ms | 6.77 ms | median | 70 |
| <a id="cpu-party-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 63 ms | 61.3 ms | 64.7 ms | median | 70 |
| <a id="cpu-party-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 7.03 ms | 6.86 ms | 7.2 ms | median | 70 |
| <a id="gates-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1.01 | 1 | 1.03 | mean | 70 |
| <a id="in-bytes-attempt-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 63 kB | 62.7 kB | 63.2 kB | mean | 640 |
| <a id="in-bytes-fill-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 2.41 MB | 2.41 MB | 2.41 MB | mean | 2 |
| <a id="in-bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 187 kB | 187 kB | 187 kB | mean | 2 |
| <a id="in-bytes-later-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 576 kB | 547 kB | 608 kB | mean | 70 |
| <a id="in-bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 559 kB | 530 kB | 591 kB | mean | 70 |
| <a id="in-bytes-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 16.8 kB | 16.2 kB | 17.5 kB | mean | 70 |
| <a id="kept-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 2.87 | 2.73 | 3.03 | mean | 70 |
| <a id="rounds-fill-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 125 | 125 | 125 | mean | 2 |
| <a id="rounds-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 125 | 125 | 125 | mean | 20 |
| <a id="rounds-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 9.83 | 9.41 | 10.3 | mean | 70 |
| <a id="rounds-online-p90-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 12.2 | 9 | 23 | p90 | 70 |
| <a id="store-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 31.7 kB | 31.7 kB | 31.7 kB | mean | 2 |
| <a id="store-pool-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 959 kB | 959 kB | 959 kB | mean | 1 |
| <a id="verify-bytes-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 70 |
| <a id="wall-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 88.2 ms | 85.8 ms | 90.6 ms | median | 70 |
| <a id="wall-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 41.8 ms | 40.8 ms | 42.7 ms | median | 2 |
| <a id="wall-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 78.9 ms | 76.7 ms | 81.1 ms | median | 70 |
| <a id="wall-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 9.27 ms | 9.05 ms | 9.48 ms | median | 70 |
| <a id="wall-online-p90-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 12.2 ms | 8.78 ms | 21.2 ms | p90 | 70 |

<a id="t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 4, n = 10, f = 3, online = 10, batch = 32, slots = 4, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>attempts-used | 9.03 | 8.68 | 9.41 | mean | 71 |
| <a id="bands-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.0423 | 0.0294 | 0.0541 | mean | 71 |
| <a id="bytes-attempt-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 13.3 kB | 13.1 kB | 13.5 kB | mean | 641 |
| <a id="bytes-fill-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 496 kB | 496 kB | 496 kB | mean | 2 |
| <a id="bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 50.4 kB | 50.4 kB | 50.4 kB | mean | 2 |
| <a id="bytes-later-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-later | 120 kB | 117 kB | 123 kB | mean | 71 |
| <a id="bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 112 kB | 109 kB | 115 kB | mean | 71 |
| <a id="bytes-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-online | 8 kB | 7.98 kB | 8.03 kB | mean | 71 |
| <a id="coordinator-bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.87 MB | 1.87 MB | 1.87 MB | mean | 2 |
| <a id="coordinator-bytes-later-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 5.76 MB | 5.59 MB | 5.95 MB | mean | 71 |
| <a id="coordinator-bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 5.59 MB | 5.42 MB | 5.78 MB | mean | 71 |
| <a id="coordinator-bytes-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 173 kB | 173 kB | 174 kB | mean | 71 |
| <a id="cpu-coordinator-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 11.4 ms | 11.4 ms | 11.4 ms | median | 71 |
| <a id="cpu-coordinator-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 7.47 ms | 7.46 ms | 7.47 ms | median | 2 |
| <a id="cpu-coordinator-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 9.66 ms | 9.63 ms | 9.68 ms | median | 71 |
| <a id="cpu-coordinator-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.74 ms | 1.72 ms | 1.75 ms | median | 71 |
| <a id="cpu-party-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party | 72.1 ms | 71.1 ms | 73.2 ms | median | 71 |
| <a id="cpu-party-fill-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 284 ms | 284 ms | 284 ms | median | 2 |
| <a id="cpu-party-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 34.8 ms | 33.4 ms | 36.2 ms | median | 2 |
| <a id="cpu-party-mean-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 70.3 ms | 69.3 ms | 71.3 ms | median | 71 |
| <a id="cpu-party-mean-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 30.7 ms | 30.4 ms | 30.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 63.3 ms | 62.2 ms | 64.4 ms | median | 71 |
| <a id="cpu-party-mean-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 6.97 ms | 6.93 ms | 7.02 ms | median | 71 |
| <a id="cpu-party-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 64.9 ms | 63.8 ms | 66 ms | median | 71 |
| <a id="cpu-party-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 7.53 ms | 7.52 ms | 7.54 ms | median | 71 |
| <a id="gates-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 71 |
| <a id="in-bytes-attempt-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 63.9 kB | 63.3 kB | 64.6 kB | mean | 641 |
| <a id="in-bytes-fill-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 2.41 MB | 2.41 MB | 2.41 MB | mean | 2 |
| <a id="in-bytes-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 187 kB | 187 kB | 187 kB | mean | 2 |
| <a id="in-bytes-later-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 577 kB | 560 kB | 595 kB | mean | 71 |
| <a id="in-bytes-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 560 kB | 543 kB | 578 kB | mean | 71 |
| <a id="in-bytes-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 17.3 kB | 17.3 kB | 17.4 kB | mean | 71 |
| <a id="kept-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>kept-used | 3.27 | 3.12 | 3.41 | mean | 71 |
| <a id="rounds-fill-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 125 | 125 | 125 | mean | 2 |
| <a id="rounds-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 125 | 125 | 125 | mean | 20 |
| <a id="rounds-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online | 10.6 | 10.5 | 10.8 | mean | 71 |
| <a id="rounds-online-p90-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 12 | 10 | 15 | p90 | 71 |
| <a id="store-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>store | 31 kB | 31 kB | 31 kB | mean | 2 |
| <a id="store-pool-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>store-pool | 959 kB | 959 kB | 959 kB | mean | 1 |
| <a id="verify-bytes-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>void-used | 0.0141 | 0 | 0.027 | mean | 71 |
| <a id="wall-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>wall | 91 ms | 89.7 ms | 92.2 ms | median | 71 |
| <a id="wall-keygen-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 44.8 ms | 42.9 ms | 46.6 ms | median | 2 |
| <a id="wall-offline-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-offline | 81.1 ms | 79.7 ms | 82.5 ms | median | 71 |
| <a id="wall-online-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online | 9.87 ms | 9.73 ms | 10 ms | median | 71 |
| <a id="wall-online-p90-t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 13.2 ms | 9.13 ms | 21.7 ms | p90 | 71 |

<a id="t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 4, n = 10, f = 3, online = 10, batch = 8, slots = 4, at-once = 8, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-first | 157 kB | 143 kB | 245 kB | mean | 8 |
| <a id="wall-first-t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-first | 142 ms | 142 ms | 152 ms | median | 8 |

<a id="t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 4, n = 10, f = 3, online = 10, batch = 8, slots = 4, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 178 kB | 177 kB | 179 kB | mean | 8 |
| <a id="wall-first-t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 144 ms | 143 ms | 148 ms | median | 8 |

<a id="t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 4, n = 10, f = 3, online = 10, batch = 8, slots = 4, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-first | 142 kB | 141 kB | 142 kB | mean | 8 |
| <a id="wall-first-t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-first | 147 ms | 145 ms | 149 ms | median | 8 |

<a id="t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 7, n = 10, f = 3, online = 7, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>accept | 0.197 | 0.191 | 0.203 | mean | 640 |
| <a id="attempts-used-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 5.08 | 4.92 | 5.25 | mean | 126 |
| <a id="bands-used-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.0317 | 0.0308 | 0.0328 | mean | 126 |
| <a id="bytes-attempt-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 44.5 kB | 44.2 kB | 44.7 kB | mean | 640 |
| <a id="bytes-fill-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 1.63 MB | 1.63 MB | 1.63 MB | mean | 2 |
| <a id="bytes-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 99 kB | 99 kB | 99 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 226 kB | 220 kB | 232 kB | mean | 126 |
| <a id="bytes-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 209 kB | 203 kB | 215 kB | mean | 126 |
| <a id="bytes-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 17 kB | 16.8 kB | 17.3 kB | mean | 126 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 1.73 MB | 1.73 MB | 1.73 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 2.21 MB | 2.15 MB | 2.27 MB | mean | 126 |
| <a id="coordinator-bytes-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 2.09 MB | 2.04 MB | 2.15 MB | mean | 126 |
| <a id="coordinator-bytes-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 119 kB | 117 kB | 121 kB | mean | 126 |
| <a id="cpu-coordinator-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 4.67 ms | 4.62 ms | 4.71 ms | median | 126 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 4.9 ms | 4.9 ms | 4.91 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 3.19 ms | 3.15 ms | 3.23 ms | median | 126 |
| <a id="cpu-coordinator-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.48 ms | 1.47 ms | 1.48 ms | median | 126 |
| <a id="cpu-party-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 48.3 ms | 47.7 ms | 48.8 ms | median | 126 |
| <a id="cpu-party-fill-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 335 ms | 332 ms | 338 ms | median | 2 |
| <a id="cpu-party-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 23.9 ms | 23.8 ms | 23.9 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 47.7 ms | 47.1 ms | 48.2 ms | median | 126 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 23 ms | 23 ms | 23 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 41.9 ms | 41.4 ms | 42.4 ms | median | 126 |
| <a id="cpu-party-mean-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 5.72 ms | 5.71 ms | 5.73 ms | median | 126 |
| <a id="cpu-party-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 42.1 ms | 41.6 ms | 42.6 ms | median | 126 |
| <a id="cpu-party-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 6.17 ms | 6.16 ms | 6.18 ms | median | 126 |
| <a id="gates-used-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1 | 1 | 1 | mean | 126 |
| <a id="in-bytes-attempt-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 62.2 kB | 61.8 kB | 62.6 kB | mean | 640 |
| <a id="in-bytes-fill-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 2.34 MB | 2.34 MB | 2.34 MB | mean | 2 |
| <a id="in-bytes-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 173 kB | 173 kB | 173 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 316 kB | 308 kB | 324 kB | mean | 126 |
| <a id="in-bytes-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 299 kB | 291 kB | 307 kB | mean | 126 |
| <a id="in-bytes-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 17 kB | 16.7 kB | 17.3 kB | mean | 126 |
| <a id="kept-used-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 1.49 | 1.46 | 1.52 | mean | 126 |
| <a id="rounds-fill-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 134 | 134 | 134 | mean | 2 |
| <a id="rounds-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 134 | 134 | 134 | mean | 20 |
| <a id="rounds-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 32.9 | 32.3 | 33.4 | mean | 126 |
| <a id="rounds-online-p90-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 58.5 | 27 | 80 | p90 | 126 |
| <a id="store-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 20.3 kB | 20.3 kB | 20.3 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 959 kB | 959 kB | 959 kB | mean | 1 |
| <a id="verify-bytes-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 126 |
| <a id="wall-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 54.5 ms | 53.9 ms | 55 ms | median | 126 |
| <a id="wall-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 29.6 ms | 29.5 ms | 29.7 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 46.7 ms | 46.2 ms | 47.2 ms | median | 126 |
| <a id="wall-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 7.8 ms | 7.78 ms | 7.81 ms | median | 126 |
| <a id="wall-online-p90-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 12.2 ms | 6.6 ms | 19 ms | p90 | 126 |

<a id="t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, online = 7, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>accept | 0.172 | 0.153 | 0.191 | mean | 640 |
| <a id="attempts-used-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>attempts-used | 5.82 | 5.25 | 6.53 | mean | 110 |
| <a id="bands-used-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.0182 | 0 | 0.0328 | mean | 110 |
| <a id="bytes-attempt-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 44.3 kB | 43.9 kB | 44.6 kB | mean | 640 |
| <a id="bytes-fill-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 1.63 MB | 1.63 MB | 1.63 MB | mean | 2 |
| <a id="bytes-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 97.3 kB | 97.3 kB | 97.3 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-later | 258 kB | 234 kB | 287 kB | mean | 110 |
| <a id="bytes-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 239 kB | 217 kB | 267 kB | mean | 110 |
| <a id="bytes-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-online | 18.5 kB | 17.5 kB | 19.8 kB | mean | 110 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.73 MB | 1.73 MB | 1.73 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.53 MB | 2.3 MB | 2.82 MB | mean | 110 |
| <a id="coordinator-bytes-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.4 MB | 2.18 MB | 2.68 MB | mean | 110 |
| <a id="coordinator-bytes-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 130 kB | 122 kB | 139 kB | mean | 110 |
| <a id="cpu-coordinator-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 4.67 ms | 4.41 ms | 4.94 ms | median | 110 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 4.43 ms | 4.39 ms | 4.47 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.86 ms | 2.7 ms | 3.02 ms | median | 110 |
| <a id="cpu-coordinator-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.81 ms | 1.7 ms | 1.92 ms | median | 110 |
| <a id="cpu-party-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party | 57.4 ms | 54.3 ms | 60.5 ms | median | 110 |
| <a id="cpu-party-fill-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 347 ms | 347 ms | 347 ms | median | 2 |
| <a id="cpu-party-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 24 ms | 23.8 ms | 24.1 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 56.9 ms | 53.8 ms | 60 ms | median | 110 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 22.9 ms | 22.9 ms | 23 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 50.3 ms | 47.5 ms | 53.2 ms | median | 110 |
| <a id="cpu-party-mean-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 6.57 ms | 6.32 ms | 6.81 ms | median | 110 |
| <a id="cpu-party-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 50.8 ms | 47.8 ms | 53.8 ms | median | 110 |
| <a id="cpu-party-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 7.22 ms | 6.92 ms | 7.53 ms | median | 110 |
| <a id="gates-used-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 110 |
| <a id="in-bytes-attempt-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 62.1 kB | 61.6 kB | 62.6 kB | mean | 640 |
| <a id="in-bytes-fill-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 2.34 MB | 2.34 MB | 2.34 MB | mean | 2 |
| <a id="in-bytes-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 173 kB | 173 kB | 173 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 361 kB | 328 kB | 402 kB | mean | 110 |
| <a id="in-bytes-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 343 kB | 311 kB | 383 kB | mean | 110 |
| <a id="in-bytes-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 18.5 kB | 17.4 kB | 19.9 kB | mean | 110 |
| <a id="kept-used-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>kept-used | 1.77 | 1.67 | 1.9 | mean | 110 |
| <a id="rounds-fill-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 134 | 134 | 134 | mean | 2 |
| <a id="rounds-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 134 | 134 | 134 | mean | 20 |
| <a id="rounds-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online | 36.6 | 34.1 | 39.8 | mean | 110 |
| <a id="rounds-online-p90-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 62.2 | 30.5 | 101 | p90 | 110 |
| <a id="store-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>store | 19.6 kB | 19.6 kB | 19.6 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>store-pool | 959 kB | 959 kB | 959 kB | mean | 1 |
| <a id="verify-bytes-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 110 |
| <a id="wall-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall | 65.7 ms | 61.9 ms | 69.5 ms | median | 110 |
| <a id="wall-keygen-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 30.2 ms | 30.1 ms | 30.3 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-offline | 56.6 ms | 53.2 ms | 59.9 ms | median | 110 |
| <a id="wall-online-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online | 9.19 ms | 8.78 ms | 9.6 ms | median | 110 |
| <a id="wall-online-p90-t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 14.9 ms | 7.73 ms | 24.8 ms | p90 | 110 |

<a id="t7-n10-f3-online7-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 7, n = 10, f = 3, online = 7, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-online7-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 612 kB | 435 kB | 1.16 MB | mean | 8 |
| <a id="wall-first-t7-n10-f3-online7-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 119 ms | 116 ms | 205 ms | median | 8 |

<a id="t7-n10-f3-online7-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, online = 7, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-online7-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-first | 523 kB | 434 kB | 782 kB | mean | 8 |
| <a id="wall-first-t7-n10-f3-online7-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-first | 120 ms | 119 ms | 144 ms | median | 8 |

<a id="t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 7, n = 10, f = 3, online = 7, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 10 | 10 | 10 | mean | 64 |
| <a id="bands-used-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.0312 | 0.0312 | 0.0312 | mean | 64 |
| <a id="bytes-attempt-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 43.7 kB | 43.7 kB | 43.7 kB | mean | 640 |
| <a id="bytes-fill-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 1.63 MB | 1.63 MB | 1.63 MB | mean | 2 |
| <a id="bytes-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 99 kB | 99 kB | 99 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 437 kB | 437 kB | 437 kB | mean | 64 |
| <a id="bytes-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 411 kB | 411 kB | 411 kB | mean | 64 |
| <a id="bytes-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 25.9 kB | 25.8 kB | 25.9 kB | mean | 64 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 1.73 MB | 1.73 MB | 1.73 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 4.28 MB | 4.28 MB | 4.29 MB | mean | 64 |
| <a id="coordinator-bytes-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 4.11 MB | 4.1 MB | 4.11 MB | mean | 64 |
| <a id="coordinator-bytes-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 178 kB | 178 kB | 178 kB | mean | 64 |
| <a id="cpu-coordinator-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 7.61 ms | 7.61 ms | 7.61 ms | median | 64 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 4.83 ms | 4.82 ms | 4.83 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 6.16 ms | 6.16 ms | 6.16 ms | median | 64 |
| <a id="cpu-coordinator-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.45 ms | 1.45 ms | 1.45 ms | median | 64 |
| <a id="cpu-party-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 89.2 ms | 89 ms | 89.4 ms | median | 64 |
| <a id="cpu-party-fill-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 333 ms | 332 ms | 333 ms | median | 2 |
| <a id="cpu-party-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 23.5 ms | 23.4 ms | 23.6 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 88.7 ms | 88.6 ms | 88.7 ms | median | 64 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 22.9 ms | 22.8 ms | 23 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 82.3 ms | 82.3 ms | 82.4 ms | median | 64 |
| <a id="cpu-party-mean-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 6.35 ms | 6.35 ms | 6.36 ms | median | 64 |
| <a id="cpu-party-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 82.7 ms | 82.6 ms | 82.7 ms | median | 64 |
| <a id="cpu-party-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 6.81 ms | 6.79 ms | 6.82 ms | median | 64 |
| <a id="gates-used-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1 | 1 | 1 | mean | 64 |
| <a id="in-bytes-attempt-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 61.3 kB | 61.3 kB | 61.3 kB | mean | 640 |
| <a id="in-bytes-fill-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 2.34 MB | 2.34 MB | 2.34 MB | mean | 2 |
| <a id="in-bytes-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 173 kB | 173 kB | 173 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 613 kB | 613 kB | 613 kB | mean | 64 |
| <a id="in-bytes-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 587 kB | 587 kB | 588 kB | mean | 64 |
| <a id="in-bytes-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 25.5 kB | 25.4 kB | 25.5 kB | mean | 64 |
| <a id="kept-used-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 3.09 | 3.06 | 3.12 | mean | 64 |
| <a id="rounds-fill-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 134 | 134 | 134 | mean | 2 |
| <a id="rounds-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 134 | 134 | 134 | mean | 20 |
| <a id="rounds-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 17.6 | 17.5 | 17.6 | mean | 64 |
| <a id="rounds-online-p90-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 23 | 16 | 30 | p90 | 64 |
| <a id="store-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 20.3 kB | 20.3 kB | 20.3 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 959 kB | 959 kB | 959 kB | mean | 1 |
| <a id="verify-bytes-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 64 |
| <a id="wall-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 100 ms | 99.8 ms | 100 ms | median | 64 |
| <a id="wall-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 29.3 ms | 29.1 ms | 29.5 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 91.7 ms | 91.4 ms | 91.9 ms | median | 64 |
| <a id="wall-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 8.38 ms | 8.37 ms | 8.39 ms | median | 64 |
| <a id="wall-online-p90-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 11.1 ms | 7.58 ms | 15.1 ms | p90 | 64 |

<a id="t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, online = 7, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>attempts-used | 9.55 | 8.89 | 10.3 | mean | 67 |
| <a id="bands-used-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.0299 | 0 | 0.0645 | mean | 67 |
| <a id="bytes-attempt-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 43.6 kB | 43.6 kB | 43.6 kB | mean | 640 |
| <a id="bytes-fill-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 1.63 MB | 1.63 MB | 1.63 MB | mean | 2 |
| <a id="bytes-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 97.3 kB | 97.3 kB | 97.3 kB | mean | 2 |
| <a id="bytes-later-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-later | 416 kB | 387 kB | 450 kB | mean | 67 |
| <a id="bytes-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 391 kB | 364 kB | 423 kB | mean | 67 |
| <a id="bytes-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-online | 25 kB | 23.8 kB | 26.4 kB | mean | 67 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.73 MB | 1.73 MB | 1.73 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 4.09 MB | 3.81 MB | 4.42 MB | mean | 67 |
| <a id="coordinator-bytes-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 3.92 MB | 3.65 MB | 4.23 MB | mean | 67 |
| <a id="coordinator-bytes-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 172 kB | 163 kB | 182 kB | mean | 67 |
| <a id="cpu-coordinator-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 6.13 ms | 5.95 ms | 6.31 ms | median | 67 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 4.69 ms | 4.61 ms | 4.78 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 4.61 ms | 4.46 ms | 4.77 ms | median | 67 |
| <a id="cpu-coordinator-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.51 ms | 1.48 ms | 1.54 ms | median | 67 |
| <a id="cpu-party-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party | 88.9 ms | 85.5 ms | 92.2 ms | median | 67 |
| <a id="cpu-party-fill-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 347 ms | 345 ms | 348 ms | median | 2 |
| <a id="cpu-party-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 24.8 ms | 24.4 ms | 25.2 ms | median | 2 |
| <a id="cpu-party-mean-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 87.4 ms | 84.3 ms | 90.5 ms | median | 67 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 23.4 ms | 23.3 ms | 23.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 80.9 ms | 78 ms | 83.8 ms | median | 67 |
| <a id="cpu-party-mean-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 6.48 ms | 6.31 ms | 6.64 ms | median | 67 |
| <a id="cpu-party-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 82.1 ms | 79.1 ms | 85.2 ms | median | 67 |
| <a id="cpu-party-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 7.01 ms | 6.84 ms | 7.19 ms | median | 67 |
| <a id="gates-used-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 67 |
| <a id="in-bytes-attempt-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 61.2 kB | 61.2 kB | 61.3 kB | mean | 640 |
| <a id="in-bytes-fill-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 2.34 MB | 2.34 MB | 2.34 MB | mean | 2 |
| <a id="in-bytes-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 173 kB | 173 kB | 173 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 585 kB | 545 kB | 632 kB | mean | 67 |
| <a id="in-bytes-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 560 kB | 521 kB | 606 kB | mean | 67 |
| <a id="in-bytes-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 24.6 kB | 23.3 kB | 26 kB | mean | 67 |
| <a id="kept-used-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>kept-used | 2.91 | 2.69 | 3.16 | mean | 67 |
| <a id="rounds-fill-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 134 | 134 | 134 | mean | 2 |
| <a id="rounds-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 134 | 134 | 134 | mean | 20 |
| <a id="rounds-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online | 17.3 | 16.6 | 18.2 | mean | 67 |
| <a id="rounds-online-p90-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 23 | 16 | 30 | p90 | 67 |
| <a id="store-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>store | 19.6 kB | 19.6 kB | 19.6 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>store-pool | 959 kB | 959 kB | 959 kB | mean | 1 |
| <a id="verify-bytes-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 67 |
| <a id="wall-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall | 99.1 ms | 96.2 ms | 102 ms | median | 67 |
| <a id="wall-keygen-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 31.6 ms | 31.1 ms | 32.2 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-offline | 90.3 ms | 87.6 ms | 93 ms | median | 67 |
| <a id="wall-online-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online | 8.82 ms | 8.63 ms | 9.01 ms | median | 67 |
| <a id="wall-online-p90-t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 11.6 ms | 7.95 ms | 15.2 ms | p90 | 67 |

<a id="t7-n10-f3-online7-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 7, n = 10, f = 3, online = 7, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-online7-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 619 kB | 446 kB | 1.16 MB | mean | 8 |
| <a id="wall-first-t7-n10-f3-online7-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 118 ms | 118 ms | 210 ms | median | 8 |

<a id="t7-n10-f3-online7-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 7, n = 10, f = 3, online = 7, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-online7-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-first | 528 kB | 444 kB | 783 kB | mean | 8 |
| <a id="wall-first-t7-n10-f3-online7-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-first | 122 ms | 121 ms | 147 ms | median | 8 |

<a id="t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 10, slots = 5, at-once = 1, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-first | 191 kB | 148 kB | 279 kB | mean | 6 |
| <a id="wall-first-t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-first | 323 ms | 321 ms | 545 ms | median | 6 |

<a id="t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 10, slots = 5, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 202 kB | 201 kB | 205 kB | mean | 6 |
| <a id="wall-first-t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 333 ms | 331 ms | 338 ms | median | 6 |

<a id="t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 10, slots = 5, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-first | 184 kB | 146 kB | 268 kB | mean | 6 |
| <a id="wall-first-t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-first | 339 ms | 331 ms | 550 ms | median | 6 |

<a id="t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 1, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>accept | 0.193 | 0.182 | 0.204 | mean | 555 |
| <a id="attempts-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>attempts-used | 5.19 | 4.91 | 5.49 | mean | 107 |
| <a id="bands-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bands-used | 0.0374 | 0.0357 | 0.0392 | mean | 107 |
| <a id="bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-attempt | 12.6 kB | 12.4 kB | 12.7 kB | mean | 555 |
| <a id="bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-fill | 454 kB | 454 kB | 454 kB | mean | 2 |
| <a id="bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-keygen | 66.3 kB | 66.3 kB | 66.3 kB | mean | 2 |
| <a id="bytes-later-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-later | 65.1 kB | 62.5 kB | 68 kB | mean | 107 |
| <a id="bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-offline | 55.1 kB | 52.6 kB | 57.8 kB | mean | 107 |
| <a id="bytes-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-online | 10 kB | 9.9 kB | 10.2 kB | mean | 107 |
| <a id="coordinator-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-keygen | 3.01 MB | 3.01 MB | 3.01 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-later | 4.33 MB | 4.14 MB | 4.55 MB | mean | 107 |
| <a id="coordinator-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-offline | 4.18 MB | 3.99 MB | 4.39 MB | mean | 107 |
| <a id="coordinator-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-online | 152 kB | 149 kB | 156 kB | mean | 107 |
| <a id="cpu-coordinator-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator | 10.9 ms | 10.6 ms | 11.1 ms | median | 107 |
| <a id="cpu-coordinator-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-keygen | 15 ms | 14.6 ms | 15.5 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-offline | 7.89 ms | 7.69 ms | 8.1 ms | median | 107 |
| <a id="cpu-coordinator-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-online | 2.96 ms | 2.93 ms | 2.99 ms | median | 107 |
| <a id="cpu-party-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party | 91.3 ms | 89.5 ms | 93.1 ms | median | 107 |
| <a id="cpu-party-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-fill | 595 ms | 590 ms | 600 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-keygen | 84.7 ms | 84.3 ms | 85.1 ms | median | 2 |
| <a id="cpu-party-mean-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean | 87 ms | 85.3 ms | 88.7 ms | median | 107 |
| <a id="cpu-party-mean-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-keygen | 80.5 ms | 80.3 ms | 80.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-offline | 71.1 ms | 69.4 ms | 72.7 ms | median | 107 |
| <a id="cpu-party-mean-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-online | 16 ms | 15.9 ms | 16 ms | median | 107 |
| <a id="cpu-party-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-offline | 74.3 ms | 72.7 ms | 76 ms | median | 107 |
| <a id="cpu-party-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-online | 17 ms | 16.9 ms | 17.1 ms | median | 107 |
| <a id="gates-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>gates-used | 1 | 1 | 1 | mean | 107 |
| <a id="in-bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-attempt | 64.3 kB | 63.7 kB | 64.8 kB | mean | 555 |
| <a id="in-bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-fill | 2.64 MB | 2.64 MB | 2.64 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-keygen | 233 kB | 233 kB | 233 kB | mean | 2 |
| <a id="in-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-later | 333 kB | 318 kB | 350 kB | mean | 107 |
| <a id="in-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-offline | 322 kB | 307 kB | 338 kB | mean | 107 |
| <a id="in-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-online | 11.7 kB | 11.4 kB | 12 kB | mean | 107 |
| <a id="kept-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>kept-used | 1.54 | 1.53 | 1.55 | mean | 107 |
| <a id="rounds-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-fill | 144 | 144 | 144 | mean | 2 |
| <a id="rounds-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-keygen | 73 | 73 | 73 | mean | 2 |
| <a id="rounds-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-offline | 144 | 144 | 144 | mean | 16 |
| <a id="rounds-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online | 21.7 | 20.9 | 22.6 | mean | 107 |
| <a id="rounds-online-p90-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online-p90 | 44.4 | 16 | 79 | p90 | 107 |
| <a id="store-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>store | 51.1 kB | 51.1 kB | 51.1 kB | mean | 2 |
| <a id="store-pool-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>store-pool | 721 kB | 721 kB | 721 kB | mean | 1 |
| <a id="verify-bytes-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>void-used | 0 | 0 | 0 | mean | 107 |
| <a id="wall-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall | 105 ms | 103 ms | 108 ms | median | 107 |
| <a id="wall-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-keygen | 103 ms | 102 ms | 103 ms | median | 2 |
| <a id="wall-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-offline | 84.5 ms | 82.5 ms | 86.5 ms | median | 107 |
| <a id="wall-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online | 20.9 ms | 20.7 ms | 21.1 ms | median | 107 |
| <a id="wall-online-p90-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online-p90 | 33.4 ms | 18.4 ms | 55.5 ms | p90 | 107 |

<a id="t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>accept | 0.207 | 0.207 | 0.207 | mean | 560 |
| <a id="attempts-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 4.83 | 4.83 | 4.83 | mean | 116 |
| <a id="bands-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.0603 | 0.0345 | 0.0862 | mean | 116 |
| <a id="bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 14.3 kB | 14.3 kB | 14.4 kB | mean | 560 |
| <a id="bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 507 kB | 507 kB | 507 kB | mean | 2 |
| <a id="bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 89.5 kB | 89.5 kB | 89.5 kB | mean | 2 |
| <a id="bytes-later-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 69.2 kB | 69.1 kB | 69.3 kB | mean | 116 |
| <a id="bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 59.3 kB | 59.1 kB | 59.4 kB | mean | 116 |
| <a id="bytes-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 9.99 kB | 9.97 kB | 10 kB | mean | 116 |
| <a id="coordinator-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 3.01 MB | 3.01 MB | 3.01 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 4.09 MB | 4.08 MB | 4.1 MB | mean | 116 |
| <a id="coordinator-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 3.94 MB | 3.93 MB | 3.95 MB | mean | 116 |
| <a id="coordinator-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 149 kB | 148 kB | 150 kB | mean | 116 |
| <a id="cpu-coordinator-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 11.8 ms | 11.8 ms | 11.8 ms | median | 116 |
| <a id="cpu-coordinator-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 16.2 ms | 16.2 ms | 16.3 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 8.93 ms | 8.9 ms | 8.95 ms | median | 116 |
| <a id="cpu-coordinator-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 2.88 ms | 2.87 ms | 2.88 ms | median | 116 |
| <a id="cpu-party-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 87.3 ms | 87.3 ms | 87.4 ms | median | 116 |
| <a id="cpu-party-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 601 ms | 599 ms | 603 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 86.8 ms | 86.6 ms | 87.1 ms | median | 2 |
| <a id="cpu-party-mean-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 83.2 ms | 83.2 ms | 83.3 ms | median | 116 |
| <a id="cpu-party-mean-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 82.5 ms | 82.4 ms | 82.6 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 67 ms | 67 ms | 67.1 ms | median | 116 |
| <a id="cpu-party-mean-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 16.2 ms | 16.2 ms | 16.2 ms | median | 116 |
| <a id="cpu-party-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 70.1 ms | 70 ms | 70.1 ms | median | 116 |
| <a id="cpu-party-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 17.3 ms | 17.2 ms | 17.3 ms | median | 116 |
| <a id="gates-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1.01 | 1 | 1.02 | mean | 116 |
| <a id="in-bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 65.2 kB | 65.1 kB | 65.4 kB | mean | 560 |
| <a id="in-bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 2.64 MB | 2.64 MB | 2.64 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 233 kB | 233 kB | 233 kB | mean | 2 |
| <a id="in-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 315 kB | 314 kB | 315 kB | mean | 116 |
| <a id="in-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 303 kB | 303 kB | 304 kB | mean | 116 |
| <a id="in-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 11.5 kB | 11.4 kB | 11.5 kB | mean | 116 |
| <a id="kept-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 1.63 | 1.62 | 1.64 | mean | 116 |
| <a id="rounds-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 144 | 144 | 144 | mean | 2 |
| <a id="rounds-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 73 | 73 | 73 | mean | 2 |
| <a id="rounds-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 144 | 144 | 144 | mean | 16 |
| <a id="rounds-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 20.9 | 20.8 | 20.9 | mean | 116 |
| <a id="rounds-online-p90-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 40 | 17 | 81 | p90 | 116 |
| <a id="store-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 51.1 kB | 51.1 kB | 51.1 kB | mean | 2 |
| <a id="store-pool-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 721 kB | 721 kB | 721 kB | mean | 1 |
| <a id="verify-bytes-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 116 |
| <a id="wall-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 102 ms | 102 ms | 103 ms | median | 116 |
| <a id="wall-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 106 ms | 106 ms | 106 ms | median | 2 |
| <a id="wall-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 81.4 ms | 81.3 ms | 81.6 ms | median | 116 |
| <a id="wall-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 21 ms | 20.9 ms | 21.1 ms | median | 116 |
| <a id="wall-online-p90-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 31.7 ms | 19.3 ms | 49.4 ms | p90 | 116 |

<a id="t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>accept | 0.179 | 0.168 | 0.189 | mean | 560 |
| <a id="attempts-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>attempts-used | 5.6 | 5.28 | 5.96 | mean | 100 |
| <a id="bands-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.08 | 0.0566 | 0.106 | mean | 100 |
| <a id="bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 11.9 kB | 11.8 kB | 12 kB | mean | 560 |
| <a id="bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 453 kB | 453 kB | 453 kB | mean | 2 |
| <a id="bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 64.5 kB | 64.5 kB | 64.5 kB | mean | 2 |
| <a id="bytes-later-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-later | 66.5 kB | 63.3 kB | 70.1 kB | mean | 100 |
| <a id="bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 58.9 kB | 55.8 kB | 62.4 kB | mean | 100 |
| <a id="bytes-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-online | 7.67 kB | 7.54 kB | 7.81 kB | mean | 100 |
| <a id="coordinator-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 3.01 MB | 3.01 MB | 3.01 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 4.65 MB | 4.4 MB | 4.92 MB | mean | 100 |
| <a id="coordinator-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 4.49 MB | 4.25 MB | 4.76 MB | mean | 100 |
| <a id="coordinator-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 159 kB | 154 kB | 164 kB | mean | 100 |
| <a id="cpu-coordinator-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 11.1 ms | 10.8 ms | 11.4 ms | median | 100 |
| <a id="cpu-coordinator-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 13.4 ms | 13.4 ms | 13.4 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 8.18 ms | 7.93 ms | 8.43 ms | median | 100 |
| <a id="cpu-coordinator-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 2.9 ms | 2.85 ms | 2.95 ms | median | 100 |
| <a id="cpu-party-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party | 98.9 ms | 96.4 ms | 101 ms | median | 100 |
| <a id="cpu-party-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 603 ms | 597 ms | 609 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 86.7 ms | 86.4 ms | 86.9 ms | median | 2 |
| <a id="cpu-party-mean-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 94 ms | 91.7 ms | 96.3 ms | median | 100 |
| <a id="cpu-party-mean-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 81.8 ms | 81.7 ms | 81.8 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 77.5 ms | 75.4 ms | 79.6 ms | median | 100 |
| <a id="cpu-party-mean-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 16.5 ms | 16.3 ms | 16.7 ms | median | 100 |
| <a id="cpu-party-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 81.2 ms | 78.8 ms | 83.5 ms | median | 100 |
| <a id="cpu-party-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 17.7 ms | 17.6 ms | 17.9 ms | median | 100 |
| <a id="gates-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 100 |
| <a id="in-bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 63.9 kB | 63.6 kB | 64.1 kB | mean | 560 |
| <a id="in-bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 2.64 MB | 2.64 MB | 2.64 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 233 kB | 233 kB | 233 kB | mean | 2 |
| <a id="in-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 358 kB | 339 kB | 379 kB | mean | 100 |
| <a id="in-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 345 kB | 327 kB | 366 kB | mean | 100 |
| <a id="in-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 12.2 kB | 11.9 kB | 12.6 kB | mean | 100 |
| <a id="kept-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>kept-used | 1.64 | 1.58 | 1.7 | mean | 100 |
| <a id="rounds-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 144 | 144 | 144 | mean | 2 |
| <a id="rounds-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 73 | 73 | 73 | mean | 2 |
| <a id="rounds-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 144 | 144 | 144 | mean | 16 |
| <a id="rounds-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online | 24.3 | 23.2 | 25.5 | mean | 100 |
| <a id="rounds-online-p90-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 41.6 | 20 | 80 | p90 | 100 |
| <a id="store-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>store | 50.2 kB | 50.2 kB | 50.2 kB | mean | 2 |
| <a id="store-pool-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>store-pool | 721 kB | 721 kB | 721 kB | mean | 1 |
| <a id="verify-bytes-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 100 |
| <a id="wall-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>wall | 116 ms | 114 ms | 118 ms | median | 100 |
| <a id="wall-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 104 ms | 104 ms | 104 ms | median | 2 |
| <a id="wall-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-offline | 93.6 ms | 91.4 ms | 95.7 ms | median | 100 |
| <a id="wall-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online | 22.3 ms | 22.2 ms | 22.5 ms | median | 100 |
| <a id="wall-online-p90-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 35 ms | 20.3 ms | 61.3 ms | p90 | 100 |

<a id="t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 10, slots = 5, at-once = 8, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-first | 191 kB | 149 kB | 274 kB | mean | 6 |
| <a id="wall-first-t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-first | 335 ms | 327 ms | 542 ms | median | 6 |

<a id="t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 10, slots = 5, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 202 kB | 202 kB | 202 kB | mean | 6 |
| <a id="wall-first-t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 337 ms | 337 ms | 340 ms | median | 6 |

<a id="t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 10, slots = 5, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-first | 184 kB | 147 kB | 267 kB | mean | 6 |
| <a id="wall-first-t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-first | 330 ms | 327 ms | 519 ms | median | 6 |

<a id="t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 8, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>attempts-used | 8.89 | 8.48 | 9.33 | mean | 63 |
| <a id="bands-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bands-used | 0.127 | 0.121 | 0.133 | mean | 63 |
| <a id="bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-attempt | 11.6 kB | 11.5 kB | 11.7 kB | mean | 560 |
| <a id="bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-fill | 454 kB | 454 kB | 454 kB | mean | 2 |
| <a id="bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-keygen | 66.3 kB | 66.3 kB | 66.3 kB | mean | 2 |
| <a id="bytes-later-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-later | 103 kB | 99.1 kB | 107 kB | mean | 63 |
| <a id="bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-offline | 94 kB | 90.3 kB | 98.2 kB | mean | 63 |
| <a id="bytes-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-online | 8.94 kB | 8.8 kB | 9.1 kB | mean | 63 |
| <a id="coordinator-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-keygen | 3.01 MB | 3.01 MB | 3.01 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-later | 7.41 MB | 7.12 MB | 7.73 MB | mean | 63 |
| <a id="coordinator-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-offline | 7.19 MB | 6.9 MB | 7.51 MB | mean | 63 |
| <a id="coordinator-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-online | 218 kB | 213 kB | 223 kB | mean | 63 |
| <a id="cpu-coordinator-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator | 16 ms | 15.6 ms | 16.4 ms | median | 63 |
| <a id="cpu-coordinator-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-keygen | 14.2 ms | 14.1 ms | 14.2 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-offline | 13.4 ms | 13.1 ms | 13.7 ms | median | 63 |
| <a id="cpu-coordinator-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-online | 2.59 ms | 2.54 ms | 2.63 ms | median | 63 |
| <a id="cpu-party-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party | 148 ms | 145 ms | 151 ms | median | 63 |
| <a id="cpu-party-fill-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-fill | 588 ms | 585 ms | 592 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-keygen | 84.7 ms | 84.6 ms | 84.7 ms | median | 2 |
| <a id="cpu-party-mean-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean | 141 ms | 139 ms | 144 ms | median | 63 |
| <a id="cpu-party-mean-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-keygen | 80.7 ms | 80.6 ms | 80.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-offline | 122 ms | 119 ms | 124 ms | median | 63 |
| <a id="cpu-party-mean-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-online | 19.6 ms | 19.4 ms | 19.8 ms | median | 63 |
| <a id="cpu-party-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-offline | 127 ms | 125 ms | 130 ms | median | 63 |
| <a id="cpu-party-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-online | 20.4 ms | 20.2 ms | 20.6 ms | median | 63 |
| <a id="gates-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>gates-used | 1 | 1 | 1 | mean | 63 |
| <a id="in-bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-attempt | 64.1 kB | 63.7 kB | 64.5 kB | mean | 560 |
| <a id="in-bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-fill | 2.64 MB | 2.64 MB | 2.64 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-keygen | 233 kB | 233 kB | 233 kB | mean | 2 |
| <a id="in-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-later | 570 kB | 547 kB | 595 kB | mean | 63 |
| <a id="in-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-offline | 553 kB | 531 kB | 578 kB | mean | 63 |
| <a id="in-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-online | 16.7 kB | 16.4 kB | 17.1 kB | mean | 63 |
| <a id="kept-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>kept-used | 2.97 | 2.94 | 3 | mean | 63 |
| <a id="rounds-fill-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-fill | 144 | 144 | 144 | mean | 2 |
| <a id="rounds-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-keygen | 73 | 73 | 73 | mean | 2 |
| <a id="rounds-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-offline | 144 | 144 | 144 | mean | 16 |
| <a id="rounds-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online | 10.3 | 10.1 | 10.6 | mean | 63 |
| <a id="rounds-online-p90-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online-p90 | 14 | 9 | 22 | p90 | 63 |
| <a id="store-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>store | 51.1 kB | 51.1 kB | 51.1 kB | mean | 2 |
| <a id="store-pool-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>store-pool | 721 kB | 721 kB | 721 kB | mean | 1 |
| <a id="verify-bytes-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>void-used | 0 | 0 | 0 | mean | 63 |
| <a id="wall-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall | 168 ms | 165 ms | 172 ms | median | 63 |
| <a id="wall-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-keygen | 104 ms | 103 ms | 105 ms | median | 2 |
| <a id="wall-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-offline | 144 ms | 141 ms | 148 ms | median | 63 |
| <a id="wall-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online | 24.1 ms | 23.8 ms | 24.4 ms | median | 63 |
| <a id="wall-online-p90-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online-p90 | 33.2 ms | 23.4 ms | 50.9 ms | p90 | 63 |

<a id="t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 9.03 | 8.75 | 9.33 | mean | 62 |
| <a id="bands-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.113 | 0.0625 | 0.167 | mean | 62 |
| <a id="bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 13.1 kB | 13.1 kB | 13.1 kB | mean | 560 |
| <a id="bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 507 kB | 507 kB | 507 kB | mean | 2 |
| <a id="bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 89.5 kB | 89.5 kB | 89.5 kB | mean | 2 |
| <a id="bytes-later-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 118 kB | 115 kB | 123 kB | mean | 62 |
| <a id="bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 109 kB | 106 kB | 113 kB | mean | 62 |
| <a id="bytes-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 9.09 kB | 8.84 kB | 9.35 kB | mean | 62 |
| <a id="coordinator-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 3.01 MB | 3.01 MB | 3.01 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 7.54 MB | 7.29 MB | 7.81 MB | mean | 62 |
| <a id="coordinator-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 7.32 MB | 7.08 MB | 7.59 MB | mean | 62 |
| <a id="coordinator-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 220 kB | 213 kB | 227 kB | mean | 62 |
| <a id="cpu-coordinator-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 19.2 ms | 18.9 ms | 19.5 ms | median | 62 |
| <a id="cpu-coordinator-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 16.2 ms | 16.1 ms | 16.2 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 16.6 ms | 16.3 ms | 16.8 ms | median | 62 |
| <a id="cpu-coordinator-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 2.61 ms | 2.56 ms | 2.66 ms | median | 62 |
| <a id="cpu-party-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 151 ms | 148 ms | 154 ms | median | 62 |
| <a id="cpu-party-fill-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 587 ms | 586 ms | 587 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 87.2 ms | 87 ms | 87.3 ms | median | 2 |
| <a id="cpu-party-mean-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 144 ms | 141 ms | 147 ms | median | 62 |
| <a id="cpu-party-mean-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 82.8 ms | 82.7 ms | 82.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 124 ms | 122 ms | 126 ms | median | 62 |
| <a id="cpu-party-mean-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 19.9 ms | 19.4 ms | 20.5 ms | median | 62 |
| <a id="cpu-party-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 130 ms | 128 ms | 132 ms | median | 62 |
| <a id="cpu-party-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 20.9 ms | 20.3 ms | 21.4 ms | median | 62 |
| <a id="gates-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1 | 1 | 1 | mean | 62 |
| <a id="in-bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 64.3 kB | 64.1 kB | 64.4 kB | mean | 560 |
| <a id="in-bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 2.64 MB | 2.64 MB | 2.64 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 233 kB | 233 kB | 233 kB | mean | 2 |
| <a id="in-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 580 kB | 561 kB | 601 kB | mean | 62 |
| <a id="in-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 564 kB | 545 kB | 584 kB | mean | 62 |
| <a id="in-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 16.9 kB | 16.4 kB | 17.5 kB | mean | 62 |
| <a id="kept-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 3.05 | 2.84 | 3.27 | mean | 62 |
| <a id="rounds-fill-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 144 | 144 | 144 | mean | 2 |
| <a id="rounds-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 73 | 73 | 73 | mean | 2 |
| <a id="rounds-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 144 | 144 | 144 | mean | 16 |
| <a id="rounds-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 10.5 | 10.1 | 11 | mean | 62 |
| <a id="rounds-online-p90-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 14 | 9 | 25 | p90 | 62 |
| <a id="store-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 51.1 kB | 51.1 kB | 51.1 kB | mean | 2 |
| <a id="store-pool-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 721 kB | 721 kB | 721 kB | mean | 1 |
| <a id="verify-bytes-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 62 |
| <a id="wall-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 174 ms | 171 ms | 178 ms | median | 62 |
| <a id="wall-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 106 ms | 106 ms | 107 ms | median | 2 |
| <a id="wall-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 150 ms | 147 ms | 153 ms | median | 62 |
| <a id="wall-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 24.3 ms | 23.6 ms | 25 ms | median | 62 |
| <a id="wall-online-p90-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 34 ms | 22.6 ms | 46.4 ms | p90 | 62 |

<a id="t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>attempts-used | 9.03 | 8.75 | 9.33 | mean | 62 |
| <a id="bands-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.0323 | 0.0312 | 0.0333 | mean | 62 |
| <a id="bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 11.4 kB | 11.4 kB | 11.4 kB | mean | 560 |
| <a id="bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 453 kB | 453 kB | 453 kB | mean | 2 |
| <a id="bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 64.5 kB | 64.5 kB | 64.5 kB | mean | 2 |
| <a id="bytes-later-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-later | 103 kB | 99.7 kB | 106 kB | mean | 62 |
| <a id="bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 95.2 kB | 92.3 kB | 98.3 kB | mean | 62 |
| <a id="bytes-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-online | 7.6 kB | 7.5 kB | 7.71 kB | mean | 62 |
| <a id="coordinator-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 3.01 MB | 3.01 MB | 3.01 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 7.52 MB | 7.29 MB | 7.77 MB | mean | 62 |
| <a id="coordinator-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 7.3 MB | 7.08 MB | 7.55 MB | mean | 62 |
| <a id="coordinator-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 219 kB | 214 kB | 224 kB | mean | 62 |
| <a id="cpu-coordinator-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 15.3 ms | 15.2 ms | 15.5 ms | median | 62 |
| <a id="cpu-coordinator-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 13.3 ms | 13.2 ms | 13.4 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 13 ms | 12.8 ms | 13.1 ms | median | 62 |
| <a id="cpu-coordinator-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 2.36 ms | 2.36 ms | 2.36 ms | median | 62 |
| <a id="cpu-party-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party | 150 ms | 148 ms | 153 ms | median | 62 |
| <a id="cpu-party-fill-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 596 ms | 594 ms | 599 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 86.7 ms | 86.1 ms | 87.4 ms | median | 2 |
| <a id="cpu-party-mean-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 144 ms | 142 ms | 146 ms | median | 62 |
| <a id="cpu-party-mean-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 81.5 ms | 81.2 ms | 81.8 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 124 ms | 122 ms | 126 ms | median | 62 |
| <a id="cpu-party-mean-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 19.6 ms | 19.4 ms | 19.8 ms | median | 62 |
| <a id="cpu-party-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 130 ms | 128 ms | 132 ms | median | 62 |
| <a id="cpu-party-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 20.5 ms | 20.2 ms | 20.7 ms | median | 62 |
| <a id="gates-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 62 |
| <a id="in-bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 64.1 kB | 64 kB | 64.1 kB | mean | 560 |
| <a id="in-bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 2.64 MB | 2.64 MB | 2.64 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 233 kB | 233 kB | 233 kB | mean | 2 |
| <a id="in-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 579 kB | 561 kB | 598 kB | mean | 62 |
| <a id="in-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 562 kB | 545 kB | 581 kB | mean | 62 |
| <a id="in-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 16.8 kB | 16.4 kB | 17.2 kB | mean | 62 |
| <a id="kept-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>kept-used | 3.02 | 2.91 | 3.13 | mean | 62 |
| <a id="rounds-fill-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 144 | 144 | 144 | mean | 2 |
| <a id="rounds-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 73 | 73 | 73 | mean | 2 |
| <a id="rounds-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 144 | 144 | 144 | mean | 16 |
| <a id="rounds-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online | 11.3 | 11.1 | 11.4 | mean | 62 |
| <a id="rounds-online-p90-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 15 | 10 | 33 | p90 | 62 |
| <a id="store-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>store | 50.2 kB | 50.2 kB | 50.2 kB | mean | 2 |
| <a id="store-pool-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>store-pool | 721 kB | 721 kB | 721 kB | mean | 1 |
| <a id="verify-bytes-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>void-used | 0.0161 | 0 | 0.0312 | mean | 62 |
| <a id="wall-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>wall | 171 ms | 169 ms | 173 ms | median | 62 |
| <a id="wall-keygen-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 107 ms | 104 ms | 109 ms | median | 2 |
| <a id="wall-offline-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-offline | 146 ms | 145 ms | 148 ms | median | 62 |
| <a id="wall-online-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online | 24.2 ms | 24 ms | 24.4 ms | median | 62 |
| <a id="wall-online-p90-t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 36.9 ms | 22.1 ms | 70.6 ms | p90 | 62 |

<a id="t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>

## t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 1, ahead = yes, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>accept | 0.189 | 0.185 | 0.193 | mean | 550 |
| <a id="attempts-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>attempts-used | 5.29 | 5.19 | 5.39 | mean | 104 |
| <a id="bands-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>bands-used | 0.0962 | 0.0755 | 0.118 | mean | 104 |
| <a id="bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-attempt | 11.8 kB | 11.7 kB | 11.9 kB | mean | 550 |
| <a id="bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-fill | 605 kB | 605 kB | 605 kB | mean | 2 |
| <a id="bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-keygen | 64.5 kB | 64.5 kB | 64.5 kB | mean | 2 |
| <a id="bytes-later-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-later | 62.6 kB | 60.8 kB | 64.4 kB | mean | 104 |
| <a id="bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-offline | 54.9 kB | 53.2 kB | 56.7 kB | mean | 104 |
| <a id="bytes-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-online | 7.71 kB | 7.62 kB | 7.81 kB | mean | 104 |
| <a id="coordinator-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 3.01 MB | 3.01 MB | 3.01 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-later | 4.34 MB | 4.21 MB | 4.48 MB | mean | 104 |
| <a id="coordinator-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-offline | 4.19 MB | 4.06 MB | 4.32 MB | mean | 104 |
| <a id="coordinator-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-online | 156 kB | 154 kB | 158 kB | mean | 104 |
| <a id="cpu-coordinator-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator | 9.95 ms | 9.87 ms | 10 ms | median | 104 |
| <a id="cpu-coordinator-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 13.3 ms | 13.3 ms | 13.4 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator-offline | 7.04 ms | 6.98 ms | 7.1 ms | median | 104 |
| <a id="cpu-coordinator-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator-online | 2.91 ms | 2.88 ms | 2.94 ms | median | 104 |
| <a id="cpu-party-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party | 92 ms | 90.8 ms | 93.3 ms | median | 104 |
| <a id="cpu-party-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-fill | 864 ms | 848 ms | 880 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-keygen | 85.9 ms | 85.7 ms | 86 ms | median | 2 |
| <a id="cpu-party-mean-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean | 88 ms | 86.8 ms | 89.2 ms | median | 104 |
| <a id="cpu-party-mean-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 81.4 ms | 81.3 ms | 81.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean-offline | 71.1 ms | 70.1 ms | 72.2 ms | median | 104 |
| <a id="cpu-party-mean-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean-online | 16.9 ms | 16.7 ms | 17 ms | median | 104 |
| <a id="cpu-party-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-offline | 73.7 ms | 72.6 ms | 74.8 ms | median | 104 |
| <a id="cpu-party-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-online | 18.3 ms | 18.1 ms | 18.5 ms | median | 104 |
| <a id="gates-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 104 |
| <a id="in-bytes-attempt-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-attempt | 63.2 kB | 62.5 kB | 63.9 kB | mean | 550 |
| <a id="in-bytes-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-fill | 3.59 MB | 3.59 MB | 3.59 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-keygen | 233 kB | 233 kB | 233 kB | mean | 2 |
| <a id="in-bytes-later-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-later | 334 kB | 324 kB | 345 kB | mean | 104 |
| <a id="in-bytes-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-offline | 322 kB | 312 kB | 333 kB | mean | 104 |
| <a id="in-bytes-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-online | 12 kB | 11.8 kB | 12.1 kB | mean | 104 |
| <a id="kept-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>kept-used | 1.74 | 1.68 | 1.8 | mean | 104 |
| <a id="rounds-fill-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-fill | 202 | 202 | 202 | mean | 2 |
| <a id="rounds-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-keygen | 73 | 73 | 73 | mean | 2 |
| <a id="rounds-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-offline | 101 | 101 | 101 | mean | 16 |
| <a id="rounds-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-online | 23.6 | 23.1 | 24 | mean | 104 |
| <a id="rounds-online-p90-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-online-p90 | 41 | 17.5 | 114 | p90 | 104 |
| <a id="store-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>store | 50.2 kB | 50.2 kB | 50.2 kB | mean | 2 |
| <a id="store-pool-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>store-pool | 936 kB | 936 kB | 936 kB | mean | 1 |
| <a id="verify-bytes-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 104 |
| <a id="wall-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall | 104 ms | 103 ms | 106 ms | median | 104 |
| <a id="wall-keygen-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-keygen | 102 ms | 102 ms | 102 ms | median | 2 |
| <a id="wall-offline-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-offline | 82.6 ms | 81.5 ms | 83.7 ms | median | 104 |
| <a id="wall-online-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-online | 21.8 ms | 21.6 ms | 22 ms | median | 104 |
| <a id="wall-online-p90-t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-online-p90 | 33.6 ms | 19 ms | 62.4 ms | p90 | 104 |

<a id="t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 9, n = 17, f = 8, online = 17, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>accept | 0.2 | 0.164 | 0.239 | mean | 245 |
| <a id="attempts-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 5 | 4.18 | 6.1 | mean | 49 |
| <a id="bands-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.163 | 0.0952 | 0.214 | mean | 49 |
| <a id="bytes-attempt-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 56.3 kB | 55.3 kB | 57.3 kB | mean | 245 |
| <a id="bytes-fill-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 2.05 MB | 2.05 MB | 2.05 MB | mean | 2 |
| <a id="bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 443 kB | 443 kB | 443 kB | mean | 2 |
| <a id="bytes-later-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 281 kB | 240 kB | 337 kB | mean | 49 |
| <a id="bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 263 kB | 223 kB | 317 kB | mean | 49 |
| <a id="bytes-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 17.9 kB | 16.5 kB | 19.9 kB | mean | 49 |
| <a id="coordinator-bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 9.58 MB | 9.58 MB | 9.58 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 7.12 MB | 6.06 MB | 8.52 MB | mean | 49 |
| <a id="coordinator-bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 6.83 MB | 5.8 MB | 8.2 MB | mean | 49 |
| <a id="coordinator-bytes-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 291 kB | 264 kB | 326 kB | mean | 49 |
| <a id="cpu-coordinator-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 10.2 ms | 9.41 ms | 11 ms | median | 49 |
| <a id="cpu-coordinator-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 16.3 ms | 15.6 ms | 17 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 6.76 ms | 6.2 ms | 7.31 ms | median | 49 |
| <a id="cpu-coordinator-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 3.45 ms | 3.21 ms | 3.68 ms | median | 49 |
| <a id="cpu-party-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 767 ms | 699 ms | 834 ms | median | 49 |
| <a id="cpu-party-fill-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 4.68 s | 4.66 s | 4.7 s | median | 2 |
| <a id="cpu-party-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 498 ms | 496 ms | 500 ms | median | 2 |
| <a id="cpu-party-mean-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 763 ms | 696 ms | 830 ms | median | 49 |
| <a id="cpu-party-mean-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 488 ms | 487 ms | 490 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 624 ms | 566 ms | 682 ms | median | 49 |
| <a id="cpu-party-mean-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 139 ms | 130 ms | 147 ms | median | 49 |
| <a id="cpu-party-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 627 ms | 568 ms | 686 ms | median | 49 |
| <a id="cpu-party-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 142 ms | 134 ms | 151 ms | median | 49 |
| <a id="gates-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1 | 1 | 1 | mean | 49 |
| <a id="in-bytes-attempt-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 83.7 kB | 82.3 kB | 85.3 kB | mean | 245 |
| <a id="in-bytes-fill-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 3.07 MB | 3.07 MB | 3.07 MB | mean | 2 |
| <a id="in-bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 563 kB | 563 kB | 563 kB | mean | 2 |
| <a id="in-bytes-later-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 419 kB | 357 kB | 501 kB | mean | 49 |
| <a id="in-bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 402 kB | 341 kB | 482 kB | mean | 49 |
| <a id="in-bytes-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 17.1 kB | 15.5 kB | 19.2 kB | mean | 49 |
| <a id="kept-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 1.76 | 1.61 | 1.95 | mean | 49 |
| <a id="rounds-fill-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 154 | 154 | 154 | mean | 2 |
| <a id="rounds-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 81 | 81 | 81 | mean | 2 |
| <a id="rounds-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 154 | 154 | 154 | mean | 8 |
| <a id="rounds-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 33.6 | 30 | 38.4 | mean | 49 |
| <a id="store-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 430 kB | 430 kB | 430 kB | mean | 2 |
| <a id="store-pool-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 652 kB | 652 kB | 652 kB | mean | 1 |
| <a id="verify-bytes-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 49 |
| <a id="wall-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 792 ms | 723 ms | 861 ms | median | 49 |
| <a id="wall-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 525 ms | 523 ms | 528 ms | median | 2 |
| <a id="wall-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 641 ms | 582 ms | 701 ms | median | 49 |
| <a id="wall-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 151 ms | 142 ms | 160 ms | median | 49 |

<a id="t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 9, n = 17, f = 8, online = 17, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>accept | 0.168 | 0.156 | 0.18 | mean | 256 |
| <a id="attempts-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>attempts-used | 5.95 | 5.57 | 6.4 | mean | 43 |
| <a id="bands-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.302 | 0.2 | 0.391 | mean | 43 |
| <a id="bytes-attempt-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 55.1 kB | 54.9 kB | 55.2 kB | mean | 256 |
| <a id="bytes-fill-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 2.04 MB | 2.04 MB | 2.04 MB | mean | 2 |
| <a id="bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 439 kB | 439 kB | 439 kB | mean | 2 |
| <a id="bytes-later-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-later | 328 kB | 307 kB | 352 kB | mean | 43 |
| <a id="bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 308 kB | 288 kB | 331 kB | mean | 43 |
| <a id="bytes-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-online | 19.7 kB | 19 kB | 20.5 kB | mean | 43 |
| <a id="coordinator-bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 9.58 MB | 9.58 MB | 9.58 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 8.31 MB | 7.78 MB | 8.92 MB | mean | 43 |
| <a id="coordinator-bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 7.99 MB | 7.47 MB | 8.58 MB | mean | 43 |
| <a id="coordinator-bytes-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 321 kB | 308 kB | 336 kB | mean | 43 |
| <a id="cpu-coordinator-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 9.14 ms | 8.9 ms | 9.38 ms | median | 43 |
| <a id="cpu-coordinator-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 13.8 ms | 13.1 ms | 14.6 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 5.78 ms | 5.63 ms | 5.93 ms | median | 43 |
| <a id="cpu-coordinator-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 3.36 ms | 3.27 ms | 3.45 ms | median | 43 |
| <a id="cpu-party-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party | 841 ms | 815 ms | 868 ms | median | 43 |
| <a id="cpu-party-fill-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 4.57 s | 4.57 s | 4.58 s | median | 2 |
| <a id="cpu-party-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 479 ms | 478 ms | 479 ms | median | 2 |
| <a id="cpu-party-mean-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 839 ms | 812 ms | 865 ms | median | 43 |
| <a id="cpu-party-mean-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 473 ms | 473 ms | 473 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 691 ms | 669 ms | 714 ms | median | 43 |
| <a id="cpu-party-mean-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 147 ms | 144 ms | 151 ms | median | 43 |
| <a id="cpu-party-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 693 ms | 670 ms | 716 ms | median | 43 |
| <a id="cpu-party-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 150 ms | 147 ms | 154 ms | median | 43 |
| <a id="gates-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 43 |
| <a id="in-bytes-attempt-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 82.1 kB | 82 kB | 82.2 kB | mean | 256 |
| <a id="in-bytes-fill-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 3.07 MB | 3.07 MB | 3.07 MB | mean | 2 |
| <a id="in-bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 563 kB | 563 kB | 563 kB | mean | 2 |
| <a id="in-bytes-later-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 489 kB | 458 kB | 525 kB | mean | 43 |
| <a id="in-bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 470 kB | 440 kB | 505 kB | mean | 43 |
| <a id="in-bytes-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 18.9 kB | 18.1 kB | 19.8 kB | mean | 43 |
| <a id="kept-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>kept-used | 1.86 | 1.74 | 2 | mean | 43 |
| <a id="rounds-fill-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 154 | 154 | 154 | mean | 2 |
| <a id="rounds-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 81 | 81 | 81 | mean | 2 |
| <a id="rounds-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 154 | 154 | 154 | mean | 8 |
| <a id="rounds-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online | 38 | 36.3 | 40 | mean | 43 |
| <a id="store-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>store | 429 kB | 429 kB | 429 kB | mean | 2 |
| <a id="store-pool-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>store-pool | 652 kB | 652 kB | 652 kB | mean | 1 |
| <a id="verify-bytes-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 43 |
| <a id="wall-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall | 867 ms | 840 ms | 894 ms | median | 43 |
| <a id="wall-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 499 ms | 499 ms | 499 ms | median | 2 |
| <a id="wall-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-offline | 707 ms | 684 ms | 731 ms | median | 43 |
| <a id="wall-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online | 160 ms | 156 ms | 164 ms | median | 43 |

<a id="t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>

## t = 9, n = 17, f = 8, online = 17, batch = 32, slots = 1, at-once = 1, ahead = no, streams = keccak, keygen = run

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>accept | 0.159 | 0.125 | 0.234 | mean | 320 |
| <a id="attempts-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>attempts-used | 6.27 | 4.27 | 8 | mean | 51 |
| <a id="bands-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>bands-used | 0.216 | 0.0667 | 0.333 | mean | 51 |
| <a id="bytes-attempt-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>bytes-attempt | 54.4 kB | 53.2 kB | 56.3 kB | mean | 320 |
| <a id="bytes-fill-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>bytes-fill | 2.04 MB | 2.04 MB | 2.04 MB | mean | 5 |
| <a id="bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>bytes-keygen | 439 kB | 439 kB | 439 kB | mean | 5 |
| <a id="bytes-later-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>bytes-later | 341 kB | 240 kB | 432 kB | mean | 51 |
| <a id="bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>bytes-offline | 321 kB | 224 kB | 409 kB | mean | 51 |
| <a id="bytes-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>bytes-online | 20 kB | 16.4 kB | 23.3 kB | mean | 51 |
| <a id="coordinator-bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>coordinator-bytes-keygen | 9.58 MB | 9.58 MB | 9.58 MB | mean | 5 |
| <a id="coordinator-bytes-later-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>coordinator-bytes-later | 8.66 MB | 6.07 MB | 11 MB | mean | 51 |
| <a id="coordinator-bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>coordinator-bytes-offline | 8.34 MB | 5.8 MB | 10.6 MB | mean | 51 |
| <a id="coordinator-bytes-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>coordinator-bytes-online | 329 kB | 265 kB | 387 kB | mean | 51 |
| <a id="cpu-coordinator-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-coordinator | 11.6 ms | 9.75 ms | 12.8 ms | median | 51 |
| <a id="cpu-coordinator-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-coordinator-keygen | 13.1 ms | 13.1 ms | 13.2 ms | median | 5 |
| <a id="cpu-coordinator-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-coordinator-offline | 7.44 ms | 6.17 ms | 8.48 ms | median | 51 |
| <a id="cpu-coordinator-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-coordinator-online | 4.17 ms | 3.58 ms | 4.29 ms | median | 51 |
| <a id="cpu-party-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-party | 11.2 s | 9.11 s | 12.3 s | median | 51 |
| <a id="cpu-party-fill-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-party-fill | 55.2 s | 54.8 s | 55.3 s | median | 5 |
| <a id="cpu-party-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-party-keygen | 4.6 s | 4.56 s | 4.6 s | median | 5 |
| <a id="cpu-party-mean-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-party-mean | 10.7 s | 8.87 s | 11.8 s | median | 51 |
| <a id="cpu-party-mean-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-party-mean-keygen | 4.49 s | 4.43 s | 4.49 s | median | 5 |
| <a id="cpu-party-mean-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-party-mean-offline | 9.33 s | 7.72 s | 10.3 s | median | 51 |
| <a id="cpu-party-mean-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-party-mean-online | 1.33 s | 1.15 s | 1.39 s | median | 51 |
| <a id="cpu-party-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-party-offline | 9.83 s | 7.96 s | 10.9 s | median | 51 |
| <a id="cpu-party-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>cpu-party-online | 1.36 s | 1.19 s | 1.42 s | median | 51 |
| <a id="gates-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 51 |
| <a id="in-bytes-attempt-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>in-bytes-attempt | 81.2 kB | 79.7 kB | 83.6 kB | mean | 320 |
| <a id="in-bytes-fill-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>in-bytes-fill | 3.07 MB | 3.07 MB | 3.07 MB | mean | 5 |
| <a id="in-bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>in-bytes-keygen | 563 kB | 563 kB | 563 kB | mean | 5 |
| <a id="in-bytes-later-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>in-bytes-later | 510 kB | 357 kB | 647 kB | mean | 51 |
| <a id="in-bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>in-bytes-offline | 490 kB | 341 kB | 624 kB | mean | 51 |
| <a id="in-bytes-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>in-bytes-online | 19.3 kB | 15.6 kB | 22.8 kB | mean | 51 |
| <a id="kept-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>kept-used | 1.76 | 1.47 | 2.25 | mean | 51 |
| <a id="rounds-fill-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>rounds-fill | 154 | 154 | 154 | mean | 5 |
| <a id="rounds-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>rounds-keygen | 81 | 81 | 81 | mean | 5 |
| <a id="rounds-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>rounds-offline | 154 | 154 | 154 | mean | 10 |
| <a id="rounds-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>rounds-online | 38.8 | 29.6 | 47.2 | mean | 51 |
| <a id="rounds-online-p90-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>rounds-online-p90 | 65 | 33 | 149 | p90 | 51 |
| <a id="store-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>store | 429 kB | 429 kB | 429 kB | mean | 5 |
| <a id="store-pool-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>store-pool | 652 kB | 652 kB | 652 kB | mean | 1 |
| <a id="verify-bytes-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 51 |
| <a id="wall-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>wall | 11.3 s | 9.41 s | 12.5 s | median | 51 |
| <a id="wall-keygen-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>wall-keygen | 4.63 s | 4.59 s | 4.63 s | median | 5 |
| <a id="wall-offline-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>wall-offline | 9.89 s | 8.18 s | 11 s | median | 51 |
| <a id="wall-online-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>wall-online | 1.41 s | 1.23 s | 1.48 s | median | 51 |
| <a id="wall-online-p90-t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>wall-online-p90 | 2.13 s | 1.02 s | 4.36 s | p90 | 51 |

<a id="t9-n17-f8-online17-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 9, n = 17, f = 8, online = 17, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n17-f8-online17-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 544 kB | 540 kB | 549 kB | mean | 4 |
| <a id="wall-first-t9-n17-f8-online17-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 1.63 s | 1.6 s | 1.66 s | median | 4 |

<a id="t9-n17-f8-online17-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 9, n = 17, f = 8, online = 17, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n17-f8-online17-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-first | 538 kB | 536 kB | 540 kB | mean | 4 |
| <a id="wall-first-t9-n17-f8-online17-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-first | 1.55 s | 1.53 s | 1.56 s | median | 4 |

<a id="t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 9, n = 17, f = 8, online = 17, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 8.53 | 8 | 9.14 | mean | 30 |
| <a id="bands-used-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.133 | 0.125 | 0.143 | mean | 30 |
| <a id="bytes-attempt-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 55.5 kB | 55.2 kB | 55.8 kB | mean | 256 |
| <a id="bytes-fill-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 2.05 MB | 2.05 MB | 2.05 MB | mean | 2 |
| <a id="bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 443 kB | 443 kB | 443 kB | mean | 2 |
| <a id="bytes-later-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 474 kB | 442 kB | 510 kB | mean | 30 |
| <a id="bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 449 kB | 419 kB | 484 kB | mean | 30 |
| <a id="bytes-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 24.2 kB | 23.1 kB | 25.6 kB | mean | 30 |
| <a id="coordinator-bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 9.58 MB | 9.58 MB | 9.58 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 12 MB | 11.2 MB | 12.9 MB | mean | 30 |
| <a id="coordinator-bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 11.6 MB | 10.8 MB | 12.5 MB | mean | 30 |
| <a id="coordinator-bytes-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 393 kB | 373 kB | 415 kB | mean | 30 |
| <a id="cpu-coordinator-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 13.6 ms | 13.2 ms | 14 ms | median | 30 |
| <a id="cpu-coordinator-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 14.5 ms | 14.4 ms | 14.7 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 10.9 ms | 10.6 ms | 11.1 ms | median | 30 |
| <a id="cpu-coordinator-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 2.74 ms | 2.67 ms | 2.81 ms | median | 30 |
| <a id="cpu-party-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 1.19 s | 1.15 s | 1.23 s | median | 30 |
| <a id="cpu-party-fill-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 4.79 s | 4.72 s | 4.87 s | median | 2 |
| <a id="cpu-party-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 489 ms | 484 ms | 494 ms | median | 2 |
| <a id="cpu-party-mean-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 1.18 s | 1.14 s | 1.23 s | median | 30 |
| <a id="cpu-party-mean-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 485 ms | 481 ms | 490 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 1.01 s | 972 ms | 1.05 s | median | 30 |
| <a id="cpu-party-mean-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 175 ms | 169 ms | 181 ms | median | 30 |
| <a id="cpu-party-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 1.01 s | 975 ms | 1.05 s | median | 30 |
| <a id="cpu-party-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 178 ms | 172 ms | 184 ms | median | 30 |
| <a id="gates-used-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1 | 1 | 1 | mean | 30 |
| <a id="in-bytes-attempt-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 82.6 kB | 82.2 kB | 83 kB | mean | 256 |
| <a id="in-bytes-fill-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 3.07 MB | 3.07 MB | 3.07 MB | mean | 2 |
| <a id="in-bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 563 kB | 563 kB | 563 kB | mean | 2 |
| <a id="in-bytes-later-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 705 kB | 658 kB | 759 kB | mean | 30 |
| <a id="in-bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 682 kB | 636 kB | 735 kB | mean | 30 |
| <a id="in-bytes-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 23.1 kB | 22 kB | 24.4 kB | mean | 30 |
| <a id="kept-used-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 3.1 | 2.75 | 3.5 | mean | 30 |
| <a id="rounds-fill-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 154 | 154 | 154 | mean | 2 |
| <a id="rounds-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 81 | 81 | 81 | mean | 2 |
| <a id="rounds-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 154 | 154 | 154 | mean | 8 |
| <a id="rounds-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 16.7 | 16.2 | 17.3 | mean | 30 |
| <a id="store-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 430 kB | 430 kB | 430 kB | mean | 2 |
| <a id="store-pool-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 652 kB | 652 kB | 652 kB | mean | 1 |
| <a id="verify-bytes-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 30 |
| <a id="wall-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 1.22 s | 1.18 s | 1.26 s | median | 30 |
| <a id="wall-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 507 ms | 502 ms | 512 ms | median | 2 |
| <a id="wall-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 1.04 s | 998 ms | 1.07 s | median | 30 |
| <a id="wall-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 185 ms | 179 ms | 191 ms | median | 30 |

<a id="t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 9, n = 17, f = 8, online = 17, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>attempts-used | 10.7 | 9.14 | 12.8 | mean | 24 |
| <a id="bands-used-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.25 | 0.2 | 0.286 | mean | 24 |
| <a id="bytes-attempt-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 54.2 kB | 53.1 kB | 55.4 kB | mean | 256 |
| <a id="bytes-fill-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 2.04 MB | 2.04 MB | 2.04 MB | mean | 2 |
| <a id="bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 439 kB | 439 kB | 439 kB | mean | 2 |
| <a id="bytes-later-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-later | 578 kB | 506 kB | 679 kB | mean | 24 |
| <a id="bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 550 kB | 481 kB | 648 kB | mean | 24 |
| <a id="bytes-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-online | 27.9 kB | 25.5 kB | 31.2 kB | mean | 24 |
| <a id="coordinator-bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 9.58 MB | 9.58 MB | 9.58 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 14.7 MB | 12.8 MB | 17.3 MB | mean | 24 |
| <a id="coordinator-bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 14.3 MB | 12.4 MB | 16.8 MB | mean | 24 |
| <a id="coordinator-bytes-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 455 kB | 414 kB | 513 kB | mean | 24 |
| <a id="cpu-coordinator-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 13.4 ms | 12.4 ms | 14.4 ms | median | 24 |
| <a id="cpu-coordinator-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 12.3 ms | 12.3 ms | 12.3 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 10.4 ms | 9.58 ms | 11.3 ms | median | 24 |
| <a id="cpu-coordinator-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 2.98 ms | 2.86 ms | 3.1 ms | median | 24 |
| <a id="cpu-party-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party | 1.46 s | 1.36 s | 1.57 s | median | 24 |
| <a id="cpu-party-fill-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 4.57 s | 4.56 s | 4.57 s | median | 2 |
| <a id="cpu-party-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 479 ms | 476 ms | 482 ms | median | 2 |
| <a id="cpu-party-mean-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 1.46 s | 1.35 s | 1.56 s | median | 24 |
| <a id="cpu-party-mean-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 472 ms | 471 ms | 472 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 1.26 s | 1.16 s | 1.35 s | median | 24 |
| <a id="cpu-party-mean-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 200 ms | 191 ms | 209 ms | median | 24 |
| <a id="cpu-party-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 1.26 s | 1.17 s | 1.36 s | median | 24 |
| <a id="cpu-party-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 202 ms | 193 ms | 212 ms | median | 24 |
| <a id="gates-used-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 24 |
| <a id="in-bytes-attempt-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 81.1 kB | 79.6 kB | 82.7 kB | mean | 256 |
| <a id="in-bytes-fill-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 3.07 MB | 3.07 MB | 3.07 MB | mean | 2 |
| <a id="in-bytes-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 563 kB | 563 kB | 563 kB | mean | 2 |
| <a id="in-bytes-later-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 865 kB | 756 kB | 1.02 MB | mean | 24 |
| <a id="in-bytes-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 839 kB | 731 kB | 989 kB | mean | 24 |
| <a id="in-bytes-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 26.8 kB | 24.3 kB | 30.2 kB | mean | 24 |
| <a id="kept-used-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>kept-used | 3.33 | 3.3 | 3.36 | mean | 24 |
| <a id="rounds-fill-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 154 | 154 | 154 | mean | 2 |
| <a id="rounds-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 81 | 81 | 81 | mean | 2 |
| <a id="rounds-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 154 | 154 | 154 | mean | 8 |
| <a id="rounds-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online | 18.3 | 17.6 | 19.4 | mean | 24 |
| <a id="store-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>store | 429 kB | 429 kB | 429 kB | mean | 2 |
| <a id="store-pool-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>store-pool | 652 kB | 652 kB | 652 kB | mean | 1 |
| <a id="verify-bytes-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 24 |
| <a id="wall-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall | 1.5 s | 1.39 s | 1.61 s | median | 24 |
| <a id="wall-keygen-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 497 ms | 494 ms | 500 ms | median | 2 |
| <a id="wall-offline-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-offline | 1.29 s | 1.19 s | 1.39 s | median | 24 |
| <a id="wall-online-t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online | 212 ms | 203 ms | 222 ms | median | 24 |

<a id="t9-n17-f8-online17-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 9, n = 17, f = 8, online = 17, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n17-f8-online17-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 550 kB | 549 kB | 551 kB | mean | 4 |
| <a id="wall-first-t9-n17-f8-online17-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 1.63 s | 1.6 s | 1.66 s | median | 4 |

<a id="t9-n17-f8-online17-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 9, n = 17, f = 8, online = 17, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n17-f8-online17-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-first | 547 kB | 546 kB | 548 kB | mean | 4 |
| <a id="wall-first-t9-n17-f8-online17-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-first | 1.59 s | 1.58 s | 1.59 s | median | 4 |

<a id="t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 9, n = 25, f = 8, online = 25, batch = 36, slots = 9, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>accept | 0.261 | 0.261 | 0.261 | mean | 283 |
| <a id="attempts-used-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>attempts-used | 3.82 | 3.82 | 3.82 | mean | 74 |
| <a id="bands-used-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.243 | 0.243 | 0.243 | mean | 74 |
| <a id="bytes-attempt-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 9.91 kB | 9.91 kB | 9.91 kB | mean | 283 |
| <a id="bytes-fill-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 318 kB | 318 kB | 318 kB | mean | 1 |
| <a id="bytes-keygen-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="bytes-later-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-later | 37.9 kB | 37.9 kB | 37.9 kB | mean | 74 |
| <a id="bytes-offline-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 28.8 kB | 28.8 kB | 28.8 kB | mean | 74 |
| <a id="bytes-online-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-online | 9.13 kB | 9.13 kB | 9.13 kB | mean | 74 |
| <a id="coordinator-bytes-keygen-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 532 MB | 532 MB | 532 MB | mean | 1 |
| <a id="coordinator-bytes-later-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 7.72 MB | 7.72 MB | 7.72 MB | mean | 74 |
| <a id="coordinator-bytes-offline-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 7.46 MB | 7.46 MB | 7.46 MB | mean | 74 |
| <a id="coordinator-bytes-online-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 257 kB | 257 kB | 257 kB | mean | 74 |
| <a id="cpu-coordinator-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 23.5 ms | 23.5 ms | 23.5 ms | median | 74 |
| <a id="cpu-coordinator-keygen-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 655 ms | 655 ms | 655 ms | median | 1 |
| <a id="cpu-coordinator-offline-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 17.9 ms | 17.9 ms | 17.9 ms | median | 74 |
| <a id="cpu-coordinator-online-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 5.68 ms | 5.68 ms | 5.68 ms | median | 74 |
| <a id="cpu-party-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party | 65.3 s | 65.3 s | 65.3 s | median | 74 |
| <a id="cpu-party-fill-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 452 s | 452 s | 452 s | median | 1 |
| <a id="cpu-party-keygen-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 207 s | 207 s | 207 s | median | 1 |
| <a id="cpu-party-mean-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 64.7 s | 64.7 s | 64.7 s | median | 74 |
| <a id="cpu-party-mean-keygen-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 206 s | 206 s | 206 s | median | 1 |
| <a id="cpu-party-mean-offline-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 43.3 s | 43.3 s | 43.3 s | median | 74 |
| <a id="cpu-party-mean-online-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 21.4 s | 21.4 s | 21.4 s | median | 74 |
| <a id="cpu-party-offline-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 43.8 s | 43.8 s | 43.8 s | median | 74 |
| <a id="cpu-party-online-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 21.5 s | 21.5 s | 21.5 s | median | 74 |
| <a id="gates-used-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 74 |
| <a id="in-bytes-attempt-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 80.8 kB | 80.8 kB | 80.8 kB | mean | 283 |
| <a id="in-bytes-fill-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 3.29 MB | 3.29 MB | 3.29 MB | mean | 1 |
| <a id="in-bytes-keygen-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 21.3 MB | 21.3 MB | 21.3 MB | mean | 1 |
| <a id="in-bytes-later-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 309 kB | 309 kB | 309 kB | mean | 74 |
| <a id="in-bytes-offline-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 299 kB | 299 kB | 299 kB | mean | 74 |
| <a id="in-bytes-online-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 10.3 kB | 10.3 kB | 10.3 kB | mean | 74 |
| <a id="kept-used-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>kept-used | 1.35 | 1.35 | 1.35 | mean | 74 |
| <a id="rounds-fill-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 145 | 145 | 145 | mean | 1 |
| <a id="rounds-keygen-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 73 | 73 | 73 | mean | 1 |
| <a id="rounds-offline-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 145 | 145 | 145 | mean | 8 |
| <a id="rounds-online-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online | 18.7 | 18.7 | 18.7 | mean | 74 |
| <a id="rounds-online-p90-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 29.7 | 15 | 71 | p90 | 74 |
| <a id="store-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>store | 23.8 MB | 23.8 MB | 23.8 MB | mean | 1 |
| <a id="store-pool-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>store-pool | 744 kB | 744 kB | 744 kB | mean | 1 |
| <a id="verify-bytes-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 74 |
| <a id="wall-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>wall | 66.9 s | 66.9 s | 66.9 s | median | 74 |
| <a id="wall-keygen-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 208 s | 208 s | 208 s | median | 1 |
| <a id="wall-offline-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-offline | 44.3 s | 44.3 s | 44.3 s | median | 74 |
| <a id="wall-online-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online | 22.6 s | 22.6 s | 22.6 s | median | 74 |
| <a id="wall-online-p90-t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 28.6 s | 20.1 s | 44.4 s | p90 | 74 |

<a id="t9-n25-f8-online25-batch9-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 9, n = 25, f = 8, online = 25, batch = 9, slots = 9, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n25-f8-online25-batch9-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-first | 99.8 kB | 99.8 kB | 99.8 kB | mean | 1 |
| <a id="wall-first-t9-n25-f8-online25-batch9-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-first | 279 s | 279 s | 279 s | median | 1 |
