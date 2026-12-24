# Measured costs: Yedoma

T approve, and all N answer after the message, except at 7 of 10, where T do. Rows count the steady state, and the batch that fills the pool has its own rows. Bytes, rounds and times per signature vary with the row attempts-used, whose mean by design is 5.14 with one attempt at a time. The tables scale these rows, but not those with eight attempts at once. The scaling also covers the steps after the message that a signature makes once, so scaled rounds and bytes after the message lie up to 6% off the design's figures. At 9 of 25 the single run passed 0.26 of its attempts, so there scaled rounds, bytes and party time lie about a tenth above these figures, and bytes and path after the message more than a quarter above. Rows with guards are those of the sealed form. See the [page](../../ideas/test-hidden/yedoma.md), [specification](../../specs/yedoma.md), [yedoma](../../code/yedoma).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *guards*: the sealed form, with all its guards (yes) or the lean ones; *online*: parties that answer after the message, of whom T approve; *at-once*: attempts of one run after the message (above 1, the last run on a batch takes what is left, and no pass rate is given, since a run drops its other attempts at the first pass); *ahead*: nonces are made one batch ahead; *streams*: the generator of long streams; *slots*: gates that one message carries, with all holders online.

Costs of this design: *kept-used*: kept parts of nonces that runs have spent; *gates-used*: masks of the low part that runs have spent; *bands-used*: rounds that open places in doubt; *void-used*: attempts that their batch has closed; *bytes-fill*: bytes sent until the pool is full, in one batch, or in two if nonces are made ahead (in-bytes-fill, rounds-fill and cpu-party-fill sum in the same way); *bytes-attempt*: bytes sent for one attempt; *in-bytes-attempt*: bytes received for one attempt; *store-pool*: the pool of ready attempts, counted as if packed, with planes of bits in whole words (in memory it takes about 1.8 times as much).

This page has parts: 1, [2](yedoma-2.md).

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh yedoma guards=yes 2-of-3 3-of-5 5-of-9 2-of-4` | measured, 8 | `c43cfa9d38c0` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh yedoma 2-of-3 3-of-5 5-of-9 2-of-4` | measured, 8 | `c43cfa9d38c0` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh yedoma 2-of-3 5-of-9 3-of-7 5-of-13 ahead=yes at-once=1` | measured, 8 | `c43cfa9d38c0` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh yedoma guards=lean 2-of-4 3-of-7 4-of-10 5-of-13` | measured, 8 | `c43cfa9d38c0` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh yedoma guards=yes 3-of-7 4-of-10 5-of-13 7-of-10` | measured, 8 | `c43cfa9d38c0` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh yedoma 3-of-7 4-of-10 5-of-13 7-of-10` | measured, 8 | `c43cfa9d38c0` |

<a id="t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 2, n = 3, f = 1, online = 3, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>accept | 0.194 | 0.183 | 0.204 | mean | 1017 |
| <a id="attempts-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 5.17 | 4.89 | 5.47 | mean | 197 |
| <a id="bands-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.00508 | 0 | 0.0108 | mean | 197 |
| <a id="bytes-attempt-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 28.6 kB | 28.3 kB | 28.9 kB | mean | 1018 |
| <a id="bytes-fill-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 984 kB | 984 kB | 984 kB | mean | 2 |
| <a id="bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 75.8 kB | 75.8 kB | 75.8 kB | mean | 2 |
| <a id="bytes-later-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 148 kB | 141 kB | 155 kB | mean | 197 |
| <a id="bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 130 kB | 124 kB | 137 kB | mean | 197 |
| <a id="bytes-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 17.7 kB | 17.3 kB | 18.2 kB | mean | 197 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 266 kB | 266 kB | 266 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 492 kB | 470 kB | 516 kB | mean | 197 |
| <a id="coordinator-bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 440 kB | 420 kB | 463 kB | mean | 197 |
| <a id="coordinator-bytes-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 51.8 kB | 50.4 kB | 53.4 kB | mean | 197 |
| <a id="cpu-coordinator-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 2.73 ms | 2.66 ms | 2.79 ms | median | 197 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 2.22 ms | 2.18 ms | 2.27 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 1.57 ms | 1.52 ms | 1.61 ms | median | 197 |
| <a id="cpu-coordinator-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.16 ms | 1.13 ms | 1.18 ms | median | 197 |
| <a id="cpu-party-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 26.5 ms | 25.9 ms | 27.1 ms | median | 197 |
| <a id="cpu-party-fill-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 176 ms | 174 ms | 178 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 11.9 ms | 11.7 ms | 12.1 ms | median | 2 |
| <a id="cpu-party-mean-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 26.3 ms | 25.7 ms | 26.9 ms | median | 197 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 11.2 ms | 11 ms | 11.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 22 ms | 21.4 ms | 22.6 ms | median | 197 |
| <a id="cpu-party-mean-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 4.26 ms | 4.23 ms | 4.29 ms | median | 197 |
| <a id="cpu-party-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 22.1 ms | 21.5 ms | 22.7 ms | median | 197 |
| <a id="cpu-party-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 4.56 ms | 4.55 ms | 4.57 ms | median | 197 |
| <a id="gates-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1 | 1 | 1 | mean | 197 |
| <a id="in-bytes-attempt-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 31.8 kB | 31.5 kB | 32.1 kB | mean | 1018 |
| <a id="in-bytes-fill-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 1.12 MB | 1.12 MB | 1.12 MB | mean | 2 |
| <a id="in-bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 88.6 kB | 88.6 kB | 88.6 kB | mean | 2 |
| <a id="in-bytes-later-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 164 kB | 157 kB | 172 kB | mean | 197 |
| <a id="in-bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 147 kB | 140 kB | 154 kB | mean | 197 |
| <a id="in-bytes-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 17.3 kB | 16.8 kB | 17.8 kB | mean | 197 |
| <a id="kept-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 1.65 | 1.65 | 1.65 | mean | 197 |
| <a id="rounds-fill-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 130 | 130 | 130 | mean | 2 |
| <a id="rounds-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 130 | 130 | 130 | mean | 32 |
| <a id="rounds-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 33.6 | 32.5 | 34.8 | mean | 197 |
| <a id="rounds-online-p90-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 60 | 30 | 132 | p90 | 197 |
| <a id="store-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 17 kB | 17 kB | 17 kB | mean | 2 |
| <a id="store-pool-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 641 kB | 641 kB | 641 kB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0.00508 | 0 | 0.0108 | mean | 197 |
| <a id="wall-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 30.1 ms | 29.4 ms | 30.8 ms | median | 197 |
| <a id="wall-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 14.3 ms | 14 ms | 14.5 ms | median | 2 |
| <a id="wall-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 24.3 ms | 23.6 ms | 25 ms | median | 197 |
| <a id="wall-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 5.81 ms | 5.76 ms | 5.86 ms | median | 197 |
| <a id="wall-online-p90-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 9.46 ms | 4.98 ms | 25.6 ms | p90 | 197 |

<a id="t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 2, n = 3, f = 1, online = 3, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>accept | 0.186 | 0.175 | 0.197 | mean | 1018 |
| <a id="attempts-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>attempts-used | 5.39 | 5.08 | 5.73 | mean | 189 |
| <a id="bands-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.0159 | 0.0112 | 0.02 | mean | 189 |
| <a id="bytes-attempt-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 28.3 kB | 28.3 kB | 28.4 kB | mean | 1018 |
| <a id="bytes-fill-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 983 kB | 983 kB | 983 kB | mean | 2 |
| <a id="bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 75.3 kB | 75.3 kB | 75.3 kB | mean | 2 |
| <a id="bytes-later-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-later | 152 kB | 144 kB | 162 kB | mean | 189 |
| <a id="bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 134 kB | 127 kB | 143 kB | mean | 189 |
| <a id="bytes-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-online | 18 kB | 17.4 kB | 18.8 kB | mean | 189 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 266 kB | 266 kB | 266 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 508 kB | 479 kB | 540 kB | mean | 189 |
| <a id="coordinator-bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 455 kB | 429 kB | 485 kB | mean | 189 |
| <a id="coordinator-bytes-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 52.8 kB | 50.9 kB | 55.1 kB | mean | 189 |
| <a id="cpu-coordinator-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 2.42 ms | 2.35 ms | 2.48 ms | median | 189 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.98 ms | 1.94 ms | 2.01 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.35 ms | 1.31 ms | 1.4 ms | median | 189 |
| <a id="cpu-coordinator-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.06 ms | 1.04 ms | 1.09 ms | median | 189 |
| <a id="cpu-party-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party | 26.7 ms | 25.8 ms | 27.6 ms | median | 189 |
| <a id="cpu-party-fill-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 173 ms | 171 ms | 175 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 11.6 ms | 11.3 ms | 11.8 ms | median | 2 |
| <a id="cpu-party-mean-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 26.5 ms | 25.6 ms | 27.3 ms | median | 189 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 10.9 ms | 10.7 ms | 11.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 22.3 ms | 21.5 ms | 23.1 ms | median | 189 |
| <a id="cpu-party-mean-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 4.17 ms | 4.06 ms | 4.29 ms | median | 189 |
| <a id="cpu-party-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 22.5 ms | 21.7 ms | 23.2 ms | median | 189 |
| <a id="cpu-party-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 4.35 ms | 4.22 ms | 4.47 ms | median | 189 |
| <a id="gates-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 189 |
| <a id="in-bytes-attempt-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 31.4 kB | 31.4 kB | 31.5 kB | mean | 1018 |
| <a id="in-bytes-fill-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 1.12 MB | 1.12 MB | 1.12 MB | mean | 2 |
| <a id="in-bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 88.6 kB | 88.6 kB | 88.6 kB | mean | 2 |
| <a id="in-bytes-later-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 169 kB | 160 kB | 180 kB | mean | 189 |
| <a id="in-bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 152 kB | 143 kB | 162 kB | mean | 189 |
| <a id="in-bytes-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 17.6 kB | 17 kB | 18.4 kB | mean | 189 |
| <a id="kept-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>kept-used | 1.59 | 1.45 | 1.75 | mean | 189 |
| <a id="rounds-fill-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 130 | 130 | 130 | mean | 2 |
| <a id="rounds-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 130 | 130 | 130 | mean | 32 |
| <a id="rounds-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online | 34.4 | 32.7 | 36.2 | mean | 189 |
| <a id="rounds-online-p90-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 61.2 | 27 | 143 | p90 | 189 |
| <a id="store-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>store | 16.8 kB | 16.8 kB | 16.8 kB | mean | 2 |
| <a id="store-pool-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>store-pool | 641 kB | 641 kB | 641 kB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 189 |
| <a id="wall-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall | 30 ms | 28.9 ms | 31 ms | median | 189 |
| <a id="wall-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 13.7 ms | 13.4 ms | 14 ms | median | 2 |
| <a id="wall-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-offline | 24.4 ms | 23.5 ms | 25.3 ms | median | 189 |
| <a id="wall-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online | 5.54 ms | 5.4 ms | 5.69 ms | median | 189 |
| <a id="wall-online-p90-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 8.9 ms | 4.61 ms | 18.2 ms | p90 | 189 |

<a id="t2-n3-f1-online3-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 2, n = 3, f = 1, online = 3, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-online3-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 340 kB | 270 kB | 716 kB | mean | 32 |
| <a id="wall-first-t2-n3-f1-online3-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 63.8 ms | 61.9 ms | 71.5 ms | median | 32 |

<a id="t2-n3-f1-online3-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 2, n = 3, f = 1, online = 3, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-online3-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-first | 320 kB | 269 kB | 685 kB | mean | 32 |
| <a id="wall-first-t2-n3-f1-online3-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-first | 60.8 ms | 58.8 ms | 64.9 ms | median | 32 |

<a id="t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 2, n = 3, f = 1, online = 3, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 9.57 | 9.31 | 9.85 | mean | 107 |
| <a id="bands-used-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0 | 0 | 0 | mean | 107 |
| <a id="bytes-attempt-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 27.6 kB | 27.5 kB | 27.6 kB | mean | 1024 |
| <a id="bytes-fill-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 984 kB | 984 kB | 984 kB | mean | 2 |
| <a id="bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 75.8 kB | 75.8 kB | 75.8 kB | mean | 2 |
| <a id="bytes-later-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 264 kB | 256 kB | 272 kB | mean | 107 |
| <a id="bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 238 kB | 231 kB | 246 kB | mean | 107 |
| <a id="bytes-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 25.5 kB | 24.9 kB | 26.2 kB | mean | 107 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 266 kB | 266 kB | 266 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 878 kB | 851 kB | 905 kB | mean | 107 |
| <a id="coordinator-bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 803 kB | 779 kB | 829 kB | mean | 107 |
| <a id="coordinator-bytes-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 74.3 kB | 72.4 kB | 76.4 kB | mean | 107 |
| <a id="cpu-coordinator-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 4 ms | 3.94 ms | 4.05 ms | median | 107 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 2.11 ms | 2.1 ms | 2.13 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 2.85 ms | 2.81 ms | 2.9 ms | median | 107 |
| <a id="cpu-coordinator-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.14 ms | 1.13 ms | 1.15 ms | median | 107 |
| <a id="cpu-party-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 45.1 ms | 44.5 ms | 45.7 ms | median | 107 |
| <a id="cpu-party-fill-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 173 ms | 172 ms | 173 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 11.3 ms | 11.3 ms | 11.4 ms | median | 2 |
| <a id="cpu-party-mean-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 44.5 ms | 44 ms | 45.1 ms | median | 107 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 10.8 ms | 10.8 ms | 10.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 40.2 ms | 39.7 ms | 40.8 ms | median | 107 |
| <a id="cpu-party-mean-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 4.28 ms | 4.26 ms | 4.31 ms | median | 107 |
| <a id="cpu-party-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 40.5 ms | 39.9 ms | 41.1 ms | median | 107 |
| <a id="cpu-party-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 4.57 ms | 4.57 ms | 4.57 ms | median | 107 |
| <a id="gates-used-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1.01 | 1 | 1.02 | mean | 107 |
| <a id="in-bytes-attempt-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 30.6 kB | 30.5 kB | 30.7 kB | mean | 1024 |
| <a id="in-bytes-fill-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 1.12 MB | 1.12 MB | 1.12 MB | mean | 2 |
| <a id="in-bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 88.6 kB | 88.6 kB | 88.6 kB | mean | 2 |
| <a id="in-bytes-later-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 293 kB | 284 kB | 302 kB | mean | 107 |
| <a id="in-bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 268 kB | 260 kB | 277 kB | mean | 107 |
| <a id="in-bytes-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 24.8 kB | 24.1 kB | 25.5 kB | mean | 107 |
| <a id="kept-used-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 3.03 | 2.84 | 3.23 | mean | 107 |
| <a id="rounds-fill-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 130 | 130 | 130 | mean | 2 |
| <a id="rounds-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 130 | 130 | 130 | mean | 32 |
| <a id="rounds-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 17.3 | 16.9 | 17.7 | mean | 107 |
| <a id="rounds-online-p90-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 23 | 16 | 30 | p90 | 107 |
| <a id="store-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 17 kB | 17 kB | 17 kB | mean | 2 |
| <a id="store-pool-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 641 kB | 641 kB | 641 kB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 107 |
| <a id="wall-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 50.3 ms | 49.7 ms | 51 ms | median | 107 |
| <a id="wall-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 13.6 ms | 13.5 ms | 13.7 ms | median | 2 |
| <a id="wall-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 44.5 ms | 43.9 ms | 45.1 ms | median | 107 |
| <a id="wall-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 5.82 ms | 5.78 ms | 5.85 ms | median | 107 |
| <a id="wall-online-p90-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 7.6 ms | 5.38 ms | 10.7 ms | p90 | 107 |

<a id="t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 2, n = 3, f = 1, online = 3, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>attempts-used | 9.48 | 8.98 | 10 | mean | 108 |
| <a id="bands-used-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.0185 | 0.0175 | 0.0196 | mean | 108 |
| <a id="bytes-attempt-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 27.4 kB | 27.3 kB | 27.6 kB | mean | 1024 |
| <a id="bytes-fill-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 983 kB | 983 kB | 983 kB | mean | 2 |
| <a id="bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 75.3 kB | 75.3 kB | 75.3 kB | mean | 2 |
| <a id="bytes-later-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-later | 260 kB | 248 kB | 274 kB | mean | 108 |
| <a id="bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 235 kB | 224 kB | 248 kB | mean | 108 |
| <a id="bytes-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-online | 25.3 kB | 24.4 kB | 26.2 kB | mean | 108 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 266 kB | 266 kB | 266 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 867 kB | 826 kB | 912 kB | mean | 108 |
| <a id="coordinator-bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 793 kB | 755 kB | 836 kB | mean | 108 |
| <a id="coordinator-bytes-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 73.4 kB | 70.8 kB | 76.2 kB | mean | 108 |
| <a id="cpu-coordinator-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 3.39 ms | 3.3 ms | 3.47 ms | median | 108 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.89 ms | 1.88 ms | 1.9 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.33 ms | 2.27 ms | 2.4 ms | median | 108 |
| <a id="cpu-coordinator-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.05 ms | 1.04 ms | 1.07 ms | median | 108 |
| <a id="cpu-party-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party | 43.2 ms | 42.1 ms | 44.4 ms | median | 108 |
| <a id="cpu-party-fill-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 166 ms | 165 ms | 167 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 10.9 ms | 10.8 ms | 10.9 ms | median | 2 |
| <a id="cpu-party-mean-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 42.6 ms | 41.6 ms | 43.7 ms | median | 108 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 10.4 ms | 10.4 ms | 10.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 38.5 ms | 37.4 ms | 39.6 ms | median | 108 |
| <a id="cpu-party-mean-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 4.14 ms | 4.12 ms | 4.17 ms | median | 108 |
| <a id="cpu-party-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 38.9 ms | 37.8 ms | 40 ms | median | 108 |
| <a id="cpu-party-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 4.32 ms | 4.3 ms | 4.33 ms | median | 108 |
| <a id="gates-used-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 108 |
| <a id="in-bytes-attempt-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 30.5 kB | 30.3 kB | 30.6 kB | mean | 1024 |
| <a id="in-bytes-fill-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 1.12 MB | 1.12 MB | 1.12 MB | mean | 2 |
| <a id="in-bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 88.6 kB | 88.6 kB | 88.6 kB | mean | 2 |
| <a id="in-bytes-later-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 289 kB | 275 kB | 304 kB | mean | 108 |
| <a id="in-bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 265 kB | 252 kB | 279 kB | mean | 108 |
| <a id="in-bytes-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 24.5 kB | 23.6 kB | 25.4 kB | mean | 108 |
| <a id="kept-used-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>kept-used | 2.91 | 2.86 | 2.96 | mean | 108 |
| <a id="rounds-fill-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 130 | 130 | 130 | mean | 2 |
| <a id="rounds-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 130 | 130 | 130 | mean | 32 |
| <a id="rounds-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online | 17.1 | 16.8 | 17.4 | mean | 108 |
| <a id="rounds-online-p90-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 20 | 16 | 31 | p90 | 108 |
| <a id="store-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>store | 16.8 kB | 16.8 kB | 16.8 kB | mean | 2 |
| <a id="store-pool-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>store-pool | 641 kB | 641 kB | 641 kB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 108 |
| <a id="wall-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall | 47.8 ms | 46.6 ms | 48.9 ms | median | 108 |
| <a id="wall-keygen-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 12.9 ms | 12.9 ms | 12.9 ms | median | 2 |
| <a id="wall-offline-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-offline | 42.1 ms | 41 ms | 43.3 ms | median | 108 |
| <a id="wall-online-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online | 5.6 ms | 5.58 ms | 5.62 ms | median | 108 |
| <a id="wall-online-p90-t2-n3-f1-online3-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 7.08 ms | 5.11 ms | 12.8 ms | p90 | 108 |

<a id="t2-n3-f1-online3-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 2, n = 3, f = 1, online = 3, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-online3-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 349 kB | 281 kB | 724 kB | mean | 32 |
| <a id="wall-first-t2-n3-f1-online3-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 62.2 ms | 60.7 ms | 64.1 ms | median | 32 |

<a id="t2-n3-f1-online3-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 2, n = 3, f = 1, online = 3, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-online3-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-first | 329 kB | 280 kB | 696 kB | mean | 32 |
| <a id="wall-first-t2-n3-f1-online3-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-first | 59.1 ms | 58.7 ms | 60 ms | median | 32 |

<a id="t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>

## t = 2, n = 3, f = 1, online = 3, batch = 32, slots = 1, at-once = 1, ahead = yes, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>accept | 0.193 | 0.189 | 0.197 | mean | 1011 |
| <a id="attempts-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>attempts-used | 5.18 | 5.07 | 5.3 | mean | 195 |
| <a id="bands-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bands-used | 0.0103 | 0 | 0.0202 | mean | 195 |
| <a id="bytes-attempt-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-attempt | 28.4 kB | 28.3 kB | 28.4 kB | mean | 1011 |
| <a id="bytes-fill-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-fill | 1.28 MB | 1.28 MB | 1.28 MB | mean | 2 |
| <a id="bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-keygen | 75.3 kB | 75.3 kB | 75.3 kB | mean | 2 |
| <a id="bytes-later-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-later | 147 kB | 144 kB | 150 kB | mean | 195 |
| <a id="bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-offline | 129 kB | 127 kB | 132 kB | mean | 195 |
| <a id="bytes-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-online | 17.7 kB | 17.5 kB | 17.9 kB | mean | 195 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 266 kB | 266 kB | 266 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-later | 490 kB | 480 kB | 500 kB | mean | 195 |
| <a id="coordinator-bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-offline | 438 kB | 429 kB | 448 kB | mean | 195 |
| <a id="coordinator-bytes-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-online | 51.7 kB | 51.1 kB | 52.4 kB | mean | 195 |
| <a id="cpu-coordinator-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator | 2.35 ms | 2.33 ms | 2.37 ms | median | 195 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.05 ms | 2.02 ms | 2.08 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.25 ms | 1.23 ms | 1.26 ms | median | 195 |
| <a id="cpu-coordinator-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.1 ms | 1.09 ms | 1.11 ms | median | 195 |
| <a id="cpu-party-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party | 26.1 ms | 25.9 ms | 26.3 ms | median | 195 |
| <a id="cpu-party-fill-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-fill | 234 ms | 232 ms | 237 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-keygen | 11.6 ms | 11.4 ms | 11.8 ms | median | 2 |
| <a id="cpu-party-mean-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean | 25.9 ms | 25.7 ms | 26.1 ms | median | 195 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 11 ms | 10.8 ms | 11.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean-offline | 21.8 ms | 21.6 ms | 21.9 ms | median | 195 |
| <a id="cpu-party-mean-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean-online | 4.14 ms | 4.11 ms | 4.16 ms | median | 195 |
| <a id="cpu-party-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-offline | 21.9 ms | 21.8 ms | 22 ms | median | 195 |
| <a id="cpu-party-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-online | 4.36 ms | 4.33 ms | 4.39 ms | median | 195 |
| <a id="gates-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 195 |
| <a id="in-bytes-attempt-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-attempt | 31.5 kB | 31.4 kB | 31.6 kB | mean | 1011 |
| <a id="in-bytes-fill-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-fill | 1.46 MB | 1.46 MB | 1.46 MB | mean | 2 |
| <a id="in-bytes-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-keygen | 88.6 kB | 88.6 kB | 88.6 kB | mean | 2 |
| <a id="in-bytes-later-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-later | 163 kB | 160 kB | 167 kB | mean | 195 |
| <a id="in-bytes-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-offline | 146 kB | 143 kB | 149 kB | mean | 195 |
| <a id="in-bytes-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-online | 17.2 kB | 17 kB | 17.5 kB | mean | 195 |
| <a id="kept-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>kept-used | 1.56 | 1.55 | 1.58 | mean | 195 |
| <a id="rounds-fill-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-fill | 193 | 193 | 193 | mean | 2 |
| <a id="rounds-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-offline | 101 | 101 | 101 | mean | 32 |
| <a id="rounds-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-online | 33.5 | 33 | 34 | mean | 195 |
| <a id="rounds-online-p90-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-online-p90 | 60.8 | 27 | 112 | p90 | 195 |
| <a id="store-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>store | 16.8 kB | 16.8 kB | 16.8 kB | mean | 2 |
| <a id="store-pool-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>store-pool | 942 kB | 942 kB | 942 kB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 195 |
| <a id="wall-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall | 29.3 ms | 29.2 ms | 29.4 ms | median | 195 |
| <a id="wall-keygen-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-keygen | 13.8 ms | 13.6 ms | 14 ms | median | 2 |
| <a id="wall-offline-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-offline | 23.8 ms | 23.7 ms | 23.9 ms | median | 195 |
| <a id="wall-online-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-online | 5.54 ms | 5.51 ms | 5.57 ms | median | 195 |
| <a id="wall-online-p90-t2-n3-f1-online3-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-online-p90 | 8.92 ms | 4.62 ms | 14.8 ms | p90 | 195 |

<a id="t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 2, n = 4, f = 1, online = 4, batch = 32, slots = 2, at-once = 1, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>accept | 0.194 | 0.186 | 0.202 | mean | 1011 |
| <a id="attempts-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>attempts-used | 5.16 | 4.95 | 5.39 | mean | 196 |
| <a id="bands-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bands-used | 0.0153 | 0.0105 | 0.0198 | mean | 196 |
| <a id="bytes-attempt-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-attempt | 15.2 kB | 15.1 kB | 15.3 kB | mean | 1012 |
| <a id="bytes-fill-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-fill | 530 kB | 530 kB | 530 kB | mean | 2 |
| <a id="bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-keygen | 51.6 kB | 51.6 kB | 51.6 kB | mean | 2 |
| <a id="bytes-later-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-later | 78.5 kB | 75.7 kB | 81.5 kB | mean | 196 |
| <a id="bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-offline | 69.8 kB | 67.1 kB | 72.6 kB | mean | 196 |
| <a id="bytes-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-online | 8.73 kB | 8.56 kB | 8.91 kB | mean | 196 |
| <a id="coordinator-bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-keygen | 427 kB | 427 kB | 427 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-later | 649 kB | 624 kB | 675 kB | mean | 196 |
| <a id="coordinator-bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-offline | 602 kB | 578 kB | 627 kB | mean | 196 |
| <a id="coordinator-bytes-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-online | 47 kB | 45.9 kB | 48.2 kB | mean | 196 |
| <a id="cpu-coordinator-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator | 3.18 ms | 3.14 ms | 3.22 ms | median | 196 |
| <a id="cpu-coordinator-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-keygen | 3.08 ms | 3 ms | 3.16 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-offline | 2.11 ms | 2.08 ms | 2.14 ms | median | 196 |
| <a id="cpu-coordinator-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-online | 1.07 ms | 1.07 ms | 1.08 ms | median | 196 |
| <a id="cpu-party-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party | 19 ms | 18.7 ms | 19.3 ms | median | 196 |
| <a id="cpu-party-fill-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-fill | 128 ms | 126 ms | 129 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-keygen | 11.5 ms | 11.3 ms | 11.7 ms | median | 2 |
| <a id="cpu-party-mean-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean | 18.7 ms | 18.3 ms | 19 ms | median | 196 |
| <a id="cpu-party-mean-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-keygen | 10.9 ms | 10.7 ms | 11.1 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-offline | 15.9 ms | 15.6 ms | 16.2 ms | median | 196 |
| <a id="cpu-party-mean-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-online | 2.81 ms | 2.77 ms | 2.86 ms | median | 196 |
| <a id="cpu-party-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-offline | 16.3 ms | 16 ms | 16.6 ms | median | 196 |
| <a id="cpu-party-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-online | 3.09 ms | 3.03 ms | 3.14 ms | median | 196 |
| <a id="gates-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>gates-used | 1.01 | 1 | 1.01 | mean | 196 |
| <a id="in-bytes-attempt-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-attempt | 31.5 kB | 31.3 kB | 31.6 kB | mean | 1012 |
| <a id="in-bytes-fill-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-fill | 1.14 MB | 1.14 MB | 1.14 MB | mean | 2 |
| <a id="in-bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-keygen | 107 kB | 107 kB | 107 kB | mean | 2 |
| <a id="in-bytes-later-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-later | 162 kB | 156 kB | 169 kB | mean | 196 |
| <a id="in-bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-offline | 151 kB | 145 kB | 157 kB | mean | 196 |
| <a id="in-bytes-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-online | 11.7 kB | 11.5 kB | 12 kB | mean | 196 |
| <a id="kept-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>kept-used | 1.63 | 1.56 | 1.71 | mean | 196 |
| <a id="rounds-fill-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-fill | 121 | 121 | 121 | mean | 2 |
| <a id="rounds-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-offline | 121 | 121 | 121 | mean | 32 |
| <a id="rounds-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online | 21.8 | 21 | 22.6 | mean | 196 |
| <a id="rounds-online-p90-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online-p90 | 39 | 17 | 120 | p90 | 196 |
| <a id="store-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>store | 20.8 kB | 20.8 kB | 20.8 kB | mean | 2 |
| <a id="store-pool-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>store-pool | 723 kB | 723 kB | 723 kB | mean | 1 |
| <a id="verify-bytes-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>void-used | 0.0051 | 0 | 0.0105 | mean | 196 |
| <a id="wall-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall | 23.3 ms | 22.9 ms | 23.8 ms | median | 196 |
| <a id="wall-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-keygen | 14.8 ms | 14.5 ms | 15.1 ms | median | 2 |
| <a id="wall-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-offline | 19 ms | 18.7 ms | 19.4 ms | median | 196 |
| <a id="wall-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online | 4.28 ms | 4.21 ms | 4.35 ms | median | 196 |
| <a id="wall-online-p90-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online-p90 | 7.11 ms | 3.59 ms | 19.3 ms | p90 | 196 |

<a id="t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 2, n = 4, f = 1, online = 4, batch = 32, slots = 2, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>accept | 0.208 | 0.188 | 0.227 | mean | 1012 |
| <a id="attempts-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 4.82 | 4.4 | 5.31 | mean | 210 |
| <a id="bands-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.019 | 0.00877 | 0.0312 | mean | 210 |
| <a id="bytes-attempt-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 15.7 kB | 15.5 kB | 15.9 kB | mean | 1012 |
| <a id="bytes-fill-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 541 kB | 541 kB | 541 kB | mean | 2 |
| <a id="bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 57.5 kB | 57.5 kB | 57.5 kB | mean | 2 |
| <a id="bytes-later-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 75.7 kB | 70.2 kB | 82.4 kB | mean | 210 |
| <a id="bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 67.2 kB | 61.9 kB | 73.6 kB | mean | 210 |
| <a id="bytes-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 8.52 kB | 8.26 kB | 8.82 kB | mean | 210 |
| <a id="coordinator-bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 427 kB | 427 kB | 427 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 610 kB | 564 kB | 665 kB | mean | 210 |
| <a id="coordinator-bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 565 kB | 520 kB | 618 kB | mean | 210 |
| <a id="coordinator-bytes-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 45.5 kB | 43.7 kB | 47.6 kB | mean | 210 |
| <a id="cpu-coordinator-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 3.51 ms | 3.36 ms | 3.66 ms | median | 210 |
| <a id="cpu-coordinator-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 3.36 ms | 3.35 ms | 3.37 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 2.46 ms | 2.35 ms | 2.58 ms | median | 210 |
| <a id="cpu-coordinator-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.04 ms | 1 ms | 1.08 ms | median | 210 |
| <a id="cpu-party-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 18.2 ms | 17.5 ms | 18.9 ms | median | 210 |
| <a id="cpu-party-fill-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 117 ms | 116 ms | 117 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 11.5 ms | 11.5 ms | 11.6 ms | median | 2 |
| <a id="cpu-party-mean-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 17.7 ms | 17 ms | 18.4 ms | median | 210 |
| <a id="cpu-party-mean-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 10.9 ms | 10.9 ms | 10.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 15 ms | 14.4 ms | 15.6 ms | median | 210 |
| <a id="cpu-party-mean-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 2.71 ms | 2.63 ms | 2.79 ms | median | 210 |
| <a id="cpu-party-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 15.2 ms | 14.6 ms | 15.8 ms | median | 210 |
| <a id="cpu-party-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 2.98 ms | 2.9 ms | 3.07 ms | median | 210 |
| <a id="gates-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1 | 1 | 1.01 | mean | 210 |
| <a id="in-bytes-attempt-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 31.7 kB | 31.4 kB | 32 kB | mean | 1012 |
| <a id="in-bytes-fill-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 1.14 MB | 1.14 MB | 1.14 MB | mean | 2 |
| <a id="in-bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 107 kB | 107 kB | 107 kB | mean | 2 |
| <a id="in-bytes-later-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 153 kB | 141 kB | 167 kB | mean | 210 |
| <a id="in-bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 141 kB | 130 kB | 155 kB | mean | 210 |
| <a id="in-bytes-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 11.4 kB | 10.9 kB | 11.9 kB | mean | 210 |
| <a id="kept-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 1.58 | 1.51 | 1.67 | mean | 210 |
| <a id="rounds-fill-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 121 | 121 | 121 | mean | 2 |
| <a id="rounds-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 121 | 121 | 121 | mean | 32 |
| <a id="rounds-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 20.7 | 19.3 | 22.3 | mean | 210 |
| <a id="rounds-online-p90-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 37 | 16 | 117 | p90 | 210 |
| <a id="store-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 20.8 kB | 20.8 kB | 20.8 kB | mean | 2 |
| <a id="store-pool-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 723 kB | 723 kB | 723 kB | mean | 1 |
| <a id="verify-bytes-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 210 |
| <a id="wall-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 22.2 ms | 21.3 ms | 23 ms | median | 210 |
| <a id="wall-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 15.1 ms | 15 ms | 15.1 ms | median | 2 |
| <a id="wall-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 18.1 ms | 17.4 ms | 18.8 ms | median | 210 |
| <a id="wall-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 4.1 ms | 3.98 ms | 4.23 ms | median | 210 |
| <a id="wall-online-p90-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 6.69 ms | 3.22 ms | 19 ms | p90 | 210 |

<a id="t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 2, n = 4, f = 1, online = 4, batch = 32, slots = 2, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>accept | 0.206 | 0.204 | 0.209 | mean | 1023 |
| <a id="attempts-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>attempts-used | 4.85 | 4.79 | 4.92 | mean | 211 |
| <a id="bands-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.00948 | 0.00935 | 0.00962 | mean | 211 |
| <a id="bytes-attempt-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 15.2 kB | 15.2 kB | 15.3 kB | mean | 1024 |
| <a id="bytes-fill-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 530 kB | 530 kB | 530 kB | mean | 2 |
| <a id="bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 51.3 kB | 51.3 kB | 51.3 kB | mean | 2 |
| <a id="bytes-later-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-later | 73.9 kB | 73.1 kB | 74.8 kB | mean | 211 |
| <a id="bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 66.1 kB | 65.3 kB | 66.9 kB | mean | 211 |
| <a id="bytes-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-online | 7.93 kB | 7.88 kB | 7.98 kB | mean | 211 |
| <a id="coordinator-bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 426 kB | 426 kB | 426 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 615 kB | 608 kB | 623 kB | mean | 211 |
| <a id="coordinator-bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 569 kB | 562 kB | 577 kB | mean | 211 |
| <a id="coordinator-bytes-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 45.8 kB | 45.5 kB | 46.2 kB | mean | 211 |
| <a id="cpu-coordinator-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 2.79 ms | 2.77 ms | 2.81 ms | median | 211 |
| <a id="cpu-coordinator-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.67 ms | 2.67 ms | 2.67 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.84 ms | 1.83 ms | 1.85 ms | median | 211 |
| <a id="cpu-coordinator-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 952 µs | 947 µs | 957 µs | median | 211 |
| <a id="cpu-party-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party | 17.7 ms | 17.6 ms | 17.8 ms | median | 211 |
| <a id="cpu-party-fill-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 116 ms | 116 ms | 117 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 10.7 ms | 10.7 ms | 10.7 ms | median | 2 |
| <a id="cpu-party-mean-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 17.3 ms | 17.1 ms | 17.4 ms | median | 211 |
| <a id="cpu-party-mean-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 9.99 ms | 9.99 ms | 9.99 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 14.7 ms | 14.6 ms | 14.8 ms | median | 211 |
| <a id="cpu-party-mean-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 2.61 ms | 2.6 ms | 2.62 ms | median | 211 |
| <a id="cpu-party-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 14.8 ms | 14.7 ms | 14.9 ms | median | 211 |
| <a id="cpu-party-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 2.89 ms | 2.88 ms | 2.91 ms | median | 211 |
| <a id="gates-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1.01 | mean | 211 |
| <a id="in-bytes-attempt-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 31.7 kB | 31.7 kB | 31.8 kB | mean | 1024 |
| <a id="in-bytes-fill-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 1.14 MB | 1.14 MB | 1.14 MB | mean | 2 |
| <a id="in-bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 107 kB | 107 kB | 107 kB | mean | 2 |
| <a id="in-bytes-later-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 154 kB | 152 kB | 156 kB | mean | 211 |
| <a id="in-bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 143 kB | 141 kB | 144 kB | mean | 211 |
| <a id="in-bytes-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 11.5 kB | 11.4 kB | 11.6 kB | mean | 211 |
| <a id="kept-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>kept-used | 1.61 | 1.6 | 1.62 | mean | 211 |
| <a id="rounds-fill-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 121 | 121 | 121 | mean | 2 |
| <a id="rounds-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 121 | 121 | 121 | mean | 32 |
| <a id="rounds-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online | 21.8 | 21.6 | 22 | mean | 211 |
| <a id="rounds-online-p90-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 39 | 18 | 66 | p90 | 211 |
| <a id="store-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>store | 20.5 kB | 20.5 kB | 20.5 kB | mean | 2 |
| <a id="store-pool-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>store-pool | 723 kB | 723 kB | 723 kB | mean | 1 |
| <a id="verify-bytes-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>void-used | 0.00474 | 0 | 0.00962 | mean | 211 |
| <a id="wall-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>wall | 21 ms | 20.8 ms | 21.2 ms | median | 211 |
| <a id="wall-keygen-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 13.5 ms | 13.5 ms | 13.5 ms | median | 2 |
| <a id="wall-offline-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-offline | 17.1 ms | 17 ms | 17.3 ms | median | 211 |
| <a id="wall-online-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online | 3.9 ms | 3.88 ms | 3.92 ms | median | 211 |
| <a id="wall-online-p90-t2-n4-f1-online4-batch32-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 6.48 ms | 3.48 ms | 10.4 ms | p90 | 211 |

<a id="t2-n4-f1-online4-batch8-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 2, n = 4, f = 1, online = 4, batch = 8, slots = 2, at-once = 1, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n4-f1-online4-batch8-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-first | 167 kB | 146 kB | 269 kB | mean | 24 |
| <a id="wall-first-t2-n4-f1-online4-batch8-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-first | 57.2 ms | 55.4 ms | 58.8 ms | median | 24 |

<a id="t2-n4-f1-online4-batch8-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 2, n = 4, f = 1, online = 4, batch = 8, slots = 2, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n4-f1-online4-batch8-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 170 kB | 157 kB | 419 kB | mean | 24 |
| <a id="wall-first-t2-n4-f1-online4-batch8-slots2-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 57.9 ms | 57 ms | 59.5 ms | median | 24 |

<a id="t2-n4-f1-online4-batch8-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 2, n = 4, f = 1, online = 4, batch = 8, slots = 2, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n4-f1-online4-batch8-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-first | 172 kB | 146 kB | 495 kB | mean | 24 |
| <a id="wall-first-t2-n4-f1-online4-batch8-slots2-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-first | 54.7 ms | 53.8 ms | 56.2 ms | median | 24 |

<a id="t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 2, n = 4, f = 1, online = 4, batch = 32, slots = 2, at-once = 8, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>attempts-used | 9.39 | 9.14 | 9.66 | mean | 109 |
| <a id="bands-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bands-used | 0.00917 | 0 | 0.0179 | mean | 109 |
| <a id="bytes-attempt-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-attempt | 14.7 kB | 14.6 kB | 14.8 kB | mean | 1024 |
| <a id="bytes-fill-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-fill | 530 kB | 530 kB | 530 kB | mean | 2 |
| <a id="bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-keygen | 51.6 kB | 51.6 kB | 51.6 kB | mean | 2 |
| <a id="bytes-later-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-later | 138 kB | 135 kB | 141 kB | mean | 109 |
| <a id="bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-offline | 126 kB | 124 kB | 129 kB | mean | 109 |
| <a id="bytes-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-online | 11.5 kB | 11.5 kB | 11.6 kB | mean | 109 |
| <a id="coordinator-bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-keygen | 427 kB | 427 kB | 427 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-later | 1.16 MB | 1.14 MB | 1.19 MB | mean | 109 |
| <a id="coordinator-bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-offline | 1.09 MB | 1.07 MB | 1.11 MB | mean | 109 |
| <a id="coordinator-bytes-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-online | 70.2 kB | 69.8 kB | 70.5 kB | mean | 109 |
| <a id="cpu-coordinator-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator | 4.92 ms | 4.88 ms | 4.96 ms | median | 109 |
| <a id="cpu-coordinator-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-keygen | 2.97 ms | 2.94 ms | 3 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-offline | 3.77 ms | 3.74 ms | 3.81 ms | median | 109 |
| <a id="cpu-coordinator-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-online | 1.15 ms | 1.14 ms | 1.15 ms | median | 109 |
| <a id="cpu-party-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party | 32.6 ms | 32.4 ms | 32.8 ms | median | 109 |
| <a id="cpu-party-fill-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-fill | 126 ms | 126 ms | 126 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-keygen | 10.8 ms | 10.8 ms | 10.8 ms | median | 2 |
| <a id="cpu-party-mean-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean | 32 ms | 31.7 ms | 32.2 ms | median | 109 |
| <a id="cpu-party-mean-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-keygen | 10.3 ms | 10.3 ms | 10.3 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-offline | 28.6 ms | 28.3 ms | 28.9 ms | median | 109 |
| <a id="cpu-party-mean-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-online | 3.35 ms | 3.35 ms | 3.35 ms | median | 109 |
| <a id="cpu-party-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-offline | 29.4 ms | 29.2 ms | 29.6 ms | median | 109 |
| <a id="cpu-party-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-online | 3.57 ms | 3.57 ms | 3.57 ms | median | 109 |
| <a id="gates-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>gates-used | 1 | 1 | 1 | mean | 109 |
| <a id="in-bytes-attempt-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-attempt | 30.9 kB | 30.7 kB | 31.1 kB | mean | 1024 |
| <a id="in-bytes-fill-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-fill | 1.14 MB | 1.14 MB | 1.14 MB | mean | 2 |
| <a id="in-bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-keygen | 107 kB | 107 kB | 107 kB | mean | 2 |
| <a id="in-bytes-later-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-later | 290 kB | 285 kB | 297 kB | mean | 109 |
| <a id="in-bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-offline | 273 kB | 267 kB | 279 kB | mean | 109 |
| <a id="in-bytes-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-online | 17.5 kB | 17.5 kB | 17.6 kB | mean | 109 |
| <a id="kept-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>kept-used | 3.28 | 3.21 | 3.34 | mean | 109 |
| <a id="rounds-fill-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-fill | 121 | 121 | 121 | mean | 2 |
| <a id="rounds-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-offline | 121 | 121 | 121 | mean | 32 |
| <a id="rounds-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online | 9.82 | 9.68 | 9.96 | mean | 109 |
| <a id="rounds-online-p90-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online-p90 | 12.4 | 9 | 29 | p90 | 109 |
| <a id="store-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>store | 20.8 kB | 20.8 kB | 20.8 kB | mean | 2 |
| <a id="store-pool-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>store-pool | 723 kB | 723 kB | 723 kB | mean | 1 |
| <a id="verify-bytes-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>void-used | 0 | 0 | 0 | mean | 109 |
| <a id="wall-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall | 39.1 ms | 38.8 ms | 39.4 ms | median | 109 |
| <a id="wall-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-keygen | 13.9 ms | 13.9 ms | 14 ms | median | 2 |
| <a id="wall-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-offline | 34.3 ms | 34 ms | 34.6 ms | median | 109 |
| <a id="wall-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online | 4.83 ms | 4.82 ms | 4.85 ms | median | 109 |
| <a id="wall-online-p90-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online-p90 | 6.54 ms | 4.45 ms | 15.3 ms | p90 | 109 |

<a id="t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 2, n = 4, f = 1, online = 4, batch = 32, slots = 2, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 10 | 9.85 | 10.2 | mean | 102 |
| <a id="bands-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.0196 | 0.0192 | 0.02 | mean | 102 |
| <a id="bytes-attempt-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 14.7 kB | 14.7 kB | 14.8 kB | mean | 1024 |
| <a id="bytes-fill-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 541 kB | 541 kB | 541 kB | mean | 2 |
| <a id="bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 57.5 kB | 57.5 kB | 57.5 kB | mean | 2 |
| <a id="bytes-later-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 148 kB | 145 kB | 151 kB | mean | 102 |
| <a id="bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 136 kB | 134 kB | 139 kB | mean | 102 |
| <a id="bytes-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 11.6 kB | 11.5 kB | 11.7 kB | mean | 102 |
| <a id="coordinator-bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 427 kB | 427 kB | 427 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 1.22 MB | 1.2 MB | 1.24 MB | mean | 102 |
| <a id="coordinator-bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 1.15 MB | 1.13 MB | 1.17 MB | mean | 102 |
| <a id="coordinator-bytes-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 70.3 kB | 69.8 kB | 70.8 kB | mean | 102 |
| <a id="cpu-coordinator-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 6.11 ms | 6.08 ms | 6.15 ms | median | 102 |
| <a id="cpu-coordinator-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 3.35 ms | 3.35 ms | 3.35 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 4.99 ms | 4.95 ms | 5.02 ms | median | 102 |
| <a id="cpu-coordinator-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.13 ms | 1.13 ms | 1.13 ms | median | 102 |
| <a id="cpu-party-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 33.7 ms | 33.4 ms | 34 ms | median | 102 |
| <a id="cpu-party-fill-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 116 ms | 116 ms | 116 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 11.4 ms | 11.4 ms | 11.5 ms | median | 2 |
| <a id="cpu-party-mean-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 33.3 ms | 33 ms | 33.6 ms | median | 102 |
| <a id="cpu-party-mean-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 10.8 ms | 10.8 ms | 10.8 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 30 ms | 29.7 ms | 30.2 ms | median | 102 |
| <a id="cpu-party-mean-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 3.35 ms | 3.33 ms | 3.36 ms | median | 102 |
| <a id="cpu-party-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 30.2 ms | 29.9 ms | 30.4 ms | median | 102 |
| <a id="cpu-party-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 3.59 ms | 3.57 ms | 3.6 ms | median | 102 |
| <a id="gates-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1 | 1 | 1 | mean | 102 |
| <a id="in-bytes-attempt-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 30.4 kB | 30.3 kB | 30.4 kB | mean | 1024 |
| <a id="in-bytes-fill-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 1.14 MB | 1.14 MB | 1.14 MB | mean | 2 |
| <a id="in-bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 107 kB | 107 kB | 107 kB | mean | 2 |
| <a id="in-bytes-later-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 305 kB | 299 kB | 310 kB | mean | 102 |
| <a id="in-bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 287 kB | 282 kB | 293 kB | mean | 102 |
| <a id="in-bytes-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 17.6 kB | 17.4 kB | 17.7 kB | mean | 102 |
| <a id="kept-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 3.01 | 2.98 | 3.04 | mean | 102 |
| <a id="rounds-fill-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 121 | 121 | 121 | mean | 2 |
| <a id="rounds-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 121 | 121 | 121 | mean | 32 |
| <a id="rounds-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 10.2 | 10 | 10.3 | mean | 102 |
| <a id="rounds-online-p90-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 14 | 9 | 22 | p90 | 102 |
| <a id="store-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 20.8 kB | 20.8 kB | 20.8 kB | mean | 2 |
| <a id="store-pool-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 723 kB | 723 kB | 723 kB | mean | 1 |
| <a id="verify-bytes-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0.0098 | 0 | 0.02 | mean | 102 |
| <a id="wall-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 40.8 ms | 40.4 ms | 41.1 ms | median | 102 |
| <a id="wall-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 14.9 ms | 14.9 ms | 15 ms | median | 2 |
| <a id="wall-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 36 ms | 35.6 ms | 36.3 ms | median | 102 |
| <a id="wall-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 4.79 ms | 4.77 ms | 4.81 ms | median | 102 |
| <a id="wall-online-p90-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 6.81 ms | 4.33 ms | 10.9 ms | p90 | 102 |

<a id="t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 2, n = 4, f = 1, online = 4, batch = 32, slots = 2, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>attempts-used | 9.57 | 8.98 | 10.2 | mean | 107 |
| <a id="bands-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.0374 | 0.0351 | 0.04 | mean | 107 |
| <a id="bytes-attempt-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 14.4 kB | 14.4 kB | 14.5 kB | mean | 1024 |
| <a id="bytes-fill-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 530 kB | 530 kB | 530 kB | mean | 2 |
| <a id="bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 51.3 kB | 51.3 kB | 51.3 kB | mean | 2 |
| <a id="bytes-later-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-later | 138 kB | 130 kB | 147 kB | mean | 107 |
| <a id="bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 127 kB | 120 kB | 136 kB | mean | 107 |
| <a id="bytes-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-online | 11.1 kB | 10.7 kB | 11.5 kB | mean | 107 |
| <a id="coordinator-bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 426 kB | 426 kB | 426 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.17 MB | 1.1 MB | 1.25 MB | mean | 107 |
| <a id="coordinator-bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.1 MB | 1.03 MB | 1.18 MB | mean | 107 |
| <a id="coordinator-bytes-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 69.2 kB | 66.5 kB | 72.2 kB | mean | 107 |
| <a id="cpu-coordinator-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 4.56 ms | 4.43 ms | 4.68 ms | median | 107 |
| <a id="cpu-coordinator-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.66 ms | 2.66 ms | 2.67 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.55 ms | 3.44 ms | 3.66 ms | median | 107 |
| <a id="cpu-coordinator-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1 ms | 989 µs | 1.02 ms | median | 107 |
| <a id="cpu-party-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party | 31.6 ms | 30.6 ms | 32.5 ms | median | 107 |
| <a id="cpu-party-fill-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 114 ms | 114 ms | 114 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 10.5 ms | 10.5 ms | 10.5 ms | median | 2 |
| <a id="cpu-party-mean-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 31.3 ms | 30.3 ms | 32.2 ms | median | 107 |
| <a id="cpu-party-mean-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 9.86 ms | 9.85 ms | 9.86 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 28.1 ms | 27.2 ms | 29 ms | median | 107 |
| <a id="cpu-party-mean-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 3.2 ms | 3.12 ms | 3.27 ms | median | 107 |
| <a id="cpu-party-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 28.2 ms | 27.4 ms | 29.1 ms | median | 107 |
| <a id="cpu-party-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 3.43 ms | 3.35 ms | 3.51 ms | median | 107 |
| <a id="gates-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>gates-used | 1.01 | 1 | 1.02 | mean | 107 |
| <a id="in-bytes-attempt-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 30.6 kB | 30.5 kB | 30.6 kB | mean | 1024 |
| <a id="in-bytes-fill-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 1.14 MB | 1.14 MB | 1.14 MB | mean | 2 |
| <a id="in-bytes-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 107 kB | 107 kB | 107 kB | mean | 2 |
| <a id="in-bytes-later-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 292 kB | 275 kB | 312 kB | mean | 107 |
| <a id="in-bytes-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 275 kB | 259 kB | 294 kB | mean | 107 |
| <a id="in-bytes-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 17.3 kB | 16.6 kB | 18.1 kB | mean | 107 |
| <a id="kept-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>kept-used | 3.03 | 2.82 | 3.26 | mean | 107 |
| <a id="rounds-fill-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 121 | 121 | 121 | mean | 2 |
| <a id="rounds-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 121 | 121 | 121 | mean | 32 |
| <a id="rounds-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online | 11 | 10.7 | 11.3 | mean | 107 |
| <a id="rounds-online-p90-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 15 | 10 | 20 | p90 | 107 |
| <a id="store-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>store | 20.5 kB | 20.5 kB | 20.5 kB | mean | 2 |
| <a id="store-pool-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>store-pool | 723 kB | 723 kB | 723 kB | mean | 1 |
| <a id="verify-bytes-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 107 |
| <a id="wall-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>wall | 37.2 ms | 36 ms | 38.3 ms | median | 107 |
| <a id="wall-keygen-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 13.3 ms | 13.3 ms | 13.3 ms | median | 2 |
| <a id="wall-offline-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-offline | 32.6 ms | 31.6 ms | 33.7 ms | median | 107 |
| <a id="wall-online-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online | 4.5 ms | 4.41 ms | 4.6 ms | median | 107 |
| <a id="wall-online-p90-t2-n4-f1-online4-batch32-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 5.85 ms | 4.1 ms | 9.2 ms | p90 | 107 |

<a id="t2-n4-f1-online4-batch8-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 2, n = 4, f = 1, online = 4, batch = 8, slots = 2, at-once = 8, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n4-f1-online4-batch8-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-first | 169 kB | 149 kB | 268 kB | mean | 24 |
| <a id="wall-first-t2-n4-f1-online4-batch8-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-first | 56.2 ms | 55.4 ms | 59.9 ms | median | 24 |

<a id="t2-n4-f1-online4-batch8-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 2, n = 4, f = 1, online = 4, batch = 8, slots = 2, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n4-f1-online4-batch8-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 172 kB | 160 kB | 418 kB | mean | 24 |
| <a id="wall-first-t2-n4-f1-online4-batch8-slots2-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 57.8 ms | 57.6 ms | 58.3 ms | median | 24 |

<a id="t2-n4-f1-online4-batch8-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 2, n = 4, f = 1, online = 4, batch = 8, slots = 2, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n4-f1-online4-batch8-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-first | 174 kB | 149 kB | 501 kB | mean | 24 |
| <a id="wall-first-t2-n4-f1-online4-batch8-slots2-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-first | 54.3 ms | 54 ms | 54.7 ms | median | 24 |

<a id="t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 3, n = 5, f = 2, online = 5, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>accept | 0.186 | 0.186 | 0.186 | mean | 1022 |
| <a id="attempts-used-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 5.38 | 5.38 | 5.39 | mean | 190 |
| <a id="bands-used-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.0526 | 0.0421 | 0.0632 | mean | 190 |
| <a id="bytes-attempt-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 37 kB | 36.9 kB | 37 kB | mean | 1023 |
| <a id="bytes-fill-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 1.32 MB | 1.32 MB | 1.33 MB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 85.1 kB | 85.1 kB | 85.1 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 199 kB | 199 kB | 199 kB | mean | 190 |
| <a id="bytes-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 181 kB | 181 kB | 181 kB | mean | 190 |
| <a id="bytes-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 17.8 kB | 17.8 kB | 17.9 kB | mean | 190 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 595 kB | 595 kB | 595 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 1.27 MB | 1.27 MB | 1.27 MB | mean | 190 |
| <a id="coordinator-bytes-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 1.18 MB | 1.18 MB | 1.18 MB | mean | 190 |
| <a id="coordinator-bytes-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 88.6 kB | 88.4 kB | 88.8 kB | mean | 190 |
| <a id="cpu-coordinator-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 3.78 ms | 3.78 ms | 3.79 ms | median | 190 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 2.93 ms | 2.9 ms | 2.95 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 2.35 ms | 2.35 ms | 2.35 ms | median | 190 |
| <a id="cpu-coordinator-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.43 ms | 1.42 ms | 1.43 ms | median | 190 |
| <a id="cpu-party-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 39.2 ms | 39.1 ms | 39.3 ms | median | 190 |
| <a id="cpu-party-fill-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 265 ms | 265 ms | 265 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 15.1 ms | 15.1 ms | 15.1 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 38.9 ms | 38.9 ms | 39 ms | median | 190 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 14.5 ms | 14.5 ms | 14.6 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 34.3 ms | 34.3 ms | 34.4 ms | median | 190 |
| <a id="cpu-party-mean-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 4.56 ms | 4.56 ms | 4.57 ms | median | 190 |
| <a id="cpu-party-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 34.7 ms | 34.6 ms | 34.8 ms | median | 190 |
| <a id="cpu-party-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 4.93 ms | 4.93 ms | 4.93 ms | median | 190 |
| <a id="gates-used-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1.01 | 1 | 1.01 | mean | 190 |
| <a id="in-bytes-attempt-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 47.2 kB | 47.2 kB | 47.3 kB | mean | 1023 |
| <a id="in-bytes-fill-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 1.73 MB | 1.73 MB | 1.73 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 119 kB | 119 kB | 119 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 254 kB | 254 kB | 254 kB | mean | 190 |
| <a id="in-bytes-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 237 kB | 237 kB | 237 kB | mean | 190 |
| <a id="in-bytes-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 17.7 kB | 17.7 kB | 17.8 kB | mean | 190 |
| <a id="kept-used-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 1.68 | 1.67 | 1.69 | mean | 190 |
| <a id="rounds-fill-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 133 | 133 | 133 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 133 | 133 | 133 | mean | 32 |
| <a id="rounds-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 34.7 | 34.6 | 34.8 | mean | 190 |
| <a id="rounds-online-p90-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 58 | 30 | 135 | p90 | 190 |
| <a id="store-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 17.3 kB | 17.3 kB | 17.3 kB | mean | 2 |
| <a id="store-pool-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 841 kB | 841 kB | 841 kB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0.00526 | 0 | 0.0105 | mean | 190 |
| <a id="wall-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 45.6 ms | 45.5 ms | 45.6 ms | median | 190 |
| <a id="wall-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 18.6 ms | 18.5 ms | 18.7 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 38.8 ms | 38.7 ms | 38.8 ms | median | 190 |
| <a id="wall-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 6.8 ms | 6.75 ms | 6.84 ms | median | 190 |
| <a id="wall-online-p90-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 10.9 ms | 5.75 ms | 24.8 ms | p90 | 190 |

<a id="t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, online = 5, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>accept | 0.218 | 0.211 | 0.224 | mean | 997 |
| <a id="attempts-used-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>attempts-used | 4.59 | 4.46 | 4.73 | mean | 217 |
| <a id="bands-used-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.0415 | 0.0286 | 0.0536 | mean | 217 |
| <a id="bytes-attempt-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 37.5 kB | 37.4 kB | 37.6 kB | mean | 997 |
| <a id="bytes-fill-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 1.32 MB | 1.32 MB | 1.32 MB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 84.2 kB | 84.2 kB | 84.2 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-later | 172 kB | 168 kB | 177 kB | mean | 217 |
| <a id="bytes-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 156 kB | 152 kB | 160 kB | mean | 217 |
| <a id="bytes-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-online | 16.4 kB | 16.1 kB | 16.6 kB | mean | 217 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 594 kB | 594 kB | 594 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.1 MB | 1.07 MB | 1.13 MB | mean | 217 |
| <a id="coordinator-bytes-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.02 MB | 993 kB | 1.05 MB | mean | 217 |
| <a id="coordinator-bytes-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 81 kB | 79.7 kB | 82.3 kB | mean | 217 |
| <a id="cpu-coordinator-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 2.88 ms | 2.87 ms | 2.88 ms | median | 217 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.53 ms | 2.53 ms | 2.53 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.71 ms | 1.71 ms | 1.72 ms | median | 217 |
| <a id="cpu-coordinator-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.17 ms | 1.16 ms | 1.18 ms | median | 217 |
| <a id="cpu-party-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party | 33.1 ms | 32.7 ms | 33.5 ms | median | 217 |
| <a id="cpu-party-fill-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 266 ms | 265 ms | 268 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 14.6 ms | 14.4 ms | 14.8 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 32.8 ms | 32.4 ms | 33.2 ms | median | 217 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 14 ms | 13.9 ms | 14 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 28.8 ms | 28.4 ms | 29.1 ms | median | 217 |
| <a id="cpu-party-mean-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 4.05 ms | 4.02 ms | 4.08 ms | median | 217 |
| <a id="cpu-party-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 28.9 ms | 28.6 ms | 29.3 ms | median | 217 |
| <a id="cpu-party-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 4.31 ms | 4.29 ms | 4.34 ms | median | 217 |
| <a id="gates-used-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 217 |
| <a id="in-bytes-attempt-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 48 kB | 47.8 kB | 48.1 kB | mean | 997 |
| <a id="in-bytes-fill-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 1.73 MB | 1.73 MB | 1.73 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 119 kB | 119 kB | 119 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 220 kB | 215 kB | 226 kB | mean | 217 |
| <a id="in-bytes-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 204 kB | 199 kB | 210 kB | mean | 217 |
| <a id="in-bytes-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 16.2 kB | 15.9 kB | 16.5 kB | mean | 217 |
| <a id="kept-used-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>kept-used | 1.54 | 1.52 | 1.57 | mean | 217 |
| <a id="rounds-fill-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 133 | 133 | 133 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 133 | 133 | 133 | mean | 32 |
| <a id="rounds-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online | 31.1 | 30.5 | 31.7 | mean | 217 |
| <a id="rounds-online-p90-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 46.4 | 27 | 160 | p90 | 217 |
| <a id="store-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>store | 17 kB | 17 kB | 17 kB | mean | 2 |
| <a id="store-pool-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>store-pool | 841 kB | 841 kB | 841 kB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 217 |
| <a id="wall-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall | 37.6 ms | 37.2 ms | 37.9 ms | median | 217 |
| <a id="wall-keygen-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 17.5 ms | 17.5 ms | 17.6 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-offline | 31.8 ms | 31.5 ms | 32.1 ms | median | 217 |
| <a id="wall-online-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online | 5.71 ms | 5.67 ms | 5.76 ms | median | 217 |
| <a id="wall-online-p90-t3-n5-f2-online5-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 8.87 ms | 5.04 ms | 24.4 ms | p90 | 217 |

<a id="t3-n5-f2-online5-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 3, n = 5, f = 2, online = 5, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-online5-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 410 kB | 360 kB | 914 kB | mean | 18 |
| <a id="wall-first-t3-n5-f2-online5-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 90.8 ms | 88.8 ms | 97.2 ms | median | 18 |

<a id="t3-n5-f2-online5-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, online = 5, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-online5-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-first | 393 kB | 358 kB | 644 kB | mean | 18 |
| <a id="wall-first-t3-n5-f2-online5-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-first | 87.1 ms | 86 ms | 89.1 ms | median | 18 |

<a id="t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 3, n = 5, f = 2, online = 5, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 9.66 | 9.31 | 10 | mean | 106 |
| <a id="bands-used-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.0189 | 0 | 0.0392 | mean | 106 |
| <a id="bytes-attempt-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 36 kB | 35.9 kB | 36.1 kB | mean | 1024 |
| <a id="bytes-fill-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 1.32 MB | 1.32 MB | 1.33 MB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 85.1 kB | 85.1 kB | 85.1 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 348 kB | 336 kB | 360 kB | mean | 106 |
| <a id="bytes-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 322 kB | 311 kB | 335 kB | mean | 106 |
| <a id="bytes-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 25.2 kB | 24.6 kB | 25.9 kB | mean | 106 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 595 kB | 595 kB | 595 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 2.22 MB | 2.14 MB | 2.3 MB | mean | 106 |
| <a id="coordinator-bytes-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 2.1 MB | 2.02 MB | 2.18 MB | mean | 106 |
| <a id="coordinator-bytes-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 124 kB | 121 kB | 127 kB | mean | 106 |
| <a id="cpu-coordinator-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 5.49 ms | 5.41 ms | 5.58 ms | median | 106 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 3.03 ms | 2.99 ms | 3.08 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 4.15 ms | 4.08 ms | 4.23 ms | median | 106 |
| <a id="cpu-coordinator-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.34 ms | 1.33 ms | 1.35 ms | median | 106 |
| <a id="cpu-party-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 65.5 ms | 64.5 ms | 66.5 ms | median | 106 |
| <a id="cpu-party-fill-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 265 ms | 264 ms | 265 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 15.8 ms | 15.5 ms | 16.1 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 65.1 ms | 64.2 ms | 66 ms | median | 106 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 14.9 ms | 14.7 ms | 15.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 60.4 ms | 59.5 ms | 61.4 ms | median | 106 |
| <a id="cpu-party-mean-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 4.65 ms | 4.65 ms | 4.66 ms | median | 106 |
| <a id="cpu-party-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 60.8 ms | 59.8 ms | 61.8 ms | median | 106 |
| <a id="cpu-party-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 5.01 ms | 4.98 ms | 5.04 ms | median | 106 |
| <a id="gates-used-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1 | 1 | 1 | mean | 106 |
| <a id="in-bytes-attempt-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 46 kB | 45.9 kB | 46.1 kB | mean | 1024 |
| <a id="in-bytes-fill-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 1.73 MB | 1.73 MB | 1.73 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 119 kB | 119 kB | 119 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 445 kB | 429 kB | 461 kB | mean | 106 |
| <a id="in-bytes-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 420 kB | 405 kB | 436 kB | mean | 106 |
| <a id="in-bytes-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 24.8 kB | 24.2 kB | 25.5 kB | mean | 106 |
| <a id="kept-used-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 2.94 | 2.87 | 3.02 | mean | 106 |
| <a id="rounds-fill-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 133 | 133 | 133 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 133 | 133 | 133 | mean | 32 |
| <a id="rounds-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 17.3 | 17 | 17.7 | mean | 106 |
| <a id="rounds-online-p90-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 23 | 16 | 30 | p90 | 106 |
| <a id="store-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 17.3 kB | 17.3 kB | 17.3 kB | mean | 2 |
| <a id="store-pool-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 841 kB | 841 kB | 841 kB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 106 |
| <a id="wall-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 74.8 ms | 73.8 ms | 75.7 ms | median | 106 |
| <a id="wall-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 19.9 ms | 19.3 ms | 20.4 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 67.7 ms | 66.7 ms | 68.7 ms | median | 106 |
| <a id="wall-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 7.07 ms | 7.02 ms | 7.12 ms | median | 106 |
| <a id="wall-online-p90-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 10.6 ms | 5.96 ms | 20.9 ms | p90 | 106 |

<a id="t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, online = 5, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>attempts-used | 9.14 | 9.14 | 9.14 | mean | 112 |
| <a id="bands-used-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.0268 | 0.0179 | 0.0357 | mean | 112 |
| <a id="bytes-attempt-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 36.1 kB | 36.1 kB | 36.1 kB | mean | 1024 |
| <a id="bytes-fill-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 1.32 MB | 1.32 MB | 1.32 MB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 84.2 kB | 84.2 kB | 84.2 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-later | 330 kB | 330 kB | 330 kB | mean | 112 |
| <a id="bytes-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 307 kB | 307 kB | 308 kB | mean | 112 |
| <a id="bytes-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-online | 24.4 kB | 24.4 kB | 24.4 kB | mean | 112 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 594 kB | 594 kB | 594 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.12 MB | 2.12 MB | 2.12 MB | mean | 112 |
| <a id="coordinator-bytes-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2 MB | 2 MB | 2 MB | mean | 112 |
| <a id="coordinator-bytes-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 120 kB | 120 kB | 120 kB | mean | 112 |
| <a id="cpu-coordinator-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 4.42 ms | 4.41 ms | 4.42 ms | median | 112 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.52 ms | 2.5 ms | 2.55 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.21 ms | 3.21 ms | 3.22 ms | median | 112 |
| <a id="cpu-coordinator-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.21 ms | 1.21 ms | 1.21 ms | median | 112 |
| <a id="cpu-party-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party | 61.1 ms | 61 ms | 61.1 ms | median | 112 |
| <a id="cpu-party-fill-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 263 ms | 263 ms | 264 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 14.5 ms | 14.5 ms | 14.5 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 60.2 ms | 60.2 ms | 60.2 ms | median | 112 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 13.8 ms | 13.8 ms | 13.8 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 56 ms | 56 ms | 56 ms | median | 112 |
| <a id="cpu-party-mean-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 4.25 ms | 4.25 ms | 4.26 ms | median | 112 |
| <a id="cpu-party-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 56.5 ms | 56.5 ms | 56.6 ms | median | 112 |
| <a id="cpu-party-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 4.54 ms | 4.54 ms | 4.54 ms | median | 112 |
| <a id="gates-used-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 112 |
| <a id="in-bytes-attempt-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 46.4 kB | 46.4 kB | 46.5 kB | mean | 1024 |
| <a id="in-bytes-fill-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 1.73 MB | 1.73 MB | 1.73 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 119 kB | 119 kB | 119 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 425 kB | 424 kB | 425 kB | mean | 112 |
| <a id="in-bytes-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 401 kB | 400 kB | 401 kB | mean | 112 |
| <a id="in-bytes-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 24 kB | 23.9 kB | 24 kB | mean | 112 |
| <a id="kept-used-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>kept-used | 2.96 | 2.93 | 2.98 | mean | 112 |
| <a id="rounds-fill-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 133 | 133 | 133 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 79 | 79 | 79 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 133 | 133 | 133 | mean | 32 |
| <a id="rounds-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online | 16.9 | 16.8 | 17 | mean | 112 |
| <a id="rounds-online-p90-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 20 | 16 | 30 | p90 | 112 |
| <a id="store-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>store | 17 kB | 17 kB | 17 kB | mean | 2 |
| <a id="store-pool-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>store-pool | 841 kB | 841 kB | 841 kB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 112 |
| <a id="wall-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall | 67.3 ms | 67.2 ms | 67.3 ms | median | 112 |
| <a id="wall-keygen-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 17.3 ms | 17.3 ms | 17.3 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-offline | 61.4 ms | 61.3 ms | 61.4 ms | median | 112 |
| <a id="wall-online-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online | 5.88 ms | 5.87 ms | 5.88 ms | median | 112 |
| <a id="wall-online-p90-t3-n5-f2-online5-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 7.46 ms | 5.6 ms | 10.4 ms | p90 | 112 |

<a id="t3-n5-f2-online5-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 3, n = 5, f = 2, online = 5, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-online5-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 418 kB | 371 kB | 923 kB | mean | 18 |
| <a id="wall-first-t3-n5-f2-online5-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 91.6 ms | 91.1 ms | 91.9 ms | median | 18 |

<a id="t3-n5-f2-online5-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, online = 5, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-online5-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-first | 400 kB | 363 kB | 649 kB | mean | 18 |
| <a id="wall-first-t3-n5-f2-online5-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-first | 87.2 ms | 86.9 ms | 87.4 ms | median | 18 |

<a id="t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 33, slots = 3, at-once = 1, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>accept | 0.189 | 0.188 | 0.191 | mean | 1056 |
| <a id="attempts-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>attempts-used | 5.28 | 5.23 | 5.33 | mean | 200 |
| <a id="bands-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bands-used | 0.02 | 0.0099 | 0.0303 | mean | 200 |
| <a id="bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-attempt | 14.5 kB | 14.4 kB | 14.5 kB | mean | 1056 |
| <a id="bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-fill | 525 kB | 525 kB | 525 kB | mean | 2 |
| <a id="bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-keygen | 48.3 kB | 48.3 kB | 48.3 kB | mean | 2 |
| <a id="bytes-later-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-later | 76.5 kB | 76 kB | 77 kB | mean | 200 |
| <a id="bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-offline | 67.9 kB | 67.4 kB | 68.3 kB | mean | 200 |
| <a id="bytes-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-online | 8.67 kB | 8.66 kB | 8.68 kB | mean | 200 |
| <a id="coordinator-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-keygen | 1.02 MB | 1.02 MB | 1.02 MB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-later | 1.76 MB | 1.75 MB | 1.78 MB | mean | 200 |
| <a id="coordinator-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-offline | 1.68 MB | 1.67 MB | 1.69 MB | mean | 200 |
| <a id="coordinator-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-online | 83.6 kB | 83.4 kB | 83.8 kB | mean | 200 |
| <a id="cpu-coordinator-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator | 5.1 ms | 5.07 ms | 5.13 ms | median | 200 |
| <a id="cpu-coordinator-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-keygen | 5.08 ms | 5.05 ms | 5.1 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-offline | 3.62 ms | 3.59 ms | 3.64 ms | median | 200 |
| <a id="cpu-coordinator-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-online | 1.49 ms | 1.48 ms | 1.49 ms | median | 200 |
| <a id="cpu-party-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party | 29.1 ms | 28.9 ms | 29.3 ms | median | 200 |
| <a id="cpu-party-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-fill | 199 ms | 199 ms | 200 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-keygen | 20.1 ms | 18.6 ms | 21.5 ms | median | 2 |
| <a id="cpu-party-mean-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean | 28.4 ms | 28.2 ms | 28.6 ms | median | 200 |
| <a id="cpu-party-mean-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-keygen | 16.7 ms | 16.5 ms | 16.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-offline | 24.6 ms | 24.4 ms | 24.8 ms | median | 200 |
| <a id="cpu-party-mean-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-online | 3.78 ms | 3.75 ms | 3.81 ms | median | 200 |
| <a id="cpu-party-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-offline | 25 ms | 24.8 ms | 25.2 ms | median | 200 |
| <a id="cpu-party-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-online | 4.18 ms | 4.17 ms | 4.19 ms | median | 200 |
| <a id="gates-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>gates-used | 1.01 | 1.01 | 1.01 | mean | 200 |
| <a id="in-bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-attempt | 47.8 kB | 47.6 kB | 47.9 kB | mean | 1056 |
| <a id="in-bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-fill | 1.85 MB | 1.85 MB | 1.85 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-keygen | 147 kB | 147 kB | 147 kB | mean | 2 |
| <a id="in-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-later | 252 kB | 251 kB | 254 kB | mean | 200 |
| <a id="in-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-offline | 240 kB | 239 kB | 242 kB | mean | 200 |
| <a id="in-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-online | 11.9 kB | 11.9 kB | 12 kB | mean | 200 |
| <a id="kept-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>kept-used | 1.69 | 1.67 | 1.71 | mean | 200 |
| <a id="rounds-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-fill | 124 | 124 | 124 | mean | 2 |
| <a id="rounds-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-offline | 124 | 124 | 124 | mean | 32 |
| <a id="rounds-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online | 22.3 | 22.1 | 22.4 | mean | 200 |
| <a id="rounds-online-p90-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online-p90 | 43.1 | 17 | 89 | p90 | 200 |
| <a id="store-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>store | 25.2 kB | 25.2 kB | 25.2 kB | mean | 2 |
| <a id="store-pool-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>store-pool | 870 kB | 870 kB | 870 kB | mean | 1 |
| <a id="verify-bytes-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>void-used | 0 | 0 | 0 | mean | 200 |
| <a id="wall-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall | 36.5 ms | 35.9 ms | 37 ms | median | 200 |
| <a id="wall-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-keygen | 26.1 ms | 24.5 ms | 27.7 ms | median | 2 |
| <a id="wall-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-offline | 30 ms | 29.7 ms | 30.4 ms | median | 200 |
| <a id="wall-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online | 6.41 ms | 6.22 ms | 6.61 ms | median | 200 |
| <a id="wall-online-p90-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online-p90 | 12 ms | 4.74 ms | 27.3 ms | p90 | 200 |

<a id="t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 33, slots = 3, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>accept | 0.181 | 0.172 | 0.189 | mean | 1056 |
| <a id="attempts-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 5.53 | 5.28 | 5.8 | mean | 191 |
| <a id="bands-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.00524 | 0 | 0.01 | mean | 191 |
| <a id="bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 15 kB | 14.8 kB | 15.2 kB | mean | 1056 |
| <a id="bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 547 kB | 547 kB | 547 kB | mean | 2 |
| <a id="bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 60 kB | 60 kB | 60 kB | mean | 2 |
| <a id="bytes-later-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 83 kB | 80.4 kB | 85.9 kB | mean | 191 |
| <a id="bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 74.4 kB | 71.8 kB | 77.2 kB | mean | 191 |
| <a id="bytes-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 8.7 kB | 8.64 kB | 8.76 kB | mean | 191 |
| <a id="coordinator-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 1.02 MB | 1.02 MB | 1.02 MB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 1.83 MB | 1.77 MB | 1.9 MB | mean | 191 |
| <a id="coordinator-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 1.74 MB | 1.68 MB | 1.81 MB | mean | 191 |
| <a id="coordinator-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 84.5 kB | 83.2 kB | 85.9 kB | mean | 191 |
| <a id="cpu-coordinator-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 6.18 ms | 6.05 ms | 6.31 ms | median | 191 |
| <a id="cpu-coordinator-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 5.98 ms | 5.84 ms | 6.11 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 4.7 ms | 4.59 ms | 4.81 ms | median | 191 |
| <a id="cpu-coordinator-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.48 ms | 1.47 ms | 1.5 ms | median | 191 |
| <a id="cpu-party-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 30.1 ms | 29.6 ms | 30.6 ms | median | 191 |
| <a id="cpu-party-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 201 ms | 199 ms | 203 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 18.2 ms | 17.7 ms | 18.7 ms | median | 2 |
| <a id="cpu-party-mean-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 29.5 ms | 29 ms | 30 ms | median | 191 |
| <a id="cpu-party-mean-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 17.6 ms | 17.1 ms | 18.1 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 25.8 ms | 25.3 ms | 26.3 ms | median | 191 |
| <a id="cpu-party-mean-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 3.74 ms | 3.73 ms | 3.75 ms | median | 191 |
| <a id="cpu-party-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 26.2 ms | 25.7 ms | 26.7 ms | median | 191 |
| <a id="cpu-party-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 4.13 ms | 4.12 ms | 4.15 ms | median | 191 |
| <a id="gates-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1 | 1 | 1 | mean | 191 |
| <a id="in-bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 47.3 kB | 46.8 kB | 47.9 kB | mean | 1056 |
| <a id="in-bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 1.85 MB | 1.85 MB | 1.85 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 147 kB | 147 kB | 147 kB | mean | 2 |
| <a id="in-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 262 kB | 253 kB | 271 kB | mean | 191 |
| <a id="in-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 250 kB | 241 kB | 259 kB | mean | 191 |
| <a id="in-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 12.1 kB | 11.9 kB | 12.3 kB | mean | 191 |
| <a id="kept-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 1.62 | 1.54 | 1.69 | mean | 191 |
| <a id="rounds-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 124 | 124 | 124 | mean | 2 |
| <a id="rounds-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 124 | 124 | 124 | mean | 32 |
| <a id="rounds-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 22.8 | 22.2 | 23.5 | mean | 191 |
| <a id="rounds-online-p90-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 46 | 17 | 86 | p90 | 191 |
| <a id="store-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 25.2 kB | 25.2 kB | 25.2 kB | mean | 2 |
| <a id="store-pool-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 870 kB | 870 kB | 870 kB | mean | 1 |
| <a id="verify-bytes-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 191 |
| <a id="wall-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 38.9 ms | 38.3 ms | 39.5 ms | median | 191 |
| <a id="wall-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 25.1 ms | 24.4 ms | 25.8 ms | median | 2 |
| <a id="wall-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 32.5 ms | 31.9 ms | 33.2 ms | median | 191 |
| <a id="wall-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 6.32 ms | 6.25 ms | 6.39 ms | median | 191 |
| <a id="wall-online-p90-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 11.8 ms | 4.88 ms | 20.7 ms | p90 | 191 |

<a id="t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 33, slots = 3, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>accept | 0.187 | 0.18 | 0.193 | mean | 1056 |
| <a id="attempts-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>attempts-used | 5.36 | 5.18 | 5.56 | mean | 197 |
| <a id="bands-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.0102 | 0 | 0.0211 | mean | 197 |
| <a id="bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 14.1 kB | 14.1 kB | 14.1 kB | mean | 1056 |
| <a id="bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 524 kB | 524 kB | 524 kB | mean | 2 |
| <a id="bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 47.7 kB | 47.7 kB | 47.7 kB | mean | 2 |
| <a id="bytes-later-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-later | 75.6 kB | 73.1 kB | 78.4 kB | mean | 197 |
| <a id="bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 68.5 kB | 66.2 kB | 71 kB | mean | 197 |
| <a id="bytes-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-online | 7.28 kB | 7.16 kB | 7.4 kB | mean | 197 |
| <a id="coordinator-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.02 MB | 1.02 MB | 1.02 MB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.78 MB | 1.72 MB | 1.85 MB | mean | 197 |
| <a id="coordinator-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.7 MB | 1.64 MB | 1.76 MB | mean | 197 |
| <a id="coordinator-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 83.6 kB | 81.9 kB | 85.4 kB | mean | 197 |
| <a id="cpu-coordinator-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 4.89 ms | 4.81 ms | 4.98 ms | median | 197 |
| <a id="cpu-coordinator-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 5.02 ms | 4.93 ms | 5.12 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.48 ms | 3.42 ms | 3.55 ms | median | 197 |
| <a id="cpu-coordinator-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.41 ms | 1.39 ms | 1.43 ms | median | 197 |
| <a id="cpu-party-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party | 29.8 ms | 29.3 ms | 30.3 ms | median | 197 |
| <a id="cpu-party-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 207 ms | 207 ms | 207 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 17.7 ms | 17.3 ms | 18.1 ms | median | 2 |
| <a id="cpu-party-mean-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 29 ms | 28.6 ms | 29.4 ms | median | 197 |
| <a id="cpu-party-mean-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 16.9 ms | 16.4 ms | 17.3 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 25.4 ms | 25 ms | 25.8 ms | median | 197 |
| <a id="cpu-party-mean-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 3.61 ms | 3.58 ms | 3.64 ms | median | 197 |
| <a id="cpu-party-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 25.9 ms | 25.5 ms | 26.3 ms | median | 197 |
| <a id="cpu-party-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 4.06 ms | 4 ms | 4.13 ms | median | 197 |
| <a id="gates-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 197 |
| <a id="in-bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 47.5 kB | 47.5 kB | 47.5 kB | mean | 1056 |
| <a id="in-bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 1.85 MB | 1.85 MB | 1.85 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 147 kB | 147 kB | 147 kB | mean | 2 |
| <a id="in-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 255 kB | 246 kB | 264 kB | mean | 197 |
| <a id="in-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 243 kB | 234 kB | 252 kB | mean | 197 |
| <a id="in-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 11.9 kB | 11.7 kB | 12.2 kB | mean | 197 |
| <a id="kept-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>kept-used | 1.62 | 1.54 | 1.71 | mean | 197 |
| <a id="rounds-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 124 | 124 | 124 | mean | 2 |
| <a id="rounds-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 124 | 124 | 124 | mean | 32 |
| <a id="rounds-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online | 23.3 | 22.6 | 24.1 | mean | 197 |
| <a id="rounds-online-p90-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 44.4 | 18 | 116 | p90 | 197 |
| <a id="store-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>store | 24.7 kB | 24.7 kB | 24.7 kB | mean | 2 |
| <a id="store-pool-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>store-pool | 870 kB | 870 kB | 870 kB | mean | 1 |
| <a id="verify-bytes-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 197 |
| <a id="wall-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>wall | 37.3 ms | 36.9 ms | 37.6 ms | median | 197 |
| <a id="wall-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 23.7 ms | 23.1 ms | 24.2 ms | median | 2 |
| <a id="wall-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-offline | 31 ms | 30.6 ms | 31.4 ms | median | 197 |
| <a id="wall-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online | 6.27 ms | 6.2 ms | 6.35 ms | median | 197 |
| <a id="wall-online-p90-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 11.8 ms | 4.86 ms | 36.1 ms | p90 | 197 |

<a id="t3-n7-f2-online7-batch9-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 9, slots = 3, at-once = 1, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n7-f2-online7-batch9-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-first | 183 kB | 171 kB | 301 kB | mean | 12 |
| <a id="wall-first-t3-n7-f2-online7-batch9-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-first | 100 ms | 98.5 ms | 102 ms | median | 12 |

<a id="t3-n7-f2-online7-batch9-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 9, slots = 3, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n7-f2-online7-batch9-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 245 kB | 193 kB | 487 kB | mean | 12 |
| <a id="wall-first-t3-n7-f2-online7-batch9-slots3-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 112 ms | 106 ms | 136 ms | median | 12 |

<a id="t3-n7-f2-online7-batch9-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 9, slots = 3, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n7-f2-online7-batch9-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-first | 183 kB | 169 kB | 313 kB | mean | 12 |
| <a id="wall-first-t3-n7-f2-online7-batch9-slots3-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-first | 105 ms | 103 ms | 107 ms | median | 12 |

<a id="t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 33, slots = 3, at-once = 8, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>attempts-used | 9.78 | 9.78 | 9.78 | mean | 108 |
| <a id="bands-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bands-used | 0.037 | 0.0185 | 0.0556 | mean | 108 |
| <a id="bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-attempt | 13.7 kB | 13.7 kB | 13.7 kB | mean | 1056 |
| <a id="bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-fill | 525 kB | 525 kB | 525 kB | mean | 2 |
| <a id="bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-keygen | 48.3 kB | 48.3 kB | 48.3 kB | mean | 2 |
| <a id="bytes-later-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-later | 134 kB | 134 kB | 134 kB | mean | 108 |
| <a id="bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-offline | 124 kB | 124 kB | 125 kB | mean | 108 |
| <a id="bytes-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-online | 9.81 kB | 9.77 kB | 9.85 kB | mean | 108 |
| <a id="coordinator-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-keygen | 1.02 MB | 1.02 MB | 1.02 MB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-later | 3.21 MB | 3.21 MB | 3.22 MB | mean | 108 |
| <a id="coordinator-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-offline | 3.09 MB | 3.08 MB | 3.1 MB | mean | 108 |
| <a id="coordinator-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>coordinator-bytes-online | 124 kB | 122 kB | 125 kB | mean | 108 |
| <a id="cpu-coordinator-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator | 8.1 ms | 8.07 ms | 8.14 ms | median | 108 |
| <a id="cpu-coordinator-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-keygen | 5.04 ms | 5.01 ms | 5.06 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-offline | 6.61 ms | 6.59 ms | 6.63 ms | median | 108 |
| <a id="cpu-coordinator-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-coordinator-online | 1.49 ms | 1.48 ms | 1.51 ms | median | 108 |
| <a id="cpu-party-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party | 50.3 ms | 50.1 ms | 50.5 ms | median | 108 |
| <a id="cpu-party-fill-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-fill | 199 ms | 198 ms | 200 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-keygen | 16.6 ms | 16.5 ms | 16.7 ms | median | 2 |
| <a id="cpu-party-mean-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean | 49.1 ms | 48.9 ms | 49.3 ms | median | 108 |
| <a id="cpu-party-mean-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-keygen | 15.9 ms | 15.8 ms | 15.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-offline | 44.6 ms | 44.4 ms | 44.7 ms | median | 108 |
| <a id="cpu-party-mean-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-mean-online | 4.52 ms | 4.46 ms | 4.58 ms | median | 108 |
| <a id="cpu-party-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-offline | 45.5 ms | 45.5 ms | 45.6 ms | median | 108 |
| <a id="cpu-party-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>cpu-party-online | 4.89 ms | 4.81 ms | 4.98 ms | median | 108 |
| <a id="gates-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>gates-used | 1.01 | 1 | 1.02 | mean | 108 |
| <a id="in-bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-attempt | 47 kB | 46.9 kB | 47.1 kB | mean | 1056 |
| <a id="in-bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-fill | 1.85 MB | 1.85 MB | 1.85 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-keygen | 147 kB | 147 kB | 147 kB | mean | 2 |
| <a id="in-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-later | 459 kB | 458 kB | 460 kB | mean | 108 |
| <a id="in-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-offline | 442 kB | 441 kB | 443 kB | mean | 108 |
| <a id="in-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>in-bytes-online | 17.7 kB | 17.5 kB | 17.8 kB | mean | 108 |
| <a id="kept-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>kept-used | 3.15 | 3.09 | 3.2 | mean | 108 |
| <a id="rounds-fill-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-fill | 124 | 124 | 124 | mean | 2 |
| <a id="rounds-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-offline | 124 | 124 | 124 | mean | 32 |
| <a id="rounds-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online | 11 | 11 | 11 | mean | 108 |
| <a id="rounds-online-p90-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>rounds-online-p90 | 14.3 | 9 | 24 | p90 | 108 |
| <a id="store-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>store | 25.2 kB | 25.2 kB | 25.2 kB | mean | 2 |
| <a id="store-pool-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>store-pool | 870 kB | 870 kB | 870 kB | mean | 1 |
| <a id="verify-bytes-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>void-used | 0 | 0 | 0 | mean | 108 |
| <a id="wall-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall | 61.5 ms | 61.1 ms | 61.8 ms | median | 108 |
| <a id="wall-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-keygen | 22.3 ms | 22.2 ms | 22.4 ms | median | 2 |
| <a id="wall-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-offline | 54.5 ms | 54.4 ms | 54.6 ms | median | 108 |
| <a id="wall-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online | 7.01 ms | 6.75 ms | 7.27 ms | median | 108 |
| <a id="wall-online-p90-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-online-p90 | 11.4 ms | 5.89 ms | 19.7 ms | p90 | 108 |

<a id="t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 33, slots = 3, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 10.1 | 9.6 | 10.6 | mean | 105 |
| <a id="bands-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.0476 | 0.04 | 0.0545 | mean | 105 |
| <a id="bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 14.3 kB | 14.2 kB | 14.4 kB | mean | 1056 |
| <a id="bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 547 kB | 547 kB | 547 kB | mean | 2 |
| <a id="bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 60 kB | 60 kB | 60 kB | mean | 2 |
| <a id="bytes-later-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 144 kB | 137 kB | 152 kB | mean | 105 |
| <a id="bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 134 kB | 127 kB | 142 kB | mean | 105 |
| <a id="bytes-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 9.86 kB | 9.49 kB | 10.3 kB | mean | 105 |
| <a id="coordinator-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 1.02 MB | 1.02 MB | 1.02 MB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 3.29 MB | 3.12 MB | 3.47 MB | mean | 105 |
| <a id="coordinator-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 3.16 MB | 3 MB | 3.34 MB | mean | 105 |
| <a id="coordinator-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 125 kB | 119 kB | 131 kB | mean | 105 |
| <a id="cpu-coordinator-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 10 ms | 9.75 ms | 10.3 ms | median | 105 |
| <a id="cpu-coordinator-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 5.76 ms | 5.73 ms | 5.78 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 8.51 ms | 8.26 ms | 8.76 ms | median | 105 |
| <a id="cpu-coordinator-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.51 ms | 1.48 ms | 1.54 ms | median | 105 |
| <a id="cpu-party-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 51.6 ms | 50.3 ms | 52.9 ms | median | 105 |
| <a id="cpu-party-fill-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 198 ms | 197 ms | 200 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 19.9 ms | 18.7 ms | 21.1 ms | median | 2 |
| <a id="cpu-party-mean-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 51 ms | 49.6 ms | 52.5 ms | median | 105 |
| <a id="cpu-party-mean-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 17.2 ms | 17 ms | 17.3 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 46.4 ms | 45.2 ms | 47.7 ms | median | 105 |
| <a id="cpu-party-mean-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 4.58 ms | 4.4 ms | 4.77 ms | median | 105 |
| <a id="cpu-party-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 46.8 ms | 45.6 ms | 48.1 ms | median | 105 |
| <a id="cpu-party-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 4.87 ms | 4.7 ms | 5.04 ms | median | 105 |
| <a id="gates-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1.01 | 1 | 1.02 | mean | 105 |
| <a id="in-bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 46.7 kB | 46.5 kB | 47 kB | mean | 1056 |
| <a id="in-bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 1.85 MB | 1.85 MB | 1.85 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 147 kB | 147 kB | 147 kB | mean | 2 |
| <a id="in-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 470 kB | 446 kB | 496 kB | mean | 105 |
| <a id="in-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 452 kB | 429 kB | 478 kB | mean | 105 |
| <a id="in-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 17.9 kB | 17.1 kB | 18.8 kB | mean | 105 |
| <a id="kept-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 3.1 | 2.76 | 3.46 | mean | 105 |
| <a id="rounds-fill-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 124 | 124 | 124 | mean | 2 |
| <a id="rounds-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 124 | 124 | 124 | mean | 32 |
| <a id="rounds-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 11 | 10.6 | 11.5 | mean | 105 |
| <a id="rounds-online-p90-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 16.6 | 9 | 20 | p90 | 105 |
| <a id="store-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 25.2 kB | 25.2 kB | 25.2 kB | mean | 2 |
| <a id="store-pool-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 870 kB | 870 kB | 870 kB | mean | 1 |
| <a id="verify-bytes-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0.019 | 0 | 0.0364 | mean | 105 |
| <a id="wall-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 65.8 ms | 63.6 ms | 68 ms | median | 105 |
| <a id="wall-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 26.7 ms | 25.3 ms | 28 ms | median | 2 |
| <a id="wall-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 58.6 ms | 56.8 ms | 60.4 ms | median | 105 |
| <a id="wall-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 7.19 ms | 6.79 ms | 7.59 ms | median | 105 |
| <a id="wall-online-p90-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 11.5 ms | 5.98 ms | 16.2 ms | p90 | 105 |

<a id="t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 33, slots = 3, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>attempts-used | 8.95 | 8.66 | 9.26 | mean | 118 |
| <a id="bands-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.0508 | 0.0351 | 0.0656 | mean | 118 |
| <a id="bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 13.7 kB | 13.5 kB | 13.9 kB | mean | 1056 |
| <a id="bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 524 kB | 524 kB | 524 kB | mean | 2 |
| <a id="bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 47.7 kB | 47.7 kB | 47.7 kB | mean | 2 |
| <a id="bytes-later-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-later | 122 kB | 120 kB | 125 kB | mean | 118 |
| <a id="bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 114 kB | 111 kB | 117 kB | mean | 118 |
| <a id="bytes-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-online | 8.69 kB | 8.65 kB | 8.73 kB | mean | 118 |
| <a id="coordinator-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.02 MB | 1.02 MB | 1.02 MB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.95 MB | 2.89 MB | 3.02 MB | mean | 118 |
| <a id="coordinator-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.83 MB | 2.77 MB | 2.9 MB | mean | 118 |
| <a id="coordinator-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 117 kB | 116 kB | 117 kB | mean | 118 |
| <a id="cpu-coordinator-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 7.09 ms | 7 ms | 7.17 ms | median | 118 |
| <a id="cpu-coordinator-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 4.8 ms | 4.75 ms | 4.85 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 5.76 ms | 5.68 ms | 5.84 ms | median | 118 |
| <a id="cpu-coordinator-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.33 ms | 1.32 ms | 1.33 ms | median | 118 |
| <a id="cpu-party-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party | 47.6 ms | 47.1 ms | 48.1 ms | median | 118 |
| <a id="cpu-party-fill-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 200 ms | 199 ms | 201 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 17 ms | 16.7 ms | 17.3 ms | median | 2 |
| <a id="cpu-party-mean-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 46.5 ms | 46 ms | 47 ms | median | 118 |
| <a id="cpu-party-mean-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 16 ms | 15.8 ms | 16.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 42.2 ms | 41.7 ms | 42.7 ms | median | 118 |
| <a id="cpu-party-mean-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 4.35 ms | 4.32 ms | 4.38 ms | median | 118 |
| <a id="cpu-party-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 42.9 ms | 42.4 ms | 43.4 ms | median | 118 |
| <a id="cpu-party-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 4.69 ms | 4.67 ms | 4.71 ms | median | 118 |
| <a id="gates-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 118 |
| <a id="in-bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 47.2 kB | 46.6 kB | 47.7 kB | mean | 1056 |
| <a id="in-bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 1.85 MB | 1.85 MB | 1.85 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 147 kB | 147 kB | 147 kB | mean | 2 |
| <a id="in-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 422 kB | 413 kB | 432 kB | mean | 118 |
| <a id="in-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 405 kB | 396 kB | 415 kB | mean | 118 |
| <a id="in-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 16.7 kB | 16.5 kB | 16.8 kB | mean | 118 |
| <a id="kept-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>kept-used | 2.93 | 2.7 | 3.15 | mean | 118 |
| <a id="rounds-fill-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 124 | 124 | 124 | mean | 2 |
| <a id="rounds-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 124 | 124 | 124 | mean | 32 |
| <a id="rounds-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online | 11.3 | 11.1 | 11.5 | mean | 118 |
| <a id="rounds-online-p90-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 15 | 10 | 24 | p90 | 118 |
| <a id="store-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>store | 24.7 kB | 24.7 kB | 24.7 kB | mean | 2 |
| <a id="store-pool-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>store-pool | 870 kB | 870 kB | 870 kB | mean | 1 |
| <a id="verify-bytes-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>void-used | 0.0169 | 0 | 0.0328 | mean | 118 |
| <a id="wall-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>wall | 58.5 ms | 57.6 ms | 59.5 ms | median | 118 |
| <a id="wall-keygen-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 22.7 ms | 22.3 ms | 23.1 ms | median | 2 |
| <a id="wall-offline-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-offline | 51.5 ms | 50.8 ms | 52.1 ms | median | 118 |
| <a id="wall-online-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online | 7.08 ms | 6.85 ms | 7.32 ms | median | 118 |
| <a id="wall-online-p90-t3-n7-f2-online7-batch33-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 12.2 ms | 5.8 ms | 24.9 ms | p90 | 118 |

<a id="t3-n7-f2-online7-batch9-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 9, slots = 3, at-once = 8, ahead = no, streams = aes, keygen = run, guards = lean

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n7-f2-online7-batch9-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>bytes-first | 185 kB | 173 kB | 300 kB | mean | 12 |
| <a id="wall-first-t3-n7-f2-online7-batch9-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>wall-first | 101 ms | 99.8 ms | 102 ms | median | 12 |

<a id="t3-n7-f2-online7-batch9-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 9, slots = 3, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n7-f2-online7-batch9-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 246 kB | 195 kB | 487 kB | mean | 12 |
| <a id="wall-first-t3-n7-f2-online7-batch9-slots3-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 107 ms | 104 ms | 135 ms | median | 12 |

<a id="t3-n7-f2-online7-batch9-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 9, slots = 3, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n7-f2-online7-batch9-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-first | 184 kB | 171 kB | 312 kB | mean | 12 |
| <a id="wall-first-t3-n7-f2-online7-batch9-slots3-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-first | 103 ms | 102 ms | 104 ms | median | 12 |

<a id="t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>

## t = 3, n = 7, f = 2, online = 7, batch = 33, slots = 3, at-once = 1, ahead = yes, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>accept | 0.184 | 0.183 | 0.184 | mean | 1040 |
| <a id="attempts-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>attempts-used | 5.45 | 5.42 | 5.47 | mean | 191 |
| <a id="bands-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>bands-used | 0.0262 | 0.0211 | 0.0312 | mean | 191 |
| <a id="bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-attempt | 14.3 kB | 14.2 kB | 14.3 kB | mean | 1040 |
| <a id="bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-fill | 709 kB | 708 kB | 709 kB | mean | 2 |
| <a id="bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-keygen | 47.7 kB | 47.7 kB | 47.7 kB | mean | 2 |
| <a id="bytes-later-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-later | 77.7 kB | 77.7 kB | 77.7 kB | mean | 191 |
| <a id="bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-offline | 70.4 kB | 70.3 kB | 70.4 kB | mean | 191 |
| <a id="bytes-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-online | 7.38 kB | 7.38 kB | 7.38 kB | mean | 191 |
| <a id="coordinator-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.02 MB | 1.02 MB | 1.02 MB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.82 MB | 1.81 MB | 1.82 MB | mean | 191 |
| <a id="coordinator-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.73 MB | 1.73 MB | 1.74 MB | mean | 191 |
| <a id="coordinator-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-online | 84.9 kB | 84.7 kB | 85.1 kB | mean | 191 |
| <a id="cpu-coordinator-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator | 4.9 ms | 4.9 ms | 4.9 ms | median | 191 |
| <a id="cpu-coordinator-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 4.85 ms | 4.8 ms | 4.89 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.43 ms | 3.42 ms | 3.43 ms | median | 191 |
| <a id="cpu-coordinator-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.48 ms | 1.47 ms | 1.48 ms | median | 191 |
| <a id="cpu-party-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party | 31 ms | 31 ms | 31.1 ms | median | 191 |
| <a id="cpu-party-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-fill | 271 ms | 269 ms | 273 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-keygen | 17.2 ms | 17.2 ms | 17.3 ms | median | 2 |
| <a id="cpu-party-mean-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean | 29.8 ms | 29.8 ms | 29.9 ms | median | 191 |
| <a id="cpu-party-mean-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 16.2 ms | 16.1 ms | 16.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean-offline | 26.2 ms | 26.1 ms | 26.2 ms | median | 191 |
| <a id="cpu-party-mean-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean-online | 3.69 ms | 3.68 ms | 3.7 ms | median | 191 |
| <a id="cpu-party-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-offline | 26.6 ms | 26.6 ms | 26.7 ms | median | 191 |
| <a id="cpu-party-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-online | 4.39 ms | 4.37 ms | 4.4 ms | median | 191 |
| <a id="gates-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>gates-used | 1.01 | 1 | 1.01 | mean | 191 |
| <a id="in-bytes-attempt-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-attempt | 47.8 kB | 47.7 kB | 47.8 kB | mean | 1040 |
| <a id="in-bytes-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-fill | 2.53 MB | 2.53 MB | 2.53 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-keygen | 147 kB | 147 kB | 147 kB | mean | 2 |
| <a id="in-bytes-later-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-later | 260 kB | 259 kB | 261 kB | mean | 191 |
| <a id="in-bytes-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-offline | 248 kB | 247 kB | 249 kB | mean | 191 |
| <a id="in-bytes-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-online | 12.1 kB | 12.1 kB | 12.2 kB | mean | 191 |
| <a id="kept-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>kept-used | 1.71 | 1.68 | 1.74 | mean | 191 |
| <a id="rounds-fill-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-fill | 178 | 178 | 178 | mean | 2 |
| <a id="rounds-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-keygen | 72 | 72 | 72 | mean | 2 |
| <a id="rounds-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-offline | 95 | 95 | 95 | mean | 32 |
| <a id="rounds-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-online | 23.8 | 23.8 | 23.8 | mean | 191 |
| <a id="rounds-online-p90-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-online-p90 | 46 | 17 | 99 | p90 | 191 |
| <a id="store-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>store | 24.7 kB | 24.7 kB | 24.7 kB | mean | 2 |
| <a id="store-pool-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>store-pool | 1.33 MB | 1.33 MB | 1.33 MB | mean | 1 |
| <a id="verify-bytes-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 191 |
| <a id="wall-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall | 37 ms | 37 ms | 37.1 ms | median | 191 |
| <a id="wall-keygen-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-keygen | 22.8 ms | 22.7 ms | 23 ms | median | 2 |
| <a id="wall-offline-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-offline | 31 ms | 31 ms | 31.1 ms | median | 191 |
| <a id="wall-online-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-online | 6.01 ms | 6 ms | 6.02 ms | median | 191 |
| <a id="wall-online-p90-t3-n7-f2-online7-batch33-slots3-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-online-p90 | 10.7 ms | 4.55 ms | 22.9 ms | p90 | 191 |

<a id="t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 5, n = 9, f = 4, online = 9, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>accept | 0.169 | 0.166 | 0.172 | mean | 640 |
| <a id="attempts-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 5.93 | 5.82 | 6.04 | mean | 108 |
| <a id="bands-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.0463 | 0.0364 | 0.0566 | mean | 108 |
| <a id="bytes-attempt-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 46.8 kB | 46.6 kB | 47 kB | mean | 640 |
| <a id="bytes-fill-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 1.73 MB | 1.73 MB | 1.73 MB | mean | 2 |
| <a id="bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 100 kB | 100 kB | 100 kB | mean | 2 |
| <a id="bytes-later-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 277 kB | 271 kB | 284 kB | mean | 108 |
| <a id="bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 259 kB | 253 kB | 265 kB | mean | 108 |
| <a id="bytes-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 18.7 kB | 18.4 kB | 19 kB | mean | 108 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 1.44 MB | 1.44 MB | 1.44 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 3.35 MB | 3.28 MB | 3.42 MB | mean | 108 |
| <a id="coordinator-bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 3.18 MB | 3.11 MB | 3.25 MB | mean | 108 |
| <a id="coordinator-bytes-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 168 kB | 165 kB | 170 kB | mean | 108 |
| <a id="cpu-coordinator-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 6.37 ms | 6.29 ms | 6.45 ms | median | 108 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 4.79 ms | 4.78 ms | 4.79 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 4.32 ms | 4.27 ms | 4.37 ms | median | 108 |
| <a id="cpu-coordinator-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 2.05 ms | 2.02 ms | 2.08 ms | median | 108 |
| <a id="cpu-party-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 51.8 ms | 51.1 ms | 52.5 ms | median | 108 |
| <a id="cpu-party-fill-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 321 ms | 319 ms | 323 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 21.6 ms | 21.5 ms | 21.6 ms | median | 2 |
| <a id="cpu-party-mean-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 51.1 ms | 50.4 ms | 51.7 ms | median | 108 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 20.8 ms | 20.8 ms | 20.8 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 44.6 ms | 44.1 ms | 45.2 ms | median | 108 |
| <a id="cpu-party-mean-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 6.44 ms | 6.34 ms | 6.54 ms | median | 108 |
| <a id="cpu-party-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 45.1 ms | 44.5 ms | 45.7 ms | median | 108 |
| <a id="cpu-party-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 7.06 ms | 6.93 ms | 7.18 ms | median | 108 |
| <a id="gates-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1 | 1 | 1 | mean | 108 |
| <a id="in-bytes-attempt-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 62.8 kB | 62.6 kB | 63 kB | mean | 640 |
| <a id="in-bytes-fill-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 2.36 MB | 2.36 MB | 2.36 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 160 kB | 160 kB | 160 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 372 kB | 364 kB | 380 kB | mean | 108 |
| <a id="in-bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 353 kB | 346 kB | 361 kB | mean | 108 |
| <a id="in-bytes-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 18.6 kB | 18.4 kB | 18.9 kB | mean | 108 |
| <a id="kept-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 1.69 | 1.58 | 1.79 | mean | 108 |
| <a id="rounds-fill-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 153 | 153 | 153 | mean | 2 |
| <a id="rounds-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 81 | 81 | 81 | mean | 2 |
| <a id="rounds-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 153 | 153 | 153 | mean | 20 |
| <a id="rounds-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 36.9 | 36.1 | 37.6 | mean | 108 |
| <a id="rounds-online-p90-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 66.6 | 27 | 140 | p90 | 108 |
| <a id="store-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 19.8 kB | 19.8 kB | 19.8 kB | mean | 2 |
| <a id="store-pool-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 488 kB | 488 kB | 488 kB | mean | 1 |
| <a id="verify-bytes-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 108 |
| <a id="wall-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 61 ms | 60.2 ms | 61.8 ms | median | 108 |
| <a id="wall-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 27.2 ms | 27.1 ms | 27.2 ms | median | 2 |
| <a id="wall-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 51.2 ms | 50.6 ms | 51.9 ms | median | 108 |
| <a id="wall-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 9.73 ms | 9.58 ms | 9.88 ms | median | 108 |
| <a id="wall-online-p90-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 16.9 ms | 7.65 ms | 28.7 ms | p90 | 108 |

<a id="t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 5, n = 9, f = 4, online = 9, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>accept | 0.195 | 0.181 | 0.209 | mean | 640 |
| <a id="attempts-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>attempts-used | 5.12 | 4.78 | 5.52 | mean | 125 |
| <a id="bands-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.048 | 0.0299 | 0.069 | mean | 125 |
| <a id="bytes-attempt-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 47.5 kB | 47.5 kB | 47.6 kB | mean | 640 |
| <a id="bytes-fill-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 1.73 MB | 1.73 MB | 1.73 MB | mean | 2 |
| <a id="bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 97.9 kB | 97.9 kB | 97.9 kB | mean | 2 |
| <a id="bytes-later-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-later | 243 kB | 227 kB | 262 kB | mean | 125 |
| <a id="bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 226 kB | 211 kB | 244 kB | mean | 125 |
| <a id="bytes-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-online | 17.4 kB | 16.7 kB | 18.3 kB | mean | 125 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.44 MB | 1.44 MB | 1.44 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.94 MB | 2.75 MB | 3.16 MB | mean | 125 |
| <a id="coordinator-bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.79 MB | 2.6 MB | 3 MB | mean | 125 |
| <a id="coordinator-bytes-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 155 kB | 148 kB | 163 kB | mean | 125 |
| <a id="cpu-coordinator-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 4.68 ms | 4.54 ms | 4.83 ms | median | 125 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 4.05 ms | 4.03 ms | 4.07 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.96 ms | 2.85 ms | 3.06 ms | median | 125 |
| <a id="cpu-coordinator-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.72 ms | 1.69 ms | 1.76 ms | median | 125 |
| <a id="cpu-party-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party | 45.5 ms | 43.9 ms | 47 ms | median | 125 |
| <a id="cpu-party-fill-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 320 ms | 317 ms | 323 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 20.6 ms | 20.5 ms | 20.7 ms | median | 2 |
| <a id="cpu-party-mean-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 44.8 ms | 43.2 ms | 46.5 ms | median | 125 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 19.9 ms | 19.8 ms | 20 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 38.9 ms | 37.5 ms | 40.4 ms | median | 125 |
| <a id="cpu-party-mean-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 5.92 ms | 5.75 ms | 6.09 ms | median | 125 |
| <a id="cpu-party-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 39.3 ms | 37.9 ms | 40.8 ms | median | 125 |
| <a id="cpu-party-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 6.44 ms | 6.26 ms | 6.62 ms | median | 125 |
| <a id="gates-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>gates-used | 1.01 | 1 | 1.02 | mean | 125 |
| <a id="in-bytes-attempt-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 63.8 kB | 63.7 kB | 63.9 kB | mean | 640 |
| <a id="in-bytes-fill-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 2.36 MB | 2.36 MB | 2.36 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 160 kB | 160 kB | 160 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 327 kB | 305 kB | 352 kB | mean | 125 |
| <a id="in-bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 309 kB | 289 kB | 333 kB | mean | 125 |
| <a id="in-bytes-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 17.3 kB | 16.5 kB | 18.1 kB | mean | 125 |
| <a id="kept-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>kept-used | 1.65 | 1.52 | 1.79 | mean | 125 |
| <a id="rounds-fill-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 153 | 153 | 153 | mean | 2 |
| <a id="rounds-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 81 | 81 | 81 | mean | 2 |
| <a id="rounds-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 153 | 153 | 153 | mean | 20 |
| <a id="rounds-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online | 33.6 | 31.7 | 35.7 | mean | 125 |
| <a id="rounds-online-p90-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 61.6 | 27 | 100 | p90 | 125 |
| <a id="store-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>store | 19.2 kB | 19.2 kB | 19.2 kB | mean | 2 |
| <a id="store-pool-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>store-pool | 488 kB | 488 kB | 488 kB | mean | 1 |
| <a id="verify-bytes-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 125 |
| <a id="wall-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall | 53 ms | 50.9 ms | 55.1 ms | median | 125 |
| <a id="wall-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 25.5 ms | 25.3 ms | 25.6 ms | median | 2 |
| <a id="wall-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-offline | 44.4 ms | 42.5 ms | 46.3 ms | median | 125 |
| <a id="wall-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online | 8.58 ms | 8.32 ms | 8.84 ms | median | 125 |
| <a id="wall-online-p90-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 14.1 ms | 7.03 ms | 23.6 ms | p90 | 125 |

<a id="t5-n9-f4-online9-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 5, n = 9, f = 4, online = 9, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n9-f4-online9-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 535 kB | 457 kB | 828 kB | mean | 10 |
| <a id="wall-first-t5-n9-f4-online9-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 117 ms | 114 ms | 120 ms | median | 10 |

<a id="t5-n9-f4-online9-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>

## t = 5, n = 9, f = 4, online = 9, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n9-f4-online9-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>bytes-first | 457 kB | 455 kB | 464 kB | mean | 10 |
| <a id="wall-first-t5-n9-f4-online9-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>wall-first | 111 ms | 109 ms | 111 ms | median | 10 |

<a id="t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 5, n = 9, f = 4, online = 9, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>attempts-used | 9.41 | 9.14 | 9.7 | mean | 68 |
| <a id="bands-used-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bands-used | 0.132 | 0.0909 | 0.171 | mean | 68 |
| <a id="bytes-attempt-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-attempt | 46.8 kB | 46.6 kB | 47 kB | mean | 640 |
| <a id="bytes-fill-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-fill | 1.73 MB | 1.73 MB | 1.73 MB | mean | 2 |
| <a id="bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-keygen | 100 kB | 100 kB | 100 kB | mean | 2 |
| <a id="bytes-later-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-later | 441 kB | 430 kB | 452 kB | mean | 68 |
| <a id="bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-offline | 416 kB | 405 kB | 427 kB | mean | 68 |
| <a id="bytes-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-online | 25.1 kB | 24.7 kB | 25.5 kB | mean | 68 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-keygen | 1.44 MB | 1.44 MB | 1.44 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-later | 5.32 MB | 5.19 MB | 5.46 MB | mean | 68 |
| <a id="coordinator-bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-offline | 5.1 MB | 4.98 MB | 5.24 MB | mean | 68 |
| <a id="coordinator-bytes-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>coordinator-bytes-online | 221 kB | 217 kB | 225 kB | mean | 68 |
| <a id="cpu-coordinator-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator | 8.66 ms | 8.56 ms | 8.76 ms | median | 68 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-keygen | 4.82 ms | 4.82 ms | 4.83 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-offline | 6.9 ms | 6.81 ms | 6.98 ms | median | 68 |
| <a id="cpu-coordinator-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-coordinator-online | 1.76 ms | 1.76 ms | 1.77 ms | median | 68 |
| <a id="cpu-party-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party | 79.1 ms | 78.3 ms | 79.9 ms | median | 68 |
| <a id="cpu-party-fill-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-fill | 321 ms | 318 ms | 325 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-keygen | 21.8 ms | 21.8 ms | 21.9 ms | median | 2 |
| <a id="cpu-party-mean-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean | 78.2 ms | 77.3 ms | 79 ms | median | 68 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-keygen | 20.9 ms | 20.9 ms | 21 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-offline | 71.8 ms | 70.9 ms | 72.7 ms | median | 68 |
| <a id="cpu-party-mean-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-mean-online | 6.37 ms | 6.37 ms | 6.38 ms | median | 68 |
| <a id="cpu-party-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-offline | 72.6 ms | 71.8 ms | 73.4 ms | median | 68 |
| <a id="cpu-party-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>cpu-party-online | 6.95 ms | 6.92 ms | 6.98 ms | median | 68 |
| <a id="gates-used-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>gates-used | 1 | 1 | 1 | mean | 68 |
| <a id="in-bytes-attempt-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-attempt | 62.9 kB | 62.6 kB | 63.1 kB | mean | 640 |
| <a id="in-bytes-fill-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-fill | 2.36 MB | 2.36 MB | 2.36 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-keygen | 160 kB | 160 kB | 160 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-later | 592 kB | 577 kB | 607 kB | mean | 68 |
| <a id="in-bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-offline | 567 kB | 553 kB | 582 kB | mean | 68 |
| <a id="in-bytes-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>in-bytes-online | 24.6 kB | 24.1 kB | 25 kB | mean | 68 |
| <a id="kept-used-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>kept-used | 3.13 | 3.12 | 3.14 | mean | 68 |
| <a id="rounds-fill-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-fill | 153 | 153 | 153 | mean | 2 |
| <a id="rounds-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-keygen | 81 | 81 | 81 | mean | 2 |
| <a id="rounds-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-offline | 153 | 153 | 153 | mean | 20 |
| <a id="rounds-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online | 17.3 | 17.1 | 17.5 | mean | 68 |
| <a id="rounds-online-p90-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>rounds-online-p90 | 20 | 16 | 30 | p90 | 68 |
| <a id="store-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store | 19.8 kB | 19.8 kB | 19.8 kB | mean | 2 |
| <a id="store-pool-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>store-pool | 488 kB | 488 kB | 488 kB | mean | 1 |
| <a id="verify-bytes-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>void-used | 0 | 0 | 0 | mean | 68 |
| <a id="wall-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall | 92.4 ms | 92 ms | 92.9 ms | median | 68 |
| <a id="wall-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-keygen | 27.6 ms | 27.5 ms | 27.7 ms | median | 2 |
| <a id="wall-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-offline | 83.1 ms | 82.5 ms | 83.7 ms | median | 68 |
| <a id="wall-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online | 9.35 ms | 9.2 ms | 9.5 ms | median | 68 |
| <a id="wall-online-p90-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-online-p90 | 13.1 ms | 8.2 ms | 17.6 ms | p90 | 68 |

<a id="t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 5, n = 9, f = 4, online = 9, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>attempts-used | 10.7 | 10 | 11.4 | mean | 60 |
| <a id="bands-used-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bands-used | 0.1 | 0.0312 | 0.179 | mean | 60 |
| <a id="bytes-attempt-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-attempt | 46.3 kB | 46 kB | 46.5 kB | mean | 640 |
| <a id="bytes-fill-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-fill | 1.73 MB | 1.73 MB | 1.73 MB | mean | 2 |
| <a id="bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-keygen | 97.9 kB | 97.9 kB | 97.9 kB | mean | 2 |
| <a id="bytes-later-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-later | 493 kB | 465 kB | 526 kB | mean | 60 |
| <a id="bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-offline | 466 kB | 439 kB | 497 kB | mean | 60 |
| <a id="bytes-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-online | 27.2 kB | 26 kB | 28.5 kB | mean | 60 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.44 MB | 1.44 MB | 1.44 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-later | 5.98 MB | 5.63 MB | 6.37 MB | mean | 60 |
| <a id="coordinator-bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-offline | 5.74 MB | 5.4 MB | 6.12 MB | mean | 60 |
| <a id="coordinator-bytes-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>coordinator-bytes-online | 240 kB | 230 kB | 252 kB | mean | 60 |
| <a id="cpu-coordinator-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator | 7.96 ms | 7.73 ms | 8.19 ms | median | 60 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 4.07 ms | 4.03 ms | 4.11 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-offline | 6.18 ms | 5.98 ms | 6.38 ms | median | 60 |
| <a id="cpu-coordinator-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-coordinator-online | 1.77 ms | 1.75 ms | 1.8 ms | median | 60 |
| <a id="cpu-party-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party | 87.8 ms | 85.3 ms | 90.4 ms | median | 60 |
| <a id="cpu-party-fill-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-fill | 314 ms | 314 ms | 315 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-keygen | 24.6 ms | 23 ms | 26.2 ms | median | 2 |
| <a id="cpu-party-mean-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean | 86.9 ms | 84.2 ms | 89.6 ms | median | 60 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 20.5 ms | 20.4 ms | 20.7 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-offline | 80.4 ms | 77.8 ms | 83 ms | median | 60 |
| <a id="cpu-party-mean-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-mean-online | 6.46 ms | 6.36 ms | 6.57 ms | median | 60 |
| <a id="cpu-party-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-offline | 81.3 ms | 78.8 ms | 83.8 ms | median | 60 |
| <a id="cpu-party-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>cpu-party-online | 6.97 ms | 6.84 ms | 7.1 ms | median | 60 |
| <a id="gates-used-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>gates-used | 1 | 1 | 1 | mean | 60 |
| <a id="in-bytes-attempt-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-attempt | 62.3 kB | 62 kB | 62.6 kB | mean | 640 |
| <a id="in-bytes-fill-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-fill | 2.36 MB | 2.36 MB | 2.36 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-keygen | 160 kB | 160 kB | 160 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-later | 664 kB | 626 kB | 708 kB | mean | 60 |
| <a id="in-bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-offline | 637 kB | 600 kB | 680 kB | mean | 60 |
| <a id="in-bytes-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>in-bytes-online | 26.7 kB | 25.6 kB | 28 kB | mean | 60 |
| <a id="kept-used-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>kept-used | 3.3 | 3.22 | 3.39 | mean | 60 |
| <a id="rounds-fill-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-fill | 153 | 153 | 153 | mean | 2 |
| <a id="rounds-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-keygen | 81 | 81 | 81 | mean | 2 |
| <a id="rounds-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-offline | 153 | 153 | 153 | mean | 20 |
| <a id="rounds-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online | 18.3 | 17.7 | 18.9 | mean | 60 |
| <a id="rounds-online-p90-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>rounds-online-p90 | 23.2 | 16 | 41 | p90 | 60 |
| <a id="store-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>store | 19.2 kB | 19.2 kB | 19.2 kB | mean | 2 |
| <a id="store-pool-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>store-pool | 488 kB | 488 kB | 488 kB | mean | 1 |
| <a id="verify-bytes-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 60 |
| <a id="wall-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall | 99.7 ms | 97 ms | 103 ms | median | 60 |
| <a id="wall-keygen-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-keygen | 29.9 ms | 28.1 ms | 31.7 ms | median | 2 |
| <a id="wall-offline-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-offline | 90.7 ms | 88 ms | 93.4 ms | median | 60 |
| <a id="wall-online-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online | 9.05 ms | 8.97 ms | 9.12 ms | median | 60 |
| <a id="wall-online-p90-t5-n9-f4-online9-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-online-p90 | 11.7 ms | 7.8 ms | 29.2 ms | p90 | 60 |

<a id="t5-n9-f4-online9-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>

## t = 5, n = 9, f = 4, online = 9, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n9-f4-online9-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>bytes-first | 542 kB | 468 kB | 841 kB | mean | 10 |
| <a id="wall-first-t5-n9-f4-online9-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>wall-first | 117 ms | 116 ms | 117 ms | median | 10 |

<a id="t5-n9-f4-online9-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>

## t = 5, n = 9, f = 4, online = 9, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n9-f4-online9-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>bytes-first | 467 kB | 466 kB | 470 kB | mean | 10 |
| <a id="wall-first-t5-n9-f4-online9-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>wall-first | 113 ms | 112 ms | 113 ms | median | 10 |

<a id="t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>

## t = 5, n = 9, f = 4, online = 9, batch = 32, slots = 1, at-once = 1, ahead = yes, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>accept | 0.172 | 0.166 | 0.179 | mean | 638 |
| <a id="attempts-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>attempts-used | 5.8 | 5.6 | 6.02 | mean | 110 |
| <a id="bands-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bands-used | 0.1 | 0.0566 | 0.14 | mean | 110 |
| <a id="bytes-attempt-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-attempt | 47.3 kB | 46.8 kB | 47.7 kB | mean | 638 |
| <a id="bytes-fill-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-fill | 2.22 MB | 2.22 MB | 2.22 MB | mean | 2 |
| <a id="bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-keygen | 97.9 kB | 97.9 kB | 97.9 kB | mean | 2 |
| <a id="bytes-later-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-later | 274 kB | 267 kB | 282 kB | mean | 110 |
| <a id="bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-offline | 255 kB | 248 kB | 263 kB | mean | 110 |
| <a id="bytes-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>bytes-online | 18.7 kB | 18.5 kB | 18.9 kB | mean | 110 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.44 MB | 1.44 MB | 1.44 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-later | 3.31 MB | 3.23 MB | 3.41 MB | mean | 110 |
| <a id="coordinator-bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-offline | 3.15 MB | 3.06 MB | 3.24 MB | mean | 110 |
| <a id="coordinator-bytes-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>coordinator-bytes-online | 168 kB | 165 kB | 170 kB | mean | 110 |
| <a id="cpu-coordinator-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator | 5.4 ms | 5.33 ms | 5.48 ms | median | 110 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 4.19 ms | 4.16 ms | 4.22 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.34 ms | 3.28 ms | 3.4 ms | median | 110 |
| <a id="cpu-coordinator-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-coordinator-online | 2.06 ms | 2.05 ms | 2.07 ms | median | 110 |
| <a id="cpu-party-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party | 52.7 ms | 51.8 ms | 53.5 ms | median | 110 |
| <a id="cpu-party-fill-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-fill | 418 ms | 414 ms | 422 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-keygen | 21.5 ms | 21.3 ms | 21.6 ms | median | 2 |
| <a id="cpu-party-mean-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean | 51.7 ms | 51 ms | 52.5 ms | median | 110 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 20.4 ms | 20.3 ms | 20.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean-offline | 45.1 ms | 44.4 ms | 45.9 ms | median | 110 |
| <a id="cpu-party-mean-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-mean-online | 6.63 ms | 6.63 ms | 6.64 ms | median | 110 |
| <a id="cpu-party-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-offline | 45.8 ms | 44.9 ms | 46.7 ms | median | 110 |
| <a id="cpu-party-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>cpu-party-online | 7.4 ms | 7.38 ms | 7.41 ms | median | 110 |
| <a id="gates-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>gates-used | 1.01 | 1 | 1.02 | mean | 110 |
| <a id="in-bytes-attempt-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-attempt | 63.5 kB | 63 kB | 64 kB | mean | 638 |
| <a id="in-bytes-fill-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-fill | 3.06 MB | 3.06 MB | 3.06 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-keygen | 160 kB | 160 kB | 160 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-later | 368 kB | 358 kB | 379 kB | mean | 110 |
| <a id="in-bytes-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-offline | 350 kB | 340 kB | 360 kB | mean | 110 |
| <a id="in-bytes-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>in-bytes-online | 18.6 kB | 18.4 kB | 18.9 kB | mean | 110 |
| <a id="kept-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>kept-used | 1.85 | 1.77 | 1.91 | mean | 110 |
| <a id="rounds-fill-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-fill | 220 | 220 | 220 | mean | 2 |
| <a id="rounds-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-keygen | 81 | 81 | 81 | mean | 2 |
| <a id="rounds-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-offline | 110 | 110 | 110 | mean | 20 |
| <a id="rounds-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-online | 37 | 36.5 | 37.5 | mean | 110 |
| <a id="rounds-online-p90-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>rounds-online-p90 | 67.3 | 31 | 103 | p90 | 110 |
| <a id="store-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>store | 19.2 kB | 19.2 kB | 19.2 kB | mean | 2 |
| <a id="store-pool-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>store-pool | 630 kB | 630 kB | 630 kB | mean | 1 |
| <a id="verify-bytes-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="void-used-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>void-used | 0 | 0 | 0 | mean | 110 |
| <a id="wall-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall | 62.4 ms | 61.5 ms | 63.3 ms | median | 110 |
| <a id="wall-keygen-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-keygen | 26.5 ms | 26.3 ms | 26.6 ms | median | 2 |
| <a id="wall-offline-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-offline | 52.6 ms | 51.8 ms | 53.4 ms | median | 110 |
| <a id="wall-online-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-online | 9.79 ms | 9.75 ms | 9.83 ms | median | 110 |
| <a id="wall-online-p90-t5-n9-f4-online9-batch32-slots1-at-once1-ahead-yes-streams-aes-keygen-run"></a>wall-online-p90 | 17.7 ms | 8.19 ms | 24.1 ms | p90 | 110 |

## Settings in the other parts

- <a id="t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>[t = 4, n = 10, f = 3, online = 10, batch = 32, slots = 4, at-once = 1, ahead = no, streams = aes, keygen = run, guards = lean](yedoma-2.md#t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean)
- <a id="t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 4, n = 10, f = 3, online = 10, batch = 32, slots = 4, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>[t = 4, n = 10, f = 3, online = 10, batch = 32, slots = 4, at-once = 1, ahead = no, streams = aes, keygen = run](yedoma-2.md#t4-n10-f3-online10-batch32-slots4-at-once1-ahead-no-streams-aes-keygen-run)
- <a id="t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>[t = 4, n = 10, f = 3, online = 10, batch = 8, slots = 4, at-once = 1, ahead = no, streams = aes, keygen = run, guards = lean](yedoma-2.md#t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-lean)
- <a id="t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 4, n = 10, f = 3, online = 10, batch = 8, slots = 4, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run"></a>[t = 4, n = 10, f = 3, online = 10, batch = 8, slots = 4, at-once = 1, ahead = no, streams = aes, keygen = run](yedoma-2.md#t4-n10-f3-online10-batch8-slots4-at-once1-ahead-no-streams-aes-keygen-run)
- <a id="t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>[t = 4, n = 10, f = 3, online = 10, batch = 32, slots = 4, at-once = 8, ahead = no, streams = aes, keygen = run, guards = lean](yedoma-2.md#t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean)
- <a id="t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 4, n = 10, f = 3, online = 10, batch = 32, slots = 4, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>[t = 4, n = 10, f = 3, online = 10, batch = 32, slots = 4, at-once = 8, ahead = no, streams = aes, keygen = run](yedoma-2.md#t4-n10-f3-online10-batch32-slots4-at-once8-ahead-no-streams-aes-keygen-run)
- <a id="t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>[t = 4, n = 10, f = 3, online = 10, batch = 8, slots = 4, at-once = 8, ahead = no, streams = aes, keygen = run, guards = lean](yedoma-2.md#t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-lean)
- <a id="t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 4, n = 10, f = 3, online = 10, batch = 8, slots = 4, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run"></a>[t = 4, n = 10, f = 3, online = 10, batch = 8, slots = 4, at-once = 8, ahead = no, streams = aes, keygen = run](yedoma-2.md#t4-n10-f3-online10-batch8-slots4-at-once8-ahead-no-streams-aes-keygen-run)
- <a id="t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 7, n = 10, f = 3, online = 7, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>[t = 7, n = 10, f = 3, online = 7, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run](yedoma-2.md#t7-n10-f3-online7-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run)
- <a id="t7-n10-f3-online7-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 7, n = 10, f = 3, online = 7, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t7-n10-f3-online7-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t7-n10-f3-online7-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>[t = 7, n = 10, f = 3, online = 7, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run](yedoma-2.md#t7-n10-f3-online7-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run)
- <a id="t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 7, n = 10, f = 3, online = 7, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>[t = 7, n = 10, f = 3, online = 7, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run](yedoma-2.md#t7-n10-f3-online7-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run)
- <a id="t7-n10-f3-online7-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 7, n = 10, f = 3, online = 7, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t7-n10-f3-online7-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t7-n10-f3-online7-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>[t = 7, n = 10, f = 3, online = 7, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run](yedoma-2.md#t7-n10-f3-online7-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run)
- <a id="t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>[t = 5, n = 13, f = 4, online = 13, batch = 10, slots = 5, at-once = 1, ahead = no, streams = aes, keygen = run, guards = lean](yedoma-2.md#t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean)
- <a id="t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 5, n = 13, f = 4, online = 13, batch = 10, slots = 5, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>[t = 5, n = 13, f = 4, online = 13, batch = 10, slots = 5, at-once = 1, ahead = no, streams = aes, keygen = run](yedoma-2.md#t5-n13-f4-online13-batch10-slots5-at-once1-ahead-no-streams-aes-keygen-run)
- <a id="t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean"></a>[t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 1, ahead = no, streams = aes, keygen = run, guards = lean](yedoma-2.md#t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-lean)
- <a id="t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run"></a>[t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 1, ahead = no, streams = aes, keygen = run](yedoma-2.md#t5-n13-f4-online13-batch35-slots5-at-once1-ahead-no-streams-aes-keygen-run)
- <a id="t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>[t = 5, n = 13, f = 4, online = 13, batch = 10, slots = 5, at-once = 8, ahead = no, streams = aes, keygen = run, guards = lean](yedoma-2.md#t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean)
- <a id="t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 5, n = 13, f = 4, online = 13, batch = 10, slots = 5, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>[t = 5, n = 13, f = 4, online = 13, batch = 10, slots = 5, at-once = 8, ahead = no, streams = aes, keygen = run](yedoma-2.md#t5-n13-f4-online13-batch10-slots5-at-once8-ahead-no-streams-aes-keygen-run)
- <a id="t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean"></a>[t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 8, ahead = no, streams = aes, keygen = run, guards = lean](yedoma-2.md#t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-lean)
- <a id="t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run"></a>[t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 8, ahead = no, streams = aes, keygen = run](yedoma-2.md#t5-n13-f4-online13-batch35-slots5-at-once8-ahead-no-streams-aes-keygen-run)
- <a id="t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run"></a>[t = 5, n = 13, f = 4, online = 13, batch = 35, slots = 5, at-once = 1, ahead = yes, streams = aes, keygen = run](yedoma-2.md#t5-n13-f4-online13-batch35-slots5-at-once1-ahead-yes-streams-aes-keygen-run)
- <a id="t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 9, n = 17, f = 8, online = 17, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>[t = 9, n = 17, f = 8, online = 17, batch = 32, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run](yedoma-2.md#t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-aes-keygen-run)
- <a id="t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run"></a>[t = 9, n = 17, f = 8, online = 17, batch = 32, slots = 1, at-once = 1, ahead = no, streams = keccak, keygen = run](yedoma-2.md#t9-n17-f8-online17-batch32-slots1-at-once1-ahead-no-streams-keccak-keygen-run)
- <a id="t9-n17-f8-online17-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 9, n = 17, f = 8, online = 17, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t9-n17-f8-online17-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t9-n17-f8-online17-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run"></a>[t = 9, n = 17, f = 8, online = 17, batch = 8, slots = 1, at-once = 1, ahead = no, streams = aes, keygen = run](yedoma-2.md#t9-n17-f8-online17-batch8-slots1-at-once1-ahead-no-streams-aes-keygen-run)
- <a id="t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 9, n = 17, f = 8, online = 17, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>[t = 9, n = 17, f = 8, online = 17, batch = 32, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run](yedoma-2.md#t9-n17-f8-online17-batch32-slots1-at-once8-ahead-no-streams-aes-keygen-run)
- <a id="t9-n17-f8-online17-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes"></a>[t = 9, n = 17, f = 8, online = 17, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run, guards = yes](yedoma-2.md#t9-n17-f8-online17-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run-guards-yes)
- <a id="t9-n17-f8-online17-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run"></a>[t = 9, n = 17, f = 8, online = 17, batch = 8, slots = 1, at-once = 8, ahead = no, streams = aes, keygen = run](yedoma-2.md#t9-n17-f8-online17-batch8-slots1-at-once8-ahead-no-streams-aes-keygen-run)
- <a id="t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>[t = 9, n = 25, f = 8, online = 25, batch = 36, slots = 9, at-once = 1, ahead = no, streams = aes, keygen = run](yedoma-2.md#t9-n25-f8-online25-batch36-slots9-at-once1-ahead-no-streams-aes-keygen-run)
- <a id="t9-n25-f8-online25-batch9-slots9-at-once1-ahead-no-streams-aes-keygen-run"></a>[t = 9, n = 25, f = 8, online = 25, batch = 9, slots = 9, at-once = 1, ahead = no, streams = aes, keygen = run](yedoma-2.md#t9-n25-f8-online25-batch9-slots9-at-once1-ahead-no-streams-aes-keygen-run)
