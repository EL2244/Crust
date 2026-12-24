# Measured costs: Rime with earned responses

A fixed set or any t parties sign under one key, with a proof for 2^44 attempts per party, and one set makes all signatures of a run. Three spare sessions are filled before each later message, and whatever remains after a wait stays in stock beside them. When the last is taken, a new one opens during the rounds of the session in use. All steps after the message count as online, including those on sessions that a later signature uses. A first signature starts from new processes with no sessions, which open one after another in three rounds each. After a wait the sessions of the refill open in parallel, in two more rounds. Each run starts with a low credit, so it meets more waits than a long run. Sessions run on keys from a short key check, which changes no byte and no step of signing, except for the rows with check = whole, which sign under one key made in the row itself, and those with check = none, whose rows need no key check. No dealer makes a key. Each key has its own file, which each party stores, and its single delivery counts under key generation. On pieces, the key generation rows hold the run that passed its check. See the [page](../../ideas/test-split/rime-earned.md), [specification](../../specs/rime-earned.md), [rime-earned](../../code/rime-earned).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *row*: the number of the row in the specification; *format*: ML-DSA-65 or ML-DSA-87; *key*: the widths of the key, and its groups; *spare*: spare sessions that are filled before a message; *check*: the length of the key check: short, none, or whole for one key with the whole check of all parties, which run in turn on all cores; *run*: how the value was obtained; *matrix*: stored: the key takes the matrix of a stored file.

Costs of this design: *attempts*: attempts of the sessions that were used, per signature; *sessions*: sessions that were used, per signature; *responses*: requests for a response, per signature; *waits*: requests that met a wait, per signature; *in-bytes-first*: bytes received for a first signature; *rounds-first*: rounds of a first signature, with sessions opened one after the other but for a refill; *waits-first*: waits of a first signature; *wall-load*: time to take the key from the store; *wall-new-set*: time to form the rest for a new set; *file-bytes*: bytes of the file; *store-pool*: bytes in memory that the spare sessions hold at the busiest signer before a message, in the mean (states and stored replies on the heap); *stock-mean*: sessions in stock before a message, in the mean; *stock-most*: sessions in stock before a message, at most; *past-stock*: share of signatures that used more sessions than the stock held; *wall-make*: time to make and test a file on one core, once for a key; *runs-keygen*: runs of key generation until one passed its check (the other rows on key generation hold this run alone).

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh rime-earned row=1 9-of-9` | measured, 4 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-2"></a>2 | `taskset -c 0-31 bash code/bench.sh rime-earned row=1 check=whole 9-of-9` | measured, 32 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-3"></a>3 | `taskset -c 0-3 bash code/bench.sh rime-earned row=5 7-of-10` | measured, 4 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-4"></a>4 | `taskset -c 0-15 bash code/bench.sh rime-earned row=5 check=whole 7-of-10` | measured, 16 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-5"></a>5 | `taskset -c 0-3 bash code/bench.sh rime-earned row=2 13-of-13` | measured, 4 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-6"></a>6 | `taskset -c 0-31 bash code/bench.sh rime-earned row=2 check=whole 13-of-13` | measured, 32 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-7"></a>7 | `taskset -c 0-3 bash code/bench.sh rime-earned row=10 17-of-17` | measured, 4 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-8"></a>8 | `taskset -c 0-3 bash code/bench.sh rime-earned row=9 17-of-17` | measured, 4 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-9"></a>9 | `taskset -c 0-15 bash code/bench.sh rime-earned row=10 check=whole 17-of-17` | measured, 16 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-10"></a>10 | `taskset -c 0-15 bash code/bench.sh rime-earned row=9 check=whole 17-of-17` | measured, 16 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-11"></a>11 | `taskset -c 0-7 bash code/bench.sh rime-earned row=12 13-of-19` | measured, 8 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-12"></a>12 | `taskset -c 0-3 bash code/bench.sh rime-earned row=13 13-of-19` | measured, 4 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-13"></a>13 | `taskset -c 0-7 bash code/bench.sh rime-earned row=14 17-of-25` | measured, 8 | `e0fbaf1d18c1` | `9d655608e47f` |
| <a id="run-14"></a>14 | `taskset -c 0-7 bash code/bench.sh rime-earned row=17 17-of-25` | measured, 8 | `e0fbaf1d18c1` | `9d655608e47f` |

<a id="t9-n9-f8-row1-format65-key-rated-check-short"></a>

## t = 9, n = 9, f = 8, row = 1, format = 65, key = rated, check = short

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t9-n9-f8-row1-format65-key-rated-check-short"></a>bytes-keygen | 30 kB | 30 kB | 30 kB | mean | 5 |
| <a id="coordinator-bytes-keygen-t9-n9-f8-row1-format65-key-rated-check-short"></a>coordinator-bytes-keygen | 7.58 MB | 7.58 MB | 7.58 MB | mean | 5 |
| <a id="cpu-coordinator-keygen-t9-n9-f8-row1-format65-key-rated-check-short"></a>cpu-coordinator-keygen | 10.9 ms | 10.4 ms | 11.6 ms | median | 5 |
| <a id="cpu-party-keygen-t9-n9-f8-row1-format65-key-rated-check-short"></a>cpu-party-keygen | 44.5 ms | 44.4 ms | 44.9 ms | median | 5 |
| <a id="cpu-party-mean-keygen-t9-n9-f8-row1-format65-key-rated-check-short"></a>cpu-party-mean-keygen | 43 ms | 43 ms | 43.5 ms | median | 5 |
| <a id="in-bytes-keygen-t9-n9-f8-row1-format65-key-rated-check-short"></a>in-bytes-keygen | 848 kB | 848 kB | 848 kB | mean | 5 |
| <a id="rounds-keygen-t9-n9-f8-row1-format65-key-rated-check-short"></a>rounds-keygen | 5 | 5 | 5 | mean | 5 |
| <a id="wall-keygen-t9-n9-f8-row1-format65-key-rated-check-short"></a>wall-keygen | 57.3 ms | 57.1 ms | 57.7 ms | median | 5 |

<a id="t9-n9-f8-row1-format65-key-rated-check-whole-spare0"></a>

## t = 9, n = 9, f = 8, row = 1, format = 65, key = rated, check = whole, spare = 0

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n9-f8-row1-format65-key-rated-check-whole-spare0"></a>bytes-first | 85.4 kB | 51.4 kB | 219 kB | mean | 30 |
| <a id="in-bytes-first-t9-n9-f8-row1-format65-key-rated-check-whole-spare0"></a>in-bytes-first | 89.6 kB | 55.1 kB | 239 kB | mean | 30 |
| <a id="rounds-first-t9-n9-f8-row1-format65-key-rated-check-whole-spare0"></a>rounds-first | 17.9 | 9 | 56 | mean | 30 |
| <a id="waits-first-t9-n9-f8-row1-format65-key-rated-check-whole-spare0"></a>waits-first | 0.8 | 0 | 2 | mean | 30 |

<a id="t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>

## t = 9, n = 9, f = 8, row = 1, format = 65, key = rated, check = whole, spare = 3

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>accept | 0.0432 | 0.0432 | 0.0432 | mean | 9126 |
| <a id="attempts-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>attempts | 30.4 | 30.4 | 30.4 | mean | 300 |
| <a id="bytes-later-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>bytes-later | 58 kB | 58 kB | 58 kB | mean | 300 |
| <a id="bytes-offline-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>bytes-offline | 27.4 kB | 27.4 kB | 27.4 kB | mean | 300 |
| <a id="bytes-online-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>bytes-online | 30.6 kB | 30.6 kB | 30.6 kB | mean | 300 |
| <a id="coordinator-bytes-later-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>coordinator-bytes-later | 558 kB | 558 kB | 558 kB | mean | 300 |
| <a id="coordinator-bytes-offline-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>coordinator-bytes-offline | 255 kB | 255 kB | 255 kB | mean | 300 |
| <a id="coordinator-bytes-online-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>coordinator-bytes-online | 303 kB | 303 kB | 303 kB | mean | 300 |
| <a id="cpu-coordinator-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>cpu-coordinator | 429 ms | 429 ms | 429 ms | median | 300 |
| <a id="cpu-coordinator-offline-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>cpu-coordinator-offline | 206 ms | 206 ms | 206 ms | median | 300 |
| <a id="cpu-coordinator-online-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>cpu-coordinator-online | 223 ms | 223 ms | 223 ms | median | 300 |
| <a id="cpu-party-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>cpu-party | 96.9 ms | 96.9 ms | 96.9 ms | median | 300 |
| <a id="cpu-party-mean-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>cpu-party-mean | 96.2 ms | 96.2 ms | 96.2 ms | median | 300 |
| <a id="cpu-party-mean-offline-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>cpu-party-mean-offline | 33.1 ms | 33.1 ms | 33.1 ms | median | 300 |
| <a id="cpu-party-mean-online-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>cpu-party-mean-online | 63.1 ms | 63.1 ms | 63.1 ms | median | 300 |
| <a id="cpu-party-offline-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>cpu-party-offline | 33.8 ms | 33.8 ms | 33.8 ms | median | 300 |
| <a id="cpu-party-online-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>cpu-party-online | 63.6 ms | 63.6 ms | 63.6 ms | median | 300 |
| <a id="in-bytes-later-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>in-bytes-later | 62.1 kB | 62.1 kB | 62.1 kB | mean | 300 |
| <a id="in-bytes-offline-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>in-bytes-offline | 28.3 kB | 28.3 kB | 28.3 kB | mean | 300 |
| <a id="in-bytes-online-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>in-bytes-online | 33.7 kB | 33.7 kB | 33.7 kB | mean | 300 |
| <a id="past-stock-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>past-stock | 0.38 | 0.38 | 0.38 | mean | 300 |
| <a id="responses-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>responses | 1.16 | 1.16 | 1.16 | mean | 300 |
| <a id="rounds-offline-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 300 |
| <a id="rounds-online-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>rounds-online | 9 | 9 | 9 | mean | 300 |
| <a id="rounds-online-p90-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>rounds-online-p90 | 19 | 7 | 58 | p90 | 300 |
| <a id="sessions-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>sessions | 3.38 | 3.38 | 3.38 | mean | 300 |
| <a id="stock-mean-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>stock-mean | 3 | 3 | 3 | mean | 300 |
| <a id="stock-most-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>stock-most | 3 | 3 | 3 | mean | 1 |
| <a id="store-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>store | 731 kB | 731 kB | 731 kB | mean | 1 |
| <a id="store-pool-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>store-pool | 809 kB | 809 kB | 809 kB | mean | 300 |
| <a id="waits-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>waits | 0 | 0 | 0 | mean | 300 |
| <a id="wall-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>wall | 549 ms | 549 ms | 549 ms | median | 300 |
| <a id="wall-offline-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>wall-offline | 249 ms | 249 ms | 249 ms | median | 300 |
| <a id="wall-online-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>wall-online | 300 ms | 300 ms | 300 ms | median | 300 |
| <a id="wall-online-p90-t9-n9-f8-row1-format65-key-rated-check-whole-spare3"></a>wall-online-p90 | 832 ms | 190 ms | 2.93 s | p90 | 300 |

<a id="t9-n9-f8-row1-format65-key-rated-check-whole"></a>

## t = 9, n = 9, f = 8, row = 1, format = 65, key = rated, check = whole

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t9-n9-f8-row1-format65-key-rated-check-whole"></a>bytes-keygen | 30 kB | 30 kB | 30 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t9-n9-f8-row1-format65-key-rated-check-whole"></a>coordinator-bytes-keygen | 7.58 MB | 7.58 MB | 7.58 MB | mean | 1 |
| <a id="cpu-coordinator-keygen-t9-n9-f8-row1-format65-key-rated-check-whole"></a>cpu-coordinator-keygen | 10.4 ms | 10.4 ms | 10.4 ms | median | 1 |
| <a id="cpu-party-keygen-t9-n9-f8-row1-format65-key-rated-check-whole"></a>cpu-party-keygen | 14,010 s | 14,010 s | 14,010 s | median | 1 |
| <a id="cpu-party-mean-keygen-t9-n9-f8-row1-format65-key-rated-check-whole"></a>cpu-party-mean-keygen | 13,387 s | 13,387 s | 13,387 s | median | 1 |
| <a id="file-bytes-t9-n9-f8-row1-format65-key-rated-check-whole"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="in-bytes-keygen-t9-n9-f8-row1-format65-key-rated-check-whole"></a>in-bytes-keygen | 848 kB | 848 kB | 848 kB | mean | 1 |
| <a id="rounds-keygen-t9-n9-f8-row1-format65-key-rated-check-whole"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="verify-bytes-t9-n9-f8-row1-format65-key-rated-check-whole"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n9-f8-row1-format65-key-rated-check-whole"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-load-t9-n9-f8-row1-format65-key-rated-check-whole"></a>wall-load | 9.63 ms | 9.63 ms | 9.63 ms | median | 1 |
| <a id="wall-make-t9-n9-f8-row1-format65-key-rated-check-whole"></a>wall-make | 48.8 s | 48.8 s | 48.8 s | median | 1 |

<a id="t9-n9-f8-row1-format65-key-rated-run-one-run-of-the-key-check-projected-from-a-part"></a>

## t = 9, n = 9, f = 8, row = 1, format = 65, key = rated, run = one run of the key check, projected from a part

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-party-keygen-t9-n9-f8-row1-format65-key-rated-run-one-run-of-the-key-check-projected-from-a-part"></a>cpu-party-keygen | 13,700 s | 13,700 s | 13,700 s | median | 1 |

<a id="t9-n9-f8-row1-format65-key-rated-spare0"></a>

## t = 9, n = 9, f = 8, row = 1, format = 65, key = rated, spare = 0

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n9-f8-row1-format65-key-rated-spare0"></a>bytes-first | 75.6 kB | 51.2 kB | 180 kB | mean | 30 |
| <a id="in-bytes-first-t9-n9-f8-row1-format65-key-rated-spare0"></a>in-bytes-first | 79.4 kB | 54.9 kB | 202 kB | mean | 30 |
| <a id="rounds-first-t9-n9-f8-row1-format65-key-rated-spare0"></a>rounds-first | 16.4 | 9 | 56 | mean | 30 |
| <a id="waits-first-t9-n9-f8-row1-format65-key-rated-spare0"></a>waits-first | 0.6 | 0 | 1 | mean | 30 |

<a id="t9-n9-f8-row1-format65-key-rated-spare3"></a>

## t = 9, n = 9, f = 8, row = 1, format = 65, key = rated, spare = 3

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n9-f8-row1-format65-key-rated-spare3"></a>accept | 0.0502 | 0.0427 | 0.0663 | mean | 7965 |
| <a id="attempts-t9-n9-f8-row1-format65-key-rated-spare3"></a>attempts | 26.5 | 20.5 | 30.4 | mean | 301 |
| <a id="bytes-later-t9-n9-f8-row1-format65-key-rated-spare3"></a>bytes-later | 50.8 kB | 40 kB | 58 kB | mean | 301 |
| <a id="bytes-offline-t9-n9-f8-row1-format65-key-rated-spare3"></a>bytes-offline | 25.5 kB | 20.5 kB | 28.1 kB | mean | 301 |
| <a id="bytes-online-t9-n9-f8-row1-format65-key-rated-spare3"></a>bytes-online | 25.2 kB | 19.6 kB | 29.9 kB | mean | 301 |
| <a id="coordinator-bytes-later-t9-n9-f8-row1-format65-key-rated-spare3"></a>coordinator-bytes-later | 486 kB | 377 kB | 559 kB | mean | 301 |
| <a id="coordinator-bytes-offline-t9-n9-f8-row1-format65-key-rated-spare3"></a>coordinator-bytes-offline | 238 kB | 191 kB | 261 kB | mean | 301 |
| <a id="coordinator-bytes-online-t9-n9-f8-row1-format65-key-rated-spare3"></a>coordinator-bytes-online | 248 kB | 186 kB | 298 kB | mean | 301 |
| <a id="cpu-coordinator-t9-n9-f8-row1-format65-key-rated-spare3"></a>cpu-coordinator | 400 ms | 368 ms | 435 ms | median | 301 |
| <a id="cpu-coordinator-offline-t9-n9-f8-row1-format65-key-rated-spare3"></a>cpu-coordinator-offline | 211 ms | 203 ms | 215 ms | median | 301 |
| <a id="cpu-coordinator-online-t9-n9-f8-row1-format65-key-rated-spare3"></a>cpu-coordinator-online | 197 ms | 157 ms | 220 ms | median | 301 |
| <a id="cpu-party-t9-n9-f8-row1-format65-key-rated-spare3"></a>cpu-party | 92.9 ms | 84.4 ms | 101 ms | median | 301 |
| <a id="cpu-party-mean-t9-n9-f8-row1-format65-key-rated-spare3"></a>cpu-party-mean | 90.9 ms | 83.4 ms | 98.5 ms | median | 301 |
| <a id="cpu-party-mean-offline-t9-n9-f8-row1-format65-key-rated-spare3"></a>cpu-party-mean-offline | 34.6 ms | 33.1 ms | 34.8 ms | median | 301 |
| <a id="cpu-party-mean-online-t9-n9-f8-row1-format65-key-rated-spare3"></a>cpu-party-mean-online | 57.7 ms | 48.7 ms | 63.9 ms | median | 301 |
| <a id="cpu-party-offline-t9-n9-f8-row1-format65-key-rated-spare3"></a>cpu-party-offline | 35.9 ms | 33.9 ms | 36 ms | median | 301 |
| <a id="cpu-party-online-t9-n9-f8-row1-format65-key-rated-spare3"></a>cpu-party-online | 59.7 ms | 49.5 ms | 65.2 ms | median | 301 |
| <a id="in-bytes-later-t9-n9-f8-row1-format65-key-rated-spare3"></a>in-bytes-later | 54 kB | 41.9 kB | 62.1 kB | mean | 301 |
| <a id="in-bytes-offline-t9-n9-f8-row1-format65-key-rated-spare3"></a>in-bytes-offline | 26.4 kB | 21.2 kB | 29 kB | mean | 301 |
| <a id="in-bytes-online-t9-n9-f8-row1-format65-key-rated-spare3"></a>in-bytes-online | 27.6 kB | 20.7 kB | 33.1 kB | mean | 301 |
| <a id="past-stock-t9-n9-f8-row1-format65-key-rated-spare3"></a>past-stock | 0.272 | 0.164 | 0.367 | mean | 301 |
| <a id="responses-t9-n9-f8-row1-format65-key-rated-spare3"></a>responses | 1.12 | 1.07 | 1.15 | mean | 301 |
| <a id="rounds-offline-t9-n9-f8-row1-format65-key-rated-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 290 |
| <a id="rounds-online-t9-n9-f8-row1-format65-key-rated-spare3"></a>rounds-online | 7.88 | 6.33 | 8.88 | mean | 301 |
| <a id="rounds-online-p90-t9-n9-f8-row1-format65-key-rated-spare3"></a>rounds-online-p90 | 16 | 5 | 36 | p90 | 301 |
| <a id="sessions-t9-n9-f8-row1-format65-key-rated-spare3"></a>sessions | 2.94 | 2.28 | 3.38 | mean | 301 |
| <a id="stock-mean-t9-n9-f8-row1-format65-key-rated-spare3"></a>stock-mean | 3.06 | 3 | 3.25 | mean | 301 |
| <a id="stock-most-t9-n9-f8-row1-format65-key-rated-spare3"></a>stock-most | 6 | 6 | 6 | mean | 1 |
| <a id="store-t9-n9-f8-row1-format65-key-rated-spare3"></a>store | 731 kB | 731 kB | 731 kB | mean | 5 |
| <a id="store-pool-t9-n9-f8-row1-format65-key-rated-spare3"></a>store-pool | 837 kB | 817 kB | 884 kB | mean | 301 |
| <a id="waits-t9-n9-f8-row1-format65-key-rated-spare3"></a>waits | 0.0299 | 0 | 0.131 | mean | 301 |
| <a id="wall-t9-n9-f8-row1-format65-key-rated-spare3"></a>wall | 513 ms | 471 ms | 558 ms | median | 301 |
| <a id="wall-offline-t9-n9-f8-row1-format65-key-rated-spare3"></a>wall-offline | 256 ms | 246 ms | 260 ms | median | 301 |
| <a id="wall-online-t9-n9-f8-row1-format65-key-rated-spare3"></a>wall-online | 267 ms | 216 ms | 299 ms | median | 301 |
| <a id="wall-online-p90-t9-n9-f8-row1-format65-key-rated-spare3"></a>wall-online-p90 | 752 ms | 39.8 ms | 1.71 s | p90 | 301 |

<a id="t9-n9-f8-row1-format65-key-rated"></a>

## t = 9, n = 9, f = 8, row = 1, format = 65, key = rated

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="file-bytes-t9-n9-f8-row1-format65-key-rated"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="verify-bytes-t9-n9-f8-row1-format65-key-rated"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n9-f8-row1-format65-key-rated"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-load-t9-n9-f8-row1-format65-key-rated"></a>wall-load | 9.95 ms | 9.65 ms | 10.1 ms | median | 5 |
| <a id="wall-make-t9-n9-f8-row1-format65-key-rated"></a>wall-make | 52.8 s | 52.8 s | 52.8 s | median | 1 |

<a id="t7-n10-f6-row5-format65-key-rated-check-short"></a>

## t = 7, n = 10, f = 6, row = 5, format = 65, key = rated, check = short

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t7-n10-f6-row5-format65-key-rated-check-short"></a>bytes-keygen | 69.2 kB | 69.2 kB | 69.2 kB | mean | 5 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-row5-format65-key-rated-check-short"></a>coordinator-bytes-keygen | 12.5 MB | 12.5 MB | 12.5 MB | mean | 5 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-row5-format65-key-rated-check-short"></a>cpu-coordinator-keygen | 22.2 ms | 22 ms | 22.2 ms | median | 5 |
| <a id="cpu-party-keygen-t7-n10-f6-row5-format65-key-rated-check-short"></a>cpu-party-keygen | 245 ms | 243 ms | 248 ms | median | 5 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-row5-format65-key-rated-check-short"></a>cpu-party-mean-keygen | 233 ms | 230 ms | 235 ms | median | 5 |
| <a id="in-bytes-keygen-t7-n10-f6-row5-format65-key-rated-check-short"></a>in-bytes-keygen | 1.25 MB | 1.25 MB | 1.25 MB | mean | 5 |
| <a id="rounds-keygen-t7-n10-f6-row5-format65-key-rated-check-short"></a>rounds-keygen | 8 | 8 | 8 | mean | 5 |
| <a id="runs-keygen-t7-n10-f6-row5-format65-key-rated-check-short"></a>runs-keygen | 1 | 1 | 1 | mean | 5 |
| <a id="wall-keygen-t7-n10-f6-row5-format65-key-rated-check-short"></a>wall-keygen | 279 ms | 272 ms | 283 ms | median | 5 |

<a id="t7-n10-f6-row5-format65-key-rated-check-whole-spare0"></a>

## t = 7, n = 10, f = 6, row = 5, format = 65, key = rated, check = whole, spare = 0

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f6-row5-format65-key-rated-check-whole-spare0"></a>bytes-first | 79.6 kB | 51.2 kB | 147 kB | mean | 30 |
| <a id="in-bytes-first-t7-n10-f6-row5-format65-key-rated-check-whole-spare0"></a>in-bytes-first | 82.2 kB | 53.5 kB | 160 kB | mean | 30 |
| <a id="rounds-first-t7-n10-f6-row5-format65-key-rated-check-whole-spare0"></a>rounds-first | 18.4 | 9 | 46 | mean | 30 |
| <a id="waits-first-t7-n10-f6-row5-format65-key-rated-check-whole-spare0"></a>waits-first | 0.567 | 0 | 2 | mean | 30 |

<a id="t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>

## t = 7, n = 10, f = 6, row = 5, format = 65, key = rated, check = whole, spare = 3

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>accept | 0.0504 | 0.0504 | 0.0504 | mean | 7785 |
| <a id="attempts-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>attempts | 25.9 | 25.9 | 25.9 | mean | 300 |
| <a id="bytes-later-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>bytes-later | 49.9 kB | 49.9 kB | 49.9 kB | mean | 300 |
| <a id="bytes-offline-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>bytes-offline | 25.6 kB | 25.6 kB | 25.6 kB | mean | 300 |
| <a id="bytes-online-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>bytes-online | 24.3 kB | 24.3 kB | 24.3 kB | mean | 300 |
| <a id="coordinator-bytes-later-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>coordinator-bytes-later | 360 kB | 360 kB | 360 kB | mean | 300 |
| <a id="coordinator-bytes-offline-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>coordinator-bytes-offline | 183 kB | 183 kB | 183 kB | mean | 300 |
| <a id="coordinator-bytes-online-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>coordinator-bytes-online | 178 kB | 178 kB | 178 kB | mean | 300 |
| <a id="cpu-coordinator-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>cpu-coordinator | 398 ms | 398 ms | 398 ms | median | 300 |
| <a id="cpu-coordinator-offline-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>cpu-coordinator-offline | 197 ms | 197 ms | 197 ms | median | 300 |
| <a id="cpu-coordinator-online-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>cpu-coordinator-online | 201 ms | 201 ms | 201 ms | median | 300 |
| <a id="cpu-party-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>cpu-party | 83.5 ms | 83.5 ms | 83.5 ms | median | 300 |
| <a id="cpu-party-mean-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>cpu-party-mean | 82.8 ms | 82.8 ms | 82.8 ms | median | 300 |
| <a id="cpu-party-mean-offline-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>cpu-party-mean-offline | 14.1 ms | 14.1 ms | 14.1 ms | median | 300 |
| <a id="cpu-party-mean-online-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>cpu-party-mean-online | 68.7 ms | 68.7 ms | 68.7 ms | median | 300 |
| <a id="cpu-party-offline-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>cpu-party-offline | 14.3 ms | 14.3 ms | 14.3 ms | median | 300 |
| <a id="cpu-party-online-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>cpu-party-online | 69.2 ms | 69.2 ms | 69.2 ms | median | 300 |
| <a id="in-bytes-later-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>in-bytes-later | 51.5 kB | 51.5 kB | 51.5 kB | mean | 300 |
| <a id="in-bytes-offline-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>in-bytes-offline | 26.1 kB | 26.1 kB | 26.1 kB | mean | 300 |
| <a id="in-bytes-online-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>in-bytes-online | 25.4 kB | 25.4 kB | 25.4 kB | mean | 300 |
| <a id="past-stock-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>past-stock | 0.287 | 0.287 | 0.287 | mean | 300 |
| <a id="responses-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>responses | 1.14 | 1.14 | 1.14 | mean | 300 |
| <a id="rounds-offline-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 300 |
| <a id="rounds-online-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>rounds-online | 7.7 | 7.7 | 7.7 | mean | 300 |
| <a id="rounds-online-p90-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>rounds-online-p90 | 16 | 5 | 40 | p90 | 300 |
| <a id="sessions-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>sessions | 2.88 | 2.88 | 2.88 | mean | 300 |
| <a id="stock-mean-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>stock-mean | 3 | 3 | 3 | mean | 300 |
| <a id="stock-most-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>stock-most | 3 | 3 | 3 | mean | 1 |
| <a id="store-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>store | 716 kB | 716 kB | 716 kB | mean | 1 |
| <a id="store-pool-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>store-pool | 808 kB | 808 kB | 808 kB | mean | 300 |
| <a id="waits-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>waits | 0 | 0 | 0 | mean | 300 |
| <a id="wall-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>wall | 486 ms | 486 ms | 486 ms | median | 300 |
| <a id="wall-offline-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>wall-offline | 213 ms | 213 ms | 213 ms | median | 300 |
| <a id="wall-online-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>wall-online | 273 ms | 273 ms | 273 ms | median | 300 |
| <a id="wall-online-p90-t7-n10-f6-row5-format65-key-rated-check-whole-spare3"></a>wall-online-p90 | 747 ms | 81.9 ms | 2.12 s | p90 | 300 |

<a id="t7-n10-f6-row5-format65-key-rated-check-whole"></a>

## t = 7, n = 10, f = 6, row = 5, format = 65, key = rated, check = whole

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t7-n10-f6-row5-format65-key-rated-check-whole"></a>bytes-keygen | 69.2 kB | 69.2 kB | 69.2 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-row5-format65-key-rated-check-whole"></a>coordinator-bytes-keygen | 12.5 MB | 12.5 MB | 12.5 MB | mean | 1 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-row5-format65-key-rated-check-whole"></a>cpu-coordinator-keygen | 21.6 ms | 21.6 ms | 21.6 ms | median | 1 |
| <a id="cpu-party-keygen-t7-n10-f6-row5-format65-key-rated-check-whole"></a>cpu-party-keygen | 2,463 s | 2,463 s | 2,463 s | median | 1 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-row5-format65-key-rated-check-whole"></a>cpu-party-mean-keygen | 2,434 s | 2,434 s | 2,434 s | median | 1 |
| <a id="file-bytes-t7-n10-f6-row5-format65-key-rated-check-whole"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="in-bytes-keygen-t7-n10-f6-row5-format65-key-rated-check-whole"></a>in-bytes-keygen | 1.25 MB | 1.25 MB | 1.25 MB | mean | 1 |
| <a id="rounds-keygen-t7-n10-f6-row5-format65-key-rated-check-whole"></a>rounds-keygen | 8 | 8 | 8 | mean | 1 |
| <a id="runs-keygen-t7-n10-f6-row5-format65-key-rated-check-whole"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-row5-format65-key-rated-check-whole"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-row5-format65-key-rated-check-whole"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-load-t7-n10-f6-row5-format65-key-rated-check-whole"></a>wall-load | 64.8 ms | 64.8 ms | 64.8 ms | median | 1 |
| <a id="wall-make-t7-n10-f6-row5-format65-key-rated-check-whole"></a>wall-make | 49.5 s | 49.5 s | 49.5 s | median | 1 |
| <a id="wall-new-set-t7-n10-f6-row5-format65-key-rated-check-whole"></a>wall-new-set | 6.77 ms | 6.77 ms | 6.77 ms | median | 1 |

<a id="t7-n10-f6-row5-format65-key-rated-run-one-run-of-the-key-check-projected-from-a-part"></a>

## t = 7, n = 10, f = 6, row = 5, format = 65, key = rated, run = one run of the key check, projected from a part

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-party-keygen-t7-n10-f6-row5-format65-key-rated-run-one-run-of-the-key-check-projected-from-a-part"></a>cpu-party-keygen | 2,487 s | 2,487 s | 2,487 s | median | 1 |

<a id="t7-n10-f6-row5-format65-key-rated-spare0"></a>

## t = 7, n = 10, f = 6, row = 5, format = 65, key = rated, spare = 0

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f6-row5-format65-key-rated-spare0"></a>bytes-first | 78.3 kB | 51.2 kB | 131 kB | mean | 30 |
| <a id="in-bytes-first-t7-n10-f6-row5-format65-key-rated-spare0"></a>in-bytes-first | 80.7 kB | 53.5 kB | 143 kB | mean | 30 |
| <a id="rounds-first-t7-n10-f6-row5-format65-key-rated-spare0"></a>rounds-first | 17.4 | 9 | 41 | mean | 30 |
| <a id="waits-first-t7-n10-f6-row5-format65-key-rated-spare0"></a>waits-first | 0.6 | 0 | 1 | mean | 30 |

<a id="t7-n10-f6-row5-format65-key-rated-spare3"></a>

## t = 7, n = 10, f = 6, row = 5, format = 65, key = rated, spare = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-row5-format65-key-rated-spare3"></a>accept | 0.0492 | 0.0452 | 0.0522 | mean | 8199 |
| <a id="attempts-t7-n10-f6-row5-format65-key-rated-spare3"></a>attempts | 27.3 | 23.7 | 31.4 | mean | 300 |
| <a id="bytes-later-t7-n10-f6-row5-format65-key-rated-spare3"></a>bytes-later | 52.4 kB | 45.6 kB | 59.6 kB | mean | 300 |
| <a id="bytes-offline-t7-n10-f6-row5-format65-key-rated-spare3"></a>bytes-offline | 23.7 kB | 20.5 kB | 26.3 kB | mean | 300 |
| <a id="bytes-online-t7-n10-f6-row5-format65-key-rated-spare3"></a>bytes-online | 28.7 kB | 25.1 kB | 36 kB | mean | 300 |
| <a id="coordinator-bytes-later-t7-n10-f6-row5-format65-key-rated-spare3"></a>coordinator-bytes-later | 379 kB | 329 kB | 435 kB | mean | 300 |
| <a id="coordinator-bytes-offline-t7-n10-f6-row5-format65-key-rated-spare3"></a>coordinator-bytes-offline | 169 kB | 146 kB | 187 kB | mean | 300 |
| <a id="coordinator-bytes-online-t7-n10-f6-row5-format65-key-rated-spare3"></a>coordinator-bytes-online | 211 kB | 183 kB | 267 kB | mean | 300 |
| <a id="cpu-coordinator-t7-n10-f6-row5-format65-key-rated-spare3"></a>cpu-coordinator | 421 ms | 404 ms | 426 ms | median | 300 |
| <a id="cpu-coordinator-offline-t7-n10-f6-row5-format65-key-rated-spare3"></a>cpu-coordinator-offline | 180 ms | 171 ms | 197 ms | median | 300 |
| <a id="cpu-coordinator-online-t7-n10-f6-row5-format65-key-rated-spare3"></a>cpu-coordinator-online | 226 ms | 224 ms | 233 ms | median | 300 |
| <a id="cpu-party-t7-n10-f6-row5-format65-key-rated-spare3"></a>cpu-party | 89 ms | 87.2 ms | 89.6 ms | median | 300 |
| <a id="cpu-party-mean-t7-n10-f6-row5-format65-key-rated-spare3"></a>cpu-party-mean | 88.3 ms | 85.4 ms | 88.5 ms | median | 300 |
| <a id="cpu-party-mean-offline-t7-n10-f6-row5-format65-key-rated-spare3"></a>cpu-party-mean-offline | 13 ms | 12.6 ms | 14.3 ms | median | 300 |
| <a id="cpu-party-mean-online-t7-n10-f6-row5-format65-key-rated-spare3"></a>cpu-party-mean-online | 73.6 ms | 72.9 ms | 74 ms | median | 300 |
| <a id="cpu-party-offline-t7-n10-f6-row5-format65-key-rated-spare3"></a>cpu-party-offline | 13.3 ms | 13 ms | 14.5 ms | median | 300 |
| <a id="cpu-party-online-t7-n10-f6-row5-format65-key-rated-spare3"></a>cpu-party-online | 74.5 ms | 74.2 ms | 74.6 ms | median | 300 |
| <a id="in-bytes-later-t7-n10-f6-row5-format65-key-rated-spare3"></a>in-bytes-later | 54.2 kB | 47 kB | 62.2 kB | mean | 300 |
| <a id="in-bytes-offline-t7-n10-f6-row5-format65-key-rated-spare3"></a>in-bytes-offline | 24.1 kB | 20.8 kB | 26.7 kB | mean | 300 |
| <a id="in-bytes-online-t7-n10-f6-row5-format65-key-rated-spare3"></a>in-bytes-online | 30.1 kB | 26.1 kB | 38.1 kB | mean | 300 |
| <a id="past-stock-t7-n10-f6-row5-format65-key-rated-spare3"></a>past-stock | 0.267 | 0.133 | 0.417 | mean | 300 |
| <a id="responses-t7-n10-f6-row5-format65-key-rated-spare3"></a>responses | 1.15 | 1.07 | 1.18 | mean | 300 |
| <a id="rounds-offline-t7-n10-f6-row5-format65-key-rated-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 275 |
| <a id="rounds-online-t7-n10-f6-row5-format65-key-rated-spare3"></a>rounds-online | 8.29 | 7.37 | 9.55 | mean | 300 |
| <a id="rounds-online-p90-t7-n10-f6-row5-format65-key-rated-spare3"></a>rounds-online-p90 | 19 | 5.5 | 56 | p90 | 300 |
| <a id="sessions-t7-n10-f6-row5-format65-key-rated-spare3"></a>sessions | 3.04 | 2.63 | 3.48 | mean | 300 |
| <a id="stock-mean-t7-n10-f6-row5-format65-key-rated-spare3"></a>stock-mean | 3.13 | 3 | 3.35 | mean | 300 |
| <a id="stock-most-t7-n10-f6-row5-format65-key-rated-spare3"></a>stock-most | 8 | 8 | 8 | mean | 1 |
| <a id="store-t7-n10-f6-row5-format65-key-rated-spare3"></a>store | 716 kB | 716 kB | 716 kB | mean | 5 |
| <a id="store-pool-t7-n10-f6-row5-format65-key-rated-spare3"></a>store-pool | 860 kB | 823 kB | 919 kB | mean | 300 |
| <a id="waits-t7-n10-f6-row5-format65-key-rated-spare3"></a>waits | 0.0667 | 0 | 0.117 | mean | 300 |
| <a id="wall-t7-n10-f6-row5-format65-key-rated-spare3"></a>wall | 518 ms | 498 ms | 523 ms | median | 300 |
| <a id="wall-offline-t7-n10-f6-row5-format65-key-rated-spare3"></a>wall-offline | 194 ms | 186 ms | 213 ms | median | 300 |
| <a id="wall-online-t7-n10-f6-row5-format65-key-rated-spare3"></a>wall-online | 305 ms | 304 ms | 312 ms | median | 300 |
| <a id="wall-online-p90-t7-n10-f6-row5-format65-key-rated-spare3"></a>wall-online-p90 | 894 ms | 88.6 ms | 2.94 s | p90 | 300 |

<a id="t7-n10-f6-row5-format65-key-rated"></a>

## t = 7, n = 10, f = 6, row = 5, format = 65, key = rated

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="file-bytes-t7-n10-f6-row5-format65-key-rated"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-row5-format65-key-rated"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-row5-format65-key-rated"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-load-t7-n10-f6-row5-format65-key-rated"></a>wall-load | 66 ms | 65.6 ms | 66.1 ms | median | 5 |
| <a id="wall-make-t7-n10-f6-row5-format65-key-rated"></a>wall-make | 48.6 s | 48.6 s | 48.6 s | median | 1 |
| <a id="wall-new-set-t7-n10-f6-row5-format65-key-rated"></a>wall-new-set | 6.97 ms | 6.9 ms | 6.98 ms | median | 5 |

<a id="t13-n13-f12-row2-format65-key-rated-check-short"></a>

## t = 13, n = 13, f = 12, row = 2, format = 65, key = rated, check = short

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t13-n13-f12-row2-format65-key-rated-check-short"></a>bytes-keygen | 37.2 kB | 37.2 kB | 37.2 kB | mean | 6 |
| <a id="coordinator-bytes-keygen-t13-n13-f12-row2-format65-key-rated-check-short"></a>coordinator-bytes-keygen | 12.3 MB | 12.3 MB | 12.3 MB | mean | 6 |
| <a id="cpu-coordinator-keygen-t13-n13-f12-row2-format65-key-rated-check-short"></a>cpu-coordinator-keygen | 13.3 ms | 12.8 ms | 13.6 ms | median | 6 |
| <a id="cpu-party-keygen-t13-n13-f12-row2-format65-key-rated-check-short"></a>cpu-party-keygen | 47.1 ms | 46.1 ms | 49.8 ms | median | 6 |
| <a id="cpu-party-mean-keygen-t13-n13-f12-row2-format65-key-rated-check-short"></a>cpu-party-mean-keygen | 45.4 ms | 44.9 ms | 46.4 ms | median | 6 |
| <a id="in-bytes-keygen-t13-n13-f12-row2-format65-key-rated-check-short"></a>in-bytes-keygen | 959 kB | 959 kB | 959 kB | mean | 6 |
| <a id="rounds-keygen-t13-n13-f12-row2-format65-key-rated-check-short"></a>rounds-keygen | 5 | 5 | 5 | mean | 6 |
| <a id="wall-keygen-t13-n13-f12-row2-format65-key-rated-check-short"></a>wall-keygen | 64.2 ms | 62.3 ms | 66.6 ms | median | 6 |

<a id="t13-n13-f12-row2-format65-key-rated-check-whole-spare0"></a>

## t = 13, n = 13, f = 12, row = 2, format = 65, key = rated, check = whole, spare = 0

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n13-f12-row2-format65-key-rated-check-whole-spare0"></a>bytes-first | 473 kB | 253 kB | 884 kB | mean | 12 |
| <a id="in-bytes-first-t13-n13-f12-row2-format65-key-rated-check-whole-spare0"></a>in-bytes-first | 473 kB | 257 kB | 871 kB | mean | 12 |
| <a id="rounds-first-t13-n13-f12-row2-format65-key-rated-check-whole-spare0"></a>rounds-first | 16.2 | 9 | 27 | mean | 12 |
| <a id="waits-first-t13-n13-f12-row2-format65-key-rated-check-whole-spare0"></a>waits-first | 0.667 | 0 | 3 | mean | 12 |

<a id="t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>

## t = 13, n = 13, f = 12, row = 2, format = 65, key = rated, check = whole, spare = 3

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>accept | 0.00885 | 0.00885 | 0.00885 | mean | 43520 |
| <a id="attempts-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>attempts | 181 | 181 | 181 | mean | 240 |
| <a id="bytes-later-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>bytes-later | 337 kB | 337 kB | 337 kB | mean | 240 |
| <a id="bytes-offline-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>bytes-offline | 199 kB | 199 kB | 199 kB | mean | 240 |
| <a id="bytes-online-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>bytes-online | 138 kB | 138 kB | 138 kB | mean | 240 |
| <a id="coordinator-bytes-later-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>coordinator-bytes-later | 4.45 MB | 4.45 MB | 4.45 MB | mean | 240 |
| <a id="coordinator-bytes-offline-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>coordinator-bytes-offline | 2.47 MB | 2.47 MB | 2.47 MB | mean | 240 |
| <a id="coordinator-bytes-online-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>coordinator-bytes-online | 1.98 MB | 1.98 MB | 1.98 MB | mean | 240 |
| <a id="cpu-coordinator-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>cpu-coordinator | 2.85 s | 2.85 s | 2.85 s | median | 240 |
| <a id="cpu-coordinator-offline-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>cpu-coordinator-offline | 1.55 s | 1.55 s | 1.55 s | median | 240 |
| <a id="cpu-coordinator-online-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>cpu-coordinator-online | 1.3 s | 1.3 s | 1.3 s | median | 240 |
| <a id="cpu-party-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>cpu-party | 570 ms | 570 ms | 570 ms | median | 240 |
| <a id="cpu-party-mean-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>cpu-party-mean | 567 ms | 567 ms | 567 ms | median | 240 |
| <a id="cpu-party-mean-offline-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>cpu-party-mean-offline | 98.8 ms | 98.8 ms | 98.8 ms | median | 240 |
| <a id="cpu-party-mean-online-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>cpu-party-mean-online | 469 ms | 469 ms | 469 ms | median | 240 |
| <a id="cpu-party-offline-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>cpu-party-offline | 99.4 ms | 99.4 ms | 99.4 ms | median | 240 |
| <a id="cpu-party-online-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>cpu-party-online | 473 ms | 473 ms | 473 ms | median | 240 |
| <a id="in-bytes-later-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>in-bytes-later | 342 kB | 342 kB | 342 kB | mean | 240 |
| <a id="in-bytes-offline-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>in-bytes-offline | 190 kB | 190 kB | 190 kB | mean | 240 |
| <a id="in-bytes-online-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>in-bytes-online | 152 kB | 152 kB | 152 kB | mean | 240 |
| <a id="past-stock-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>past-stock | 0.25 | 0.25 | 0.25 | mean | 240 |
| <a id="responses-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>responses | 1.28 | 1.28 | 1.28 | mean | 240 |
| <a id="rounds-offline-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 238 |
| <a id="rounds-online-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>rounds-online | 7.25 | 7.25 | 7.25 | mean | 240 |
| <a id="rounds-online-p90-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>rounds-online-p90 | 15.1 | 5 | 41 | p90 | 240 |
| <a id="sessions-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>sessions | 2.67 | 2.67 | 2.67 | mean | 240 |
| <a id="stock-mean-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>stock-mean | 3.01 | 3.01 | 3.01 | mean | 240 |
| <a id="stock-most-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>stock-most | 5 | 5 | 5 | mean | 1 |
| <a id="store-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>store | 783 kB | 783 kB | 783 kB | mean | 1 |
| <a id="store-pool-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>store-pool | 5.67 MB | 5.67 MB | 5.67 MB | mean | 240 |
| <a id="waits-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>waits | 0.00833 | 0.00833 | 0.00833 | mean | 240 |
| <a id="wall-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>wall | 3.45 s | 3.45 s | 3.45 s | median | 240 |
| <a id="wall-offline-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>wall-offline | 1.66 s | 1.66 s | 1.66 s | median | 240 |
| <a id="wall-online-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>wall-online | 1.79 s | 1.79 s | 1.79 s | median | 240 |
| <a id="wall-online-p90-t13-n13-f12-row2-format65-key-rated-check-whole-spare3"></a>wall-online-p90 | 4.43 s | 594 ms | 15.4 s | p90 | 240 |

<a id="t13-n13-f12-row2-format65-key-rated-check-whole"></a>

## t = 13, n = 13, f = 12, row = 2, format = 65, key = rated, check = whole

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t13-n13-f12-row2-format65-key-rated-check-whole"></a>bytes-keygen | 37.2 kB | 37.2 kB | 37.2 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t13-n13-f12-row2-format65-key-rated-check-whole"></a>coordinator-bytes-keygen | 12.3 MB | 12.3 MB | 12.3 MB | mean | 1 |
| <a id="cpu-coordinator-keygen-t13-n13-f12-row2-format65-key-rated-check-whole"></a>cpu-coordinator-keygen | 13.4 ms | 13.4 ms | 13.4 ms | median | 1 |
| <a id="cpu-party-keygen-t13-n13-f12-row2-format65-key-rated-check-whole"></a>cpu-party-keygen | 14,155 s | 14,155 s | 14,155 s | median | 1 |
| <a id="cpu-party-mean-keygen-t13-n13-f12-row2-format65-key-rated-check-whole"></a>cpu-party-mean-keygen | 13,536 s | 13,536 s | 13,536 s | median | 1 |
| <a id="file-bytes-t13-n13-f12-row2-format65-key-rated-check-whole"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="in-bytes-keygen-t13-n13-f12-row2-format65-key-rated-check-whole"></a>in-bytes-keygen | 959 kB | 959 kB | 959 kB | mean | 1 |
| <a id="rounds-keygen-t13-n13-f12-row2-format65-key-rated-check-whole"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="verify-bytes-t13-n13-f12-row2-format65-key-rated-check-whole"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n13-f12-row2-format65-key-rated-check-whole"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-load-t13-n13-f12-row2-format65-key-rated-check-whole"></a>wall-load | 10.3 ms | 10.3 ms | 10.3 ms | median | 1 |
| <a id="wall-make-t13-n13-f12-row2-format65-key-rated-check-whole"></a>wall-make | 48.8 s | 48.8 s | 48.8 s | median | 1 |

<a id="t13-n13-f12-row2-format65-key-rated-run-one-run-of-the-key-check-projected-from-a-part"></a>

## t = 13, n = 13, f = 12, row = 2, format = 65, key = rated, run = one run of the key check, projected from a part

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-party-keygen-t13-n13-f12-row2-format65-key-rated-run-one-run-of-the-key-check-projected-from-a-part"></a>cpu-party-keygen | 13,385 s | 13,385 s | 13,385 s | median | 1 |

<a id="t13-n13-f12-row2-format65-key-rated-spare0"></a>

## t = 13, n = 13, f = 12, row = 2, format = 65, key = rated, spare = 0

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n13-f12-row2-format65-key-rated-spare0"></a>bytes-first | 452 kB | 253 kB | 1.14 MB | mean | 12 |
| <a id="in-bytes-first-t13-n13-f12-row2-format65-key-rated-spare0"></a>in-bytes-first | 451 kB | 256 kB | 1.11 MB | mean | 12 |
| <a id="rounds-first-t13-n13-f12-row2-format65-key-rated-spare0"></a>rounds-first | 15.4 | 9 | 27 | mean | 12 |
| <a id="waits-first-t13-n13-f12-row2-format65-key-rated-spare0"></a>waits-first | 0.667 | 0 | 4 | mean | 12 |

<a id="t13-n13-f12-row2-format65-key-rated-spare3"></a>

## t = 13, n = 13, f = 12, row = 2, format = 65, key = rated, spare = 3

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n13-f12-row2-format65-key-rated-spare3"></a>accept | 0.0088 | 0.00777 | 0.0097 | mean | 43044 |
| <a id="attempts-t13-n13-f12-row2-format65-key-rated-spare3"></a>attempts | 179 | 153 | 196 | mean | 240 |
| <a id="bytes-later-t13-n13-f12-row2-format65-key-rated-spare3"></a>bytes-later | 334 kB | 285 kB | 363 kB | mean | 240 |
| <a id="bytes-offline-t13-n13-f12-row2-format65-key-rated-spare3"></a>bytes-offline | 202 kB | 197 kB | 206 kB | mean | 240 |
| <a id="bytes-online-t13-n13-f12-row2-format65-key-rated-spare3"></a>bytes-online | 132 kB | 84.9 kB | 160 kB | mean | 240 |
| <a id="coordinator-bytes-later-t13-n13-f12-row2-format65-key-rated-spare3"></a>coordinator-bytes-later | 4.4 MB | 3.75 MB | 4.8 MB | mean | 240 |
| <a id="coordinator-bytes-offline-t13-n13-f12-row2-format65-key-rated-spare3"></a>coordinator-bytes-offline | 2.5 MB | 2.44 MB | 2.55 MB | mean | 240 |
| <a id="coordinator-bytes-online-t13-n13-f12-row2-format65-key-rated-spare3"></a>coordinator-bytes-online | 1.9 MB | 1.28 MB | 2.28 MB | mean | 240 |
| <a id="cpu-coordinator-t13-n13-f12-row2-format65-key-rated-spare3"></a>cpu-coordinator | 2.89 s | 2.62 s | 3.01 s | median | 240 |
| <a id="cpu-coordinator-offline-t13-n13-f12-row2-format65-key-rated-spare3"></a>cpu-coordinator-offline | 1.52 s | 1.5 s | 1.52 s | median | 240 |
| <a id="cpu-coordinator-online-t13-n13-f12-row2-format65-key-rated-spare3"></a>cpu-coordinator-online | 1.36 s | 1.15 s | 1.49 s | median | 240 |
| <a id="cpu-party-t13-n13-f12-row2-format65-key-rated-spare3"></a>cpu-party | 588 ms | 532 ms | 613 ms | median | 240 |
| <a id="cpu-party-mean-t13-n13-f12-row2-format65-key-rated-spare3"></a>cpu-party-mean | 585 ms | 529 ms | 609 ms | median | 240 |
| <a id="cpu-party-mean-offline-t13-n13-f12-row2-format65-key-rated-spare3"></a>cpu-party-mean-offline | 101 ms | 101 ms | 103 ms | median | 240 |
| <a id="cpu-party-mean-online-t13-n13-f12-row2-format65-key-rated-spare3"></a>cpu-party-mean-online | 482 ms | 431 ms | 508 ms | median | 240 |
| <a id="cpu-party-offline-t13-n13-f12-row2-format65-key-rated-spare3"></a>cpu-party-offline | 103 ms | 102 ms | 104 ms | median | 240 |
| <a id="cpu-party-online-t13-n13-f12-row2-format65-key-rated-spare3"></a>cpu-party-online | 486 ms | 434 ms | 512 ms | median | 240 |
| <a id="in-bytes-later-t13-n13-f12-row2-format65-key-rated-spare3"></a>in-bytes-later | 338 kB | 289 kB | 369 kB | mean | 240 |
| <a id="in-bytes-offline-t13-n13-f12-row2-format65-key-rated-spare3"></a>in-bytes-offline | 192 kB | 188 kB | 196 kB | mean | 240 |
| <a id="in-bytes-online-t13-n13-f12-row2-format65-key-rated-spare3"></a>in-bytes-online | 146 kB | 98.2 kB | 175 kB | mean | 240 |
| <a id="past-stock-t13-n13-f12-row2-format65-key-rated-spare3"></a>past-stock | 0.221 | 0.125 | 0.275 | mean | 240 |
| <a id="responses-t13-n13-f12-row2-format65-key-rated-spare3"></a>responses | 1.25 | 1.1 | 1.38 | mean | 240 |
| <a id="rounds-offline-t13-n13-f12-row2-format65-key-rated-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 240 |
| <a id="rounds-online-t13-n13-f12-row2-format65-key-rated-spare3"></a>rounds-online | 7.08 | 5.97 | 7.8 | mean | 240 |
| <a id="rounds-online-p90-t13-n13-f12-row2-format65-key-rated-spare3"></a>rounds-online-p90 | 13.3 | 5 | 45 | p90 | 240 |
| <a id="sessions-t13-n13-f12-row2-format65-key-rated-spare3"></a>sessions | 2.64 | 2.25 | 2.88 | mean | 240 |
| <a id="stock-mean-t13-n13-f12-row2-format65-key-rated-spare3"></a>stock-mean | 3 | 3 | 3 | mean | 240 |
| <a id="stock-most-t13-n13-f12-row2-format65-key-rated-spare3"></a>stock-most | 3 | 3 | 3 | mean | 1 |
| <a id="store-t13-n13-f12-row2-format65-key-rated-spare3"></a>store | 783 kB | 783 kB | 783 kB | mean | 6 |
| <a id="store-pool-t13-n13-f12-row2-format65-key-rated-spare3"></a>store-pool | 5.63 MB | 5.62 MB | 5.63 MB | mean | 240 |
| <a id="waits-t13-n13-f12-row2-format65-key-rated-spare3"></a>waits | 0 | 0 | 0 | mean | 240 |
| <a id="wall-t13-n13-f12-row2-format65-key-rated-spare3"></a>wall | 3.5 s | 3.17 s | 3.66 s | median | 240 |
| <a id="wall-offline-t13-n13-f12-row2-format65-key-rated-spare3"></a>wall-offline | 1.63 s | 1.61 s | 1.63 s | median | 240 |
| <a id="wall-online-t13-n13-f12-row2-format65-key-rated-spare3"></a>wall-online | 1.86 s | 1.6 s | 2.02 s | median | 240 |
| <a id="wall-online-p90-t13-n13-f12-row2-format65-key-rated-spare3"></a>wall-online-p90 | 4.63 s | 612 ms | 17.1 s | p90 | 240 |

<a id="t13-n13-f12-row2-format65-key-rated"></a>

## t = 13, n = 13, f = 12, row = 2, format = 65, key = rated

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="file-bytes-t13-n13-f12-row2-format65-key-rated"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="verify-bytes-t13-n13-f12-row2-format65-key-rated"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n13-f12-row2-format65-key-rated"></a>verify-time | 202 µs | 202 µs | 203 µs | median | 992 |
| <a id="wall-load-t13-n13-f12-row2-format65-key-rated"></a>wall-load | 10.5 ms | 10.4 ms | 10.7 ms | median | 6 |
| <a id="wall-make-t13-n13-f12-row2-format65-key-rated"></a>wall-make | 48.2 s | 48.2 s | 48.2 s | median | 1 |

<a id="t17-n17-f16-row10-format87-key-narrower-check-short"></a>

## t = 17, n = 17, f = 16, row = 10, format = 87, key = narrower, check = short

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n17-f16-row10-format87-key-narrower-check-short"></a>bytes-keygen | 45.8 kB | 45.8 kB | 45.8 kB | mean | 5 |
| <a id="coordinator-bytes-keygen-t17-n17-f16-row10-format87-key-narrower-check-short"></a>coordinator-bytes-keygen | 18.9 MB | 18.9 MB | 18.9 MB | mean | 5 |
| <a id="cpu-coordinator-keygen-t17-n17-f16-row10-format87-key-narrower-check-short"></a>cpu-coordinator-keygen | 16.2 ms | 15.9 ms | 16.3 ms | median | 5 |
| <a id="cpu-party-keygen-t17-n17-f16-row10-format87-key-narrower-check-short"></a>cpu-party-keygen | 50.4 ms | 50.1 ms | 51.3 ms | median | 5 |
| <a id="cpu-party-mean-keygen-t17-n17-f16-row10-format87-key-narrower-check-short"></a>cpu-party-mean-keygen | 47.4 ms | 47.3 ms | 48.3 ms | median | 5 |
| <a id="in-bytes-keygen-t17-n17-f16-row10-format87-key-narrower-check-short"></a>in-bytes-keygen | 1.12 MB | 1.12 MB | 1.12 MB | mean | 5 |
| <a id="rounds-keygen-t17-n17-f16-row10-format87-key-narrower-check-short"></a>rounds-keygen | 5 | 5 | 5 | mean | 5 |
| <a id="wall-keygen-t17-n17-f16-row10-format87-key-narrower-check-short"></a>wall-keygen | 69.8 ms | 69 ms | 71.4 ms | median | 5 |

<a id="t17-n17-f16-row9-format87-key-wider-check-short"></a>

## t = 17, n = 17, f = 16, row = 9, format = 87, key = wider, check = short

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n17-f16-row9-format87-key-wider-check-short"></a>bytes-keygen | 45.8 kB | 45.8 kB | 45.8 kB | mean | 5 |
| <a id="coordinator-bytes-keygen-t17-n17-f16-row9-format87-key-wider-check-short"></a>coordinator-bytes-keygen | 18.9 MB | 18.9 MB | 18.9 MB | mean | 5 |
| <a id="cpu-coordinator-keygen-t17-n17-f16-row9-format87-key-wider-check-short"></a>cpu-coordinator-keygen | 15.7 ms | 15.7 ms | 15.8 ms | median | 5 |
| <a id="cpu-party-keygen-t17-n17-f16-row9-format87-key-wider-check-short"></a>cpu-party-keygen | 53.6 ms | 53.4 ms | 72.1 ms | median | 5 |
| <a id="cpu-party-mean-keygen-t17-n17-f16-row9-format87-key-wider-check-short"></a>cpu-party-mean-keygen | 51.6 ms | 51.4 ms | 51.7 ms | median | 5 |
| <a id="in-bytes-keygen-t17-n17-f16-row9-format87-key-wider-check-short"></a>in-bytes-keygen | 1.12 MB | 1.12 MB | 1.12 MB | mean | 5 |
| <a id="rounds-keygen-t17-n17-f16-row9-format87-key-wider-check-short"></a>rounds-keygen | 5 | 5 | 5 | mean | 5 |
| <a id="wall-keygen-t17-n17-f16-row9-format87-key-wider-check-short"></a>wall-keygen | 74.4 ms | 73.6 ms | 92.3 ms | median | 5 |

<a id="t17-n17-f16-row10-format87-key-narrower-check-whole-spare0"></a>

## t = 17, n = 17, f = 16, row = 10, format = 87, key = narrower, check = whole, spare = 0

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n17-f16-row10-format87-key-narrower-check-whole-spare0"></a>bytes-first | 47.3 kB | 29.8 kB | 112 kB | mean | 30 |
| <a id="in-bytes-first-t17-n17-f16-row10-format87-key-narrower-check-whole-spare0"></a>in-bytes-first | 54.4 kB | 33.7 kB | 135 kB | mean | 30 |
| <a id="rounds-first-t17-n17-f16-row10-format87-key-narrower-check-whole-spare0"></a>rounds-first | 15.3 | 9 | 42 | mean | 30 |
| <a id="waits-first-t17-n17-f16-row10-format87-key-narrower-check-whole-spare0"></a>waits-first | 0.367 | 0 | 2 | mean | 30 |

<a id="t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>

## t = 17, n = 17, f = 16, row = 10, format = 87, key = narrower, check = whole, spare = 3

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>accept | 0.0979 | 0.0979 | 0.0979 | mean | 4035 |
| <a id="attempts-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>attempts | 13.4 | 13.4 | 13.4 | mean | 300 |
| <a id="bytes-later-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>bytes-later | 39.3 kB | 39.3 kB | 39.3 kB | mean | 300 |
| <a id="bytes-offline-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>bytes-offline | 20.8 kB | 20.8 kB | 20.8 kB | mean | 300 |
| <a id="bytes-online-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>bytes-online | 18.5 kB | 18.5 kB | 18.5 kB | mean | 300 |
| <a id="coordinator-bytes-later-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>coordinator-bytes-later | 774 kB | 774 kB | 774 kB | mean | 300 |
| <a id="coordinator-bytes-offline-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>coordinator-bytes-offline | 408 kB | 408 kB | 408 kB | mean | 300 |
| <a id="coordinator-bytes-online-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>coordinator-bytes-online | 366 kB | 366 kB | 366 kB | mean | 300 |
| <a id="cpu-coordinator-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>cpu-coordinator | 223 ms | 223 ms | 223 ms | median | 300 |
| <a id="cpu-coordinator-offline-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>cpu-coordinator-offline | 134 ms | 134 ms | 134 ms | median | 300 |
| <a id="cpu-coordinator-online-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>cpu-coordinator-online | 89.2 ms | 89.2 ms | 89.2 ms | median | 300 |
| <a id="cpu-party-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>cpu-party | 50.3 ms | 50.3 ms | 50.3 ms | median | 300 |
| <a id="cpu-party-mean-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>cpu-party-mean | 49.5 ms | 49.5 ms | 49.5 ms | median | 300 |
| <a id="cpu-party-mean-offline-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>cpu-party-mean-offline | 25.6 ms | 25.6 ms | 25.6 ms | median | 300 |
| <a id="cpu-party-mean-online-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>cpu-party-mean-online | 23.9 ms | 23.9 ms | 23.9 ms | median | 300 |
| <a id="cpu-party-offline-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>cpu-party-offline | 26.4 ms | 26.4 ms | 26.4 ms | median | 300 |
| <a id="cpu-party-online-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>cpu-party-online | 24.4 ms | 24.4 ms | 24.4 ms | median | 300 |
| <a id="in-bytes-later-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>in-bytes-later | 45.5 kB | 45.5 kB | 45.5 kB | mean | 300 |
| <a id="in-bytes-offline-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>in-bytes-offline | 24 kB | 24 kB | 24 kB | mean | 300 |
| <a id="in-bytes-online-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>in-bytes-online | 21.5 kB | 21.5 kB | 21.5 kB | mean | 300 |
| <a id="past-stock-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>past-stock | 0.243 | 0.243 | 0.243 | mean | 300 |
| <a id="responses-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>responses | 1.1 | 1.1 | 1.1 | mean | 300 |
| <a id="rounds-offline-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 300 |
| <a id="rounds-online-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>rounds-online | 7.12 | 7.12 | 7.12 | mean | 300 |
| <a id="rounds-online-p90-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>rounds-online-p90 | 16 | 5 | 49 | p90 | 300 |
| <a id="sessions-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>sessions | 2.69 | 2.69 | 2.69 | mean | 300 |
| <a id="stock-mean-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>stock-mean | 3 | 3 | 3 | mean | 300 |
| <a id="stock-most-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>stock-most | 3 | 3 | 3 | mean | 1 |
| <a id="store-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>store | 863 kB | 863 kB | 863 kB | mean | 1 |
| <a id="store-pool-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>store-pool | 676 kB | 676 kB | 676 kB | mean | 300 |
| <a id="waits-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>waits | 0 | 0 | 0 | mean | 300 |
| <a id="wall-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>wall | 299 ms | 299 ms | 299 ms | median | 300 |
| <a id="wall-offline-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>wall-offline | 173 ms | 173 ms | 173 ms | median | 300 |
| <a id="wall-online-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>wall-online | 126 ms | 126 ms | 126 ms | median | 300 |
| <a id="wall-online-p90-t17-n17-f16-row10-format87-key-narrower-check-whole-spare3"></a>wall-online-p90 | 439 ms | 11 ms | 1.61 s | p90 | 300 |

<a id="t17-n17-f16-row10-format87-key-narrower-check-whole"></a>

## t = 17, n = 17, f = 16, row = 10, format = 87, key = narrower, check = whole

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n17-f16-row10-format87-key-narrower-check-whole"></a>bytes-keygen | 45.8 kB | 45.8 kB | 45.8 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t17-n17-f16-row10-format87-key-narrower-check-whole"></a>coordinator-bytes-keygen | 18.9 MB | 18.9 MB | 18.9 MB | mean | 1 |
| <a id="cpu-coordinator-keygen-t17-n17-f16-row10-format87-key-narrower-check-whole"></a>cpu-coordinator-keygen | 17.4 ms | 17.4 ms | 17.4 ms | median | 1 |
| <a id="cpu-party-keygen-t17-n17-f16-row10-format87-key-narrower-check-whole"></a>cpu-party-keygen | 3,354 s | 3,354 s | 3,354 s | median | 1 |
| <a id="cpu-party-mean-keygen-t17-n17-f16-row10-format87-key-narrower-check-whole"></a>cpu-party-mean-keygen | 1,748 s | 1,748 s | 1,748 s | median | 1 |
| <a id="file-bytes-t17-n17-f16-row10-format87-key-narrower-check-whole"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="in-bytes-keygen-t17-n17-f16-row10-format87-key-narrower-check-whole"></a>in-bytes-keygen | 1.12 MB | 1.12 MB | 1.12 MB | mean | 1 |
| <a id="rounds-keygen-t17-n17-f16-row10-format87-key-narrower-check-whole"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="verify-bytes-t17-n17-f16-row10-format87-key-narrower-check-whole"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n17-f16-row10-format87-key-narrower-check-whole"></a>verify-time | 317 µs | 316 µs | 318 µs | median | 496 |
| <a id="wall-load-t17-n17-f16-row10-format87-key-narrower-check-whole"></a>wall-load | 10.1 ms | 10.1 ms | 10.1 ms | median | 1 |
| <a id="wall-make-t17-n17-f16-row10-format87-key-narrower-check-whole"></a>wall-make | 49.2 s | 49.2 s | 49.2 s | median | 1 |

<a id="t17-n17-f16-row9-format87-key-wider-check-whole-spare0"></a>

## t = 17, n = 17, f = 16, row = 9, format = 87, key = wider, check = whole, spare = 0

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n17-f16-row9-format87-key-wider-check-whole-spare0"></a>bytes-first | 153 kB | 95.6 kB | 222 kB | mean | 20 |
| <a id="in-bytes-first-t17-n17-f16-row9-format87-key-wider-check-whole-spare0"></a>in-bytes-first | 159 kB | 104 kB | 241 kB | mean | 20 |
| <a id="rounds-first-t17-n17-f16-row9-format87-key-wider-check-whole-spare0"></a>rounds-first | 16.2 | 9 | 37 | mean | 20 |
| <a id="waits-first-t17-n17-f16-row9-format87-key-wider-check-whole-spare0"></a>waits-first | 0.8 | 0 | 2 | mean | 20 |

<a id="t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>

## t = 17, n = 17, f = 16, row = 9, format = 87, key = wider, check = whole, spare = 3

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>accept | 0.0405 | 0.0405 | 0.0405 | mean | 10488 |
| <a id="attempts-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>attempts | 35 | 35 | 35 | mean | 300 |
| <a id="bytes-later-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>bytes-later | 94 kB | 94 kB | 94 kB | mean | 300 |
| <a id="bytes-offline-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>bytes-offline | 46.1 kB | 46.1 kB | 46.1 kB | mean | 300 |
| <a id="bytes-online-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>bytes-online | 47.9 kB | 47.9 kB | 47.9 kB | mean | 300 |
| <a id="coordinator-bytes-later-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>coordinator-bytes-later | 1.71 MB | 1.71 MB | 1.71 MB | mean | 300 |
| <a id="coordinator-bytes-offline-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>coordinator-bytes-offline | 793 kB | 793 kB | 793 kB | mean | 300 |
| <a id="coordinator-bytes-online-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>coordinator-bytes-online | 918 kB | 918 kB | 918 kB | mean | 300 |
| <a id="cpu-coordinator-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>cpu-coordinator | 621 ms | 621 ms | 621 ms | median | 300 |
| <a id="cpu-coordinator-offline-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>cpu-coordinator-offline | 288 ms | 288 ms | 288 ms | median | 300 |
| <a id="cpu-coordinator-online-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>cpu-coordinator-online | 333 ms | 333 ms | 333 ms | median | 300 |
| <a id="cpu-party-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>cpu-party | 179 ms | 179 ms | 179 ms | median | 300 |
| <a id="cpu-party-mean-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>cpu-party-mean | 178 ms | 178 ms | 178 ms | median | 300 |
| <a id="cpu-party-mean-offline-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>cpu-party-mean-offline | 55.6 ms | 55.6 ms | 55.6 ms | median | 300 |
| <a id="cpu-party-mean-online-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>cpu-party-mean-online | 123 ms | 123 ms | 123 ms | median | 300 |
| <a id="cpu-party-offline-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>cpu-party-offline | 56.4 ms | 56.4 ms | 56.4 ms | median | 300 |
| <a id="cpu-party-online-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>cpu-party-online | 123 ms | 123 ms | 123 ms | median | 300 |
| <a id="in-bytes-later-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>in-bytes-later | 101 kB | 101 kB | 101 kB | mean | 300 |
| <a id="in-bytes-offline-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>in-bytes-offline | 46.6 kB | 46.6 kB | 46.6 kB | mean | 300 |
| <a id="in-bytes-online-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>in-bytes-online | 54 kB | 54 kB | 54 kB | mean | 300 |
| <a id="past-stock-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>past-stock | 0.247 | 0.247 | 0.247 | mean | 300 |
| <a id="responses-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>responses | 1.22 | 1.22 | 1.22 | mean | 300 |
| <a id="rounds-offline-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 281 |
| <a id="rounds-online-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>rounds-online | 7.97 | 7.97 | 7.97 | mean | 300 |
| <a id="rounds-online-p90-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>rounds-online-p90 | 16 | 5 | 50 | p90 | 300 |
| <a id="sessions-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>sessions | 2.91 | 2.91 | 2.91 | mean | 300 |
| <a id="stock-mean-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>stock-mean | 3.28 | 3.28 | 3.28 | mean | 300 |
| <a id="stock-most-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>stock-most | 12 | 12 | 12 | mean | 1 |
| <a id="store-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>store | 863 kB | 863 kB | 863 kB | mean | 1 |
| <a id="store-pool-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>store-pool | 1.57 MB | 1.57 MB | 1.57 MB | mean | 300 |
| <a id="waits-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>waits | 0.06 | 0.06 | 0.06 | mean | 300 |
| <a id="wall-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>wall | 841 ms | 841 ms | 841 ms | median | 300 |
| <a id="wall-offline-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>wall-offline | 361 ms | 361 ms | 361 ms | median | 300 |
| <a id="wall-online-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>wall-online | 480 ms | 480 ms | 480 ms | median | 300 |
| <a id="wall-online-p90-t17-n17-f16-row9-format87-key-wider-check-whole-spare3"></a>wall-online-p90 | 1.33 s | 100 ms | 4.49 s | p90 | 300 |

<a id="t17-n17-f16-row9-format87-key-wider-check-whole"></a>

## t = 17, n = 17, f = 16, row = 9, format = 87, key = wider, check = whole

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n17-f16-row9-format87-key-wider-check-whole"></a>bytes-keygen | 45.8 kB | 45.8 kB | 45.8 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t17-n17-f16-row9-format87-key-wider-check-whole"></a>coordinator-bytes-keygen | 18.9 MB | 18.9 MB | 18.9 MB | mean | 1 |
| <a id="cpu-coordinator-keygen-t17-n17-f16-row9-format87-key-wider-check-whole"></a>cpu-coordinator-keygen | 17.2 ms | 17.2 ms | 17.2 ms | median | 1 |
| <a id="cpu-party-keygen-t17-n17-f16-row9-format87-key-wider-check-whole"></a>cpu-party-keygen | 3,319 s | 3,319 s | 3,319 s | median | 1 |
| <a id="cpu-party-mean-keygen-t17-n17-f16-row9-format87-key-wider-check-whole"></a>cpu-party-mean-keygen | 1,985 s | 1,985 s | 1,985 s | median | 1 |
| <a id="file-bytes-t17-n17-f16-row9-format87-key-wider-check-whole"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="in-bytes-keygen-t17-n17-f16-row9-format87-key-wider-check-whole"></a>in-bytes-keygen | 1.12 MB | 1.12 MB | 1.12 MB | mean | 1 |
| <a id="rounds-keygen-t17-n17-f16-row9-format87-key-wider-check-whole"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="verify-bytes-t17-n17-f16-row9-format87-key-wider-check-whole"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n17-f16-row9-format87-key-wider-check-whole"></a>verify-time | 318 µs | 317 µs | 318 µs | median | 496 |
| <a id="wall-load-t17-n17-f16-row9-format87-key-wider-check-whole"></a>wall-load | 11.5 ms | 11.5 ms | 11.5 ms | median | 1 |
| <a id="wall-make-t17-n17-f16-row9-format87-key-wider-check-whole"></a>wall-make | 48.1 s | 48.1 s | 48.1 s | median | 1 |

<a id="t17-n17-f16-row10-format87-key-narrower-run-one-run-of-the-key-check-projected-from-a-part"></a>

## t = 17, n = 17, f = 16, row = 10, format = 87, key = narrower, run = one run of the key check, projected from a part

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-party-keygen-t17-n17-f16-row10-format87-key-narrower-run-one-run-of-the-key-check-projected-from-a-part"></a>cpu-party-keygen | 1,643 s | 1,643 s | 1,643 s | median | 1 |

<a id="t17-n17-f16-row10-format87-key-narrower-spare0"></a>

## t = 17, n = 17, f = 16, row = 10, format = 87, key = narrower, spare = 0

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n17-f16-row10-format87-key-narrower-spare0"></a>bytes-first | 60.6 kB | 29.8 kB | 185 kB | mean | 30 |
| <a id="in-bytes-first-t17-n17-f16-row10-format87-key-narrower-spare0"></a>in-bytes-first | 71.1 kB | 33.7 kB | 237 kB | mean | 30 |
| <a id="rounds-first-t17-n17-f16-row10-format87-key-narrower-spare0"></a>rounds-first | 19.8 | 9 | 71 | mean | 30 |
| <a id="waits-first-t17-n17-f16-row10-format87-key-narrower-spare0"></a>waits-first | 0.467 | 0 | 2 | mean | 30 |

<a id="t17-n17-f16-row10-format87-key-narrower-spare3"></a>

## t = 17, n = 17, f = 16, row = 10, format = 87, key = narrower, spare = 3

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n17-f16-row10-format87-key-narrower-spare3"></a>accept | 0.0939 | 0.089 | 0.102 | mean | 4375 |
| <a id="attempts-t17-n17-f16-row10-format87-key-narrower-spare3"></a>attempts | 14.6 | 13.7 | 15.9 | mean | 300 |
| <a id="bytes-later-t17-n17-f16-row10-format87-key-narrower-spare3"></a>bytes-later | 42.6 kB | 39.7 kB | 46.1 kB | mean | 300 |
| <a id="bytes-offline-t17-n17-f16-row10-format87-key-narrower-spare3"></a>bytes-offline | 21 kB | 19.4 kB | 22.2 kB | mean | 300 |
| <a id="bytes-online-t17-n17-f16-row10-format87-key-narrower-spare3"></a>bytes-online | 21.6 kB | 17.5 kB | 26 kB | mean | 300 |
| <a id="coordinator-bytes-later-t17-n17-f16-row10-format87-key-narrower-spare3"></a>coordinator-bytes-later | 839 kB | 786 kB | 915 kB | mean | 300 |
| <a id="coordinator-bytes-offline-t17-n17-f16-row10-format87-key-narrower-spare3"></a>coordinator-bytes-offline | 411 kB | 380 kB | 434 kB | mean | 300 |
| <a id="coordinator-bytes-online-t17-n17-f16-row10-format87-key-narrower-spare3"></a>coordinator-bytes-online | 428 kB | 352 kB | 512 kB | mean | 300 |
| <a id="cpu-coordinator-t17-n17-f16-row10-format87-key-narrower-spare3"></a>cpu-coordinator | 233 ms | 226 ms | 258 ms | median | 300 |
| <a id="cpu-coordinator-offline-t17-n17-f16-row10-format87-key-narrower-spare3"></a>cpu-coordinator-offline | 128 ms | 128 ms | 128 ms | median | 300 |
| <a id="cpu-coordinator-online-t17-n17-f16-row10-format87-key-narrower-spare3"></a>cpu-coordinator-online | 105 ms | 98.9 ms | 136 ms | median | 300 |
| <a id="cpu-party-t17-n17-f16-row10-format87-key-narrower-spare3"></a>cpu-party | 53.8 ms | 51.2 ms | 57.9 ms | median | 300 |
| <a id="cpu-party-mean-t17-n17-f16-row10-format87-key-narrower-spare3"></a>cpu-party-mean | 51.8 ms | 49.3 ms | 56.3 ms | median | 300 |
| <a id="cpu-party-mean-offline-t17-n17-f16-row10-format87-key-narrower-spare3"></a>cpu-party-mean-offline | 25.4 ms | 25.3 ms | 26 ms | median | 300 |
| <a id="cpu-party-mean-online-t17-n17-f16-row10-format87-key-narrower-spare3"></a>cpu-party-mean-online | 25.7 ms | 24 ms | 32.4 ms | median | 300 |
| <a id="cpu-party-offline-t17-n17-f16-row10-format87-key-narrower-spare3"></a>cpu-party-offline | 27 ms | 26.8 ms | 27 ms | median | 300 |
| <a id="cpu-party-online-t17-n17-f16-row10-format87-key-narrower-spare3"></a>cpu-party-online | 27.7 ms | 25.1 ms | 33.6 ms | median | 300 |
| <a id="in-bytes-later-t17-n17-f16-row10-format87-key-narrower-spare3"></a>in-bytes-later | 49.3 kB | 46.2 kB | 53.8 kB | mean | 300 |
| <a id="in-bytes-offline-t17-n17-f16-row10-format87-key-narrower-spare3"></a>in-bytes-offline | 24.2 kB | 22.3 kB | 25.5 kB | mean | 300 |
| <a id="in-bytes-online-t17-n17-f16-row10-format87-key-narrower-spare3"></a>in-bytes-online | 25.1 kB | 20.7 kB | 30.1 kB | mean | 300 |
| <a id="past-stock-t17-n17-f16-row10-format87-key-narrower-spare3"></a>past-stock | 0.263 | 0.233 | 0.3 | mean | 300 |
| <a id="responses-t17-n17-f16-row10-format87-key-narrower-spare3"></a>responses | 1.19 | 1.05 | 1.28 | mean | 300 |
| <a id="rounds-offline-t17-n17-f16-row10-format87-key-narrower-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 298 |
| <a id="rounds-online-t17-n17-f16-row10-format87-key-narrower-spare3"></a>rounds-online | 7.82 | 7.07 | 8.6 | mean | 300 |
| <a id="rounds-online-p90-t17-n17-f16-row10-format87-key-narrower-spare3"></a>rounds-online-p90 | 16 | 5 | 45 | p90 | 300 |
| <a id="sessions-t17-n17-f16-row10-format87-key-narrower-spare3"></a>sessions | 2.92 | 2.73 | 3.18 | mean | 300 |
| <a id="stock-mean-t17-n17-f16-row10-format87-key-narrower-spare3"></a>stock-mean | 3 | 3 | 3.02 | mean | 300 |
| <a id="stock-most-t17-n17-f16-row10-format87-key-narrower-spare3"></a>stock-most | 4 | 4 | 4 | mean | 1 |
| <a id="store-t17-n17-f16-row10-format87-key-narrower-spare3"></a>store | 863 kB | 863 kB | 863 kB | mean | 5 |
| <a id="store-pool-t17-n17-f16-row10-format87-key-narrower-spare3"></a>store-pool | 675 kB | 665 kB | 680 kB | mean | 300 |
| <a id="waits-t17-n17-f16-row10-format87-key-narrower-spare3"></a>waits | 0.00667 | 0 | 0.0333 | mean | 300 |
| <a id="wall-t17-n17-f16-row10-format87-key-narrower-spare3"></a>wall | 311 ms | 300 ms | 344 ms | median | 300 |
| <a id="wall-offline-t17-n17-f16-row10-format87-key-narrower-spare3"></a>wall-offline | 166 ms | 165 ms | 168 ms | median | 300 |
| <a id="wall-online-t17-n17-f16-row10-format87-key-narrower-spare3"></a>wall-online | 143 ms | 135 ms | 185 ms | median | 300 |
| <a id="wall-online-p90-t17-n17-f16-row10-format87-key-narrower-spare3"></a>wall-online-p90 | 472 ms | 10.9 ms | 1.52 s | p90 | 300 |

<a id="t17-n17-f16-row10-format87-key-narrower"></a>

## t = 17, n = 17, f = 16, row = 10, format = 87, key = narrower

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="file-bytes-t17-n17-f16-row10-format87-key-narrower"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="verify-bytes-t17-n17-f16-row10-format87-key-narrower"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n17-f16-row10-format87-key-narrower"></a>verify-time | 317 µs | 316 µs | 318 µs | median | 496 |
| <a id="wall-load-t17-n17-f16-row10-format87-key-narrower"></a>wall-load | 10.2 ms | 10.2 ms | 10.2 ms | median | 5 |
| <a id="wall-make-t17-n17-f16-row10-format87-key-narrower"></a>wall-make | 49 s | 49 s | 49 s | median | 1 |

<a id="t17-n17-f16-row9-format87-key-wider-run-one-run-of-the-key-check-projected-from-a-part"></a>

## t = 17, n = 17, f = 16, row = 9, format = 87, key = wider, run = one run of the key check, projected from a part

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-party-keygen-t17-n17-f16-row9-format87-key-wider-run-one-run-of-the-key-check-projected-from-a-part"></a>cpu-party-keygen | 1,599 s | 1,599 s | 1,599 s | median | 1 |

<a id="t17-n17-f16-row9-format87-key-wider-spare0"></a>

## t = 17, n = 17, f = 16, row = 9, format = 87, key = wider, spare = 0

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n17-f16-row9-format87-key-wider-spare0"></a>bytes-first | 154 kB | 95.8 kB | 257 kB | mean | 20 |
| <a id="in-bytes-first-t17-n17-f16-row9-format87-key-wider-spare0"></a>in-bytes-first | 164 kB | 104 kB | 276 kB | mean | 20 |
| <a id="rounds-first-t17-n17-f16-row9-format87-key-wider-spare0"></a>rounds-first | 19.4 | 9 | 41 | mean | 20 |
| <a id="waits-first-t17-n17-f16-row9-format87-key-wider-spare0"></a>waits-first | 0.55 | 0 | 1 | mean | 20 |

<a id="t17-n17-f16-row9-format87-key-wider-spare3"></a>

## t = 17, n = 17, f = 16, row = 9, format = 87, key = wider, spare = 3

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n17-f16-row9-format87-key-wider-spare3"></a>accept | 0.0377 | 0.0313 | 0.0436 | mean | 11124 |
| <a id="attempts-t17-n17-f16-row9-format87-key-wider-spare3"></a>attempts | 37.1 | 34 | 42.6 | mean | 300 |
| <a id="bytes-later-t17-n17-f16-row9-format87-key-wider-spare3"></a>bytes-later | 99.1 kB | 91.5 kB | 113 kB | mean | 300 |
| <a id="bytes-offline-t17-n17-f16-row9-format87-key-wider-spare3"></a>bytes-offline | 46.4 kB | 27.4 kB | 53.2 kB | mean | 300 |
| <a id="bytes-online-t17-n17-f16-row9-format87-key-wider-spare3"></a>bytes-online | 52.7 kB | 40.8 kB | 64.2 kB | mean | 300 |
| <a id="coordinator-bytes-later-t17-n17-f16-row9-format87-key-wider-spare3"></a>coordinator-bytes-later | 1.81 MB | 1.66 MB | 2.08 MB | mean | 300 |
| <a id="coordinator-bytes-offline-t17-n17-f16-row9-format87-key-wider-spare3"></a>coordinator-bytes-offline | 798 kB | 470 kB | 915 kB | mean | 300 |
| <a id="coordinator-bytes-online-t17-n17-f16-row9-format87-key-wider-spare3"></a>coordinator-bytes-online | 1.02 MB | 802 kB | 1.19 MB | mean | 300 |
| <a id="cpu-coordinator-t17-n17-f16-row9-format87-key-wider-spare3"></a>cpu-coordinator | 641 ms | 607 ms | 678 ms | median | 300 |
| <a id="cpu-coordinator-offline-t17-n17-f16-row9-format87-key-wider-spare3"></a>cpu-coordinator-offline | 319 ms | 307 ms | 330 ms | median | 300 |
| <a id="cpu-coordinator-online-t17-n17-f16-row9-format87-key-wider-spare3"></a>cpu-coordinator-online | 342 ms | 334 ms | 420 ms | median | 300 |
| <a id="cpu-party-t17-n17-f16-row9-format87-key-wider-spare3"></a>cpu-party | 190 ms | 180 ms | 201 ms | median | 300 |
| <a id="cpu-party-mean-t17-n17-f16-row9-format87-key-wider-spare3"></a>cpu-party-mean | 187 ms | 176 ms | 197 ms | median | 300 |
| <a id="cpu-party-mean-offline-t17-n17-f16-row9-format87-key-wider-spare3"></a>cpu-party-mean-offline | 60.6 ms | 59.2 ms | 62.9 ms | median | 300 |
| <a id="cpu-party-mean-online-t17-n17-f16-row9-format87-key-wider-spare3"></a>cpu-party-mean-online | 133 ms | 128 ms | 142 ms | median | 300 |
| <a id="cpu-party-offline-t17-n17-f16-row9-format87-key-wider-spare3"></a>cpu-party-offline | 62.8 ms | 61 ms | 64.2 ms | median | 300 |
| <a id="cpu-party-online-t17-n17-f16-row9-format87-key-wider-spare3"></a>cpu-party-online | 139 ms | 132 ms | 145 ms | median | 300 |
| <a id="in-bytes-later-t17-n17-f16-row9-format87-key-wider-spare3"></a>in-bytes-later | 107 kB | 97.8 kB | 123 kB | mean | 300 |
| <a id="in-bytes-offline-t17-n17-f16-row9-format87-key-wider-spare3"></a>in-bytes-offline | 46.9 kB | 27.7 kB | 53.8 kB | mean | 300 |
| <a id="in-bytes-online-t17-n17-f16-row9-format87-key-wider-spare3"></a>in-bytes-online | 59.8 kB | 47.2 kB | 70.2 kB | mean | 300 |
| <a id="past-stock-t17-n17-f16-row9-format87-key-wider-spare3"></a>past-stock | 0.3 | 0.183 | 0.433 | mean | 300 |
| <a id="responses-t17-n17-f16-row9-format87-key-wider-spare3"></a>responses | 1.15 | 1.07 | 1.23 | mean | 300 |
| <a id="rounds-offline-t17-n17-f16-row9-format87-key-wider-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 269 |
| <a id="rounds-online-t17-n17-f16-row9-format87-key-wider-spare3"></a>rounds-online | 8.39 | 7.47 | 9.5 | mean | 300 |
| <a id="rounds-online-p90-t17-n17-f16-row9-format87-key-wider-spare3"></a>rounds-online-p90 | 17 | 7 | 46 | p90 | 300 |
| <a id="sessions-t17-n17-f16-row9-format87-key-wider-spare3"></a>sessions | 3.09 | 2.83 | 3.55 | mean | 300 |
| <a id="stock-mean-t17-n17-f16-row9-format87-key-wider-spare3"></a>stock-mean | 3.15 | 3 | 3.67 | mean | 300 |
| <a id="stock-most-t17-n17-f16-row9-format87-key-wider-spare3"></a>stock-most | 8 | 8 | 8 | mean | 1 |
| <a id="store-t17-n17-f16-row9-format87-key-wider-spare3"></a>store | 863 kB | 863 kB | 863 kB | mean | 5 |
| <a id="store-pool-t17-n17-f16-row9-format87-key-wider-spare3"></a>store-pool | 1.51 MB | 1.43 MB | 1.77 MB | mean | 300 |
| <a id="waits-t17-n17-f16-row9-format87-key-wider-spare3"></a>waits | 0.09 | 0 | 0.383 | mean | 300 |
| <a id="wall-t17-n17-f16-row9-format87-key-wider-spare3"></a>wall | 875 ms | 823 ms | 922 ms | median | 300 |
| <a id="wall-offline-t17-n17-f16-row9-format87-key-wider-spare3"></a>wall-offline | 398 ms | 386 ms | 412 ms | median | 300 |
| <a id="wall-online-t17-n17-f16-row9-format87-key-wider-spare3"></a>wall-online | 504 ms | 489 ms | 593 ms | median | 300 |
| <a id="wall-online-p90-t17-n17-f16-row9-format87-key-wider-spare3"></a>wall-online-p90 | 1.27 s | 381 ms | 4.05 s | p90 | 300 |

<a id="t17-n17-f16-row9-format87-key-wider"></a>

## t = 17, n = 17, f = 16, row = 9, format = 87, key = wider

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="file-bytes-t17-n17-f16-row9-format87-key-wider"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="verify-bytes-t17-n17-f16-row9-format87-key-wider"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n17-f16-row9-format87-key-wider"></a>verify-time | 316 µs | 316 µs | 317 µs | median | 496 |
| <a id="wall-load-t17-n17-f16-row9-format87-key-wider"></a>wall-load | 11.6 ms | 11.5 ms | 11.6 ms | median | 5 |
| <a id="wall-make-t17-n17-f16-row9-format87-key-wider"></a>wall-make | 53.4 s | 53.4 s | 53.4 s | median | 1 |

<a id="t13-n19-f12-row12-format87-key-narrower-check-none"></a>

## t = 13, n = 19, f = 12, row = 12, format = 87, key = narrower, check = none

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t13-n19-f12-row12-format87-key-narrower-check-none"></a>bytes-keygen | 4.82 MB | 4.82 MB | 4.82 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t13-n19-f12-row12-format87-key-narrower-check-none"></a>coordinator-bytes-keygen | 650 MB | 650 MB | 650 MB | mean | 2 |
| <a id="cpu-coordinator-keygen-t13-n19-f12-row12-format87-key-narrower-check-none"></a>cpu-coordinator-keygen | 202 ms | 198 ms | 206 ms | median | 2 |
| <a id="cpu-party-keygen-t13-n19-f12-row12-format87-key-narrower-check-none"></a>cpu-party-keygen | 26 s | 26 s | 26 s | median | 2 |
| <a id="cpu-party-mean-keygen-t13-n19-f12-row12-format87-key-narrower-check-none"></a>cpu-party-mean-keygen | 21.7 s | 21.7 s | 21.7 s | median | 2 |
| <a id="in-bytes-keygen-t13-n19-f12-row12-format87-key-narrower-check-none"></a>in-bytes-keygen | 34.2 MB | 34.2 MB | 34.2 MB | mean | 2 |
| <a id="rounds-keygen-t13-n19-f12-row12-format87-key-narrower-check-none"></a>rounds-keygen | 8 | 8 | 8 | mean | 2 |
| <a id="wall-keygen-t13-n19-f12-row12-format87-key-narrower-check-none"></a>wall-keygen | 26.4 s | 26.3 s | 26.4 s | median | 2 |

<a id="t13-n19-f12-row13-format87-key-narrower-groups-of-three-check-none"></a>

## t = 13, n = 19, f = 12, row = 13, format = 87, key = narrower, groups of three, check = none

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t13-n19-f12-row13-format87-key-narrower-groups-of-three-check-none"></a>bytes-keygen | 71.2 kB | 71.2 kB | 71.2 kB | mean | 5 |
| <a id="coordinator-bytes-keygen-t13-n19-f12-row13-format87-key-narrower-groups-of-three-check-none"></a>coordinator-bytes-keygen | 16.8 MB | 16.8 MB | 16.8 MB | mean | 5 |
| <a id="cpu-coordinator-keygen-t13-n19-f12-row13-format87-key-narrower-groups-of-three-check-none"></a>cpu-coordinator-keygen | 10.8 ms | 10.7 ms | 10.8 ms | median | 5 |
| <a id="cpu-party-keygen-t13-n19-f12-row13-format87-key-narrower-groups-of-three-check-none"></a>cpu-party-keygen | 645 ms | 643 ms | 672 ms | median | 5 |
| <a id="cpu-party-mean-keygen-t13-n19-f12-row13-format87-key-narrower-groups-of-three-check-none"></a>cpu-party-mean-keygen | 638 ms | 638 ms | 656 ms | median | 5 |
| <a id="in-bytes-keygen-t13-n19-f12-row13-format87-key-narrower-groups-of-three-check-none"></a>in-bytes-keygen | 883 kB | 883 kB | 883 kB | mean | 5 |
| <a id="rounds-keygen-t13-n19-f12-row13-format87-key-narrower-groups-of-three-check-none"></a>rounds-keygen | 5 | 5 | 5 | mean | 5 |
| <a id="wall-keygen-t13-n19-f12-row13-format87-key-narrower-groups-of-three-check-none"></a>wall-keygen | 660 ms | 656 ms | 687 ms | median | 5 |

<a id="t13-n19-f12-row12-format87-key-narrower-spare0"></a>

## t = 13, n = 19, f = 12, row = 12, format = 87, key = narrower, spare = 0

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f12-row12-format87-key-narrower-spare0"></a>bytes-first | 136 kB | 80.1 kB | 190 kB | mean | 6 |
| <a id="in-bytes-first-t13-n19-f12-row12-format87-key-narrower-spare0"></a>in-bytes-first | 145 kB | 85.1 kB | 199 kB | mean | 6 |
| <a id="rounds-first-t13-n19-f12-row12-format87-key-narrower-spare0"></a>rounds-first | 25.2 | 9 | 38 | mean | 6 |
| <a id="waits-first-t13-n19-f12-row12-format87-key-narrower-spare0"></a>waits-first | 0.167 | 0 | 1 | mean | 6 |

<a id="t13-n19-f12-row12-format87-key-narrower-spare3"></a>

## t = 13, n = 19, f = 12, row = 12, format = 87, key = narrower, spare = 3

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-row12-format87-key-narrower-spare3"></a>accept | 0.0459 | 0.045 | 0.0469 | mean | 9020 |
| <a id="attempts-t13-n19-f12-row12-format87-key-narrower-spare3"></a>attempts | 30.1 | 28 | 32.1 | mean | 300 |
| <a id="bytes-later-t13-n19-f12-row12-format87-key-narrower-spare3"></a>bytes-later | 81.2 kB | 75.6 kB | 86.8 kB | mean | 300 |
| <a id="bytes-offline-t13-n19-f12-row12-format87-key-narrower-spare3"></a>bytes-offline | 39.5 kB | 37 kB | 42.1 kB | mean | 300 |
| <a id="bytes-online-t13-n19-f12-row12-format87-key-narrower-spare3"></a>bytes-online | 41.6 kB | 33.5 kB | 49.8 kB | mean | 300 |
| <a id="coordinator-bytes-later-t13-n19-f12-row12-format87-key-narrower-spare3"></a>coordinator-bytes-later | 1.11 MB | 1.03 MB | 1.19 MB | mean | 300 |
| <a id="coordinator-bytes-offline-t13-n19-f12-row12-format87-key-narrower-spare3"></a>coordinator-bytes-offline | 529 kB | 494 kB | 563 kB | mean | 300 |
| <a id="coordinator-bytes-online-t13-n19-f12-row12-format87-key-narrower-spare3"></a>coordinator-bytes-online | 581 kB | 471 kB | 692 kB | mean | 300 |
| <a id="cpu-coordinator-t13-n19-f12-row12-format87-key-narrower-spare3"></a>cpu-coordinator | 572 ms | 554 ms | 591 ms | median | 300 |
| <a id="cpu-coordinator-offline-t13-n19-f12-row12-format87-key-narrower-spare3"></a>cpu-coordinator-offline | 253 ms | 245 ms | 261 ms | median | 300 |
| <a id="cpu-coordinator-online-t13-n19-f12-row12-format87-key-narrower-spare3"></a>cpu-coordinator-online | 319 ms | 292 ms | 346 ms | median | 300 |
| <a id="cpu-party-t13-n19-f12-row12-format87-key-narrower-spare3"></a>cpu-party | 198 ms | 192 ms | 205 ms | median | 300 |
| <a id="cpu-party-mean-t13-n19-f12-row12-format87-key-narrower-spare3"></a>cpu-party-mean | 196 ms | 190 ms | 203 ms | median | 300 |
| <a id="cpu-party-mean-offline-t13-n19-f12-row12-format87-key-narrower-spare3"></a>cpu-party-mean-offline | 46.8 ms | 45.2 ms | 48.5 ms | median | 300 |
| <a id="cpu-party-mean-online-t13-n19-f12-row12-format87-key-narrower-spare3"></a>cpu-party-mean-online | 150 ms | 141 ms | 158 ms | median | 300 |
| <a id="cpu-party-offline-t13-n19-f12-row12-format87-key-narrower-spare3"></a>cpu-party-offline | 48 ms | 46.1 ms | 49.9 ms | median | 300 |
| <a id="cpu-party-online-t13-n19-f12-row12-format87-key-narrower-spare3"></a>cpu-party-online | 151 ms | 143 ms | 160 ms | median | 300 |
| <a id="in-bytes-later-t13-n19-f12-row12-format87-key-narrower-spare3"></a>in-bytes-later | 85.4 kB | 79.5 kB | 91.3 kB | mean | 300 |
| <a id="in-bytes-offline-t13-n19-f12-row12-format87-key-narrower-spare3"></a>in-bytes-offline | 40.7 kB | 38 kB | 43.3 kB | mean | 300 |
| <a id="in-bytes-online-t13-n19-f12-row12-format87-key-narrower-spare3"></a>in-bytes-online | 44.7 kB | 36.2 kB | 53.2 kB | mean | 300 |
| <a id="past-stock-t13-n19-f12-row12-format87-key-narrower-spare3"></a>past-stock | 0.303 | 0.293 | 0.313 | mean | 300 |
| <a id="responses-t13-n19-f12-row12-format87-key-narrower-spare3"></a>responses | 1.18 | 1.1 | 1.27 | mean | 300 |
| <a id="rounds-offline-t13-n19-f12-row12-format87-key-narrower-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 283 |
| <a id="rounds-online-t13-n19-f12-row12-format87-key-narrower-spare3"></a>rounds-online | 8.12 | 7.32 | 8.92 | mean | 300 |
| <a id="rounds-online-p90-t13-n19-f12-row12-format87-key-narrower-spare3"></a>rounds-online-p90 | 16 | 6 | 37 | p90 | 300 |
| <a id="sessions-t13-n19-f12-row12-format87-key-narrower-spare3"></a>sessions | 3.01 | 2.8 | 3.21 | mean | 300 |
| <a id="stock-mean-t13-n19-f12-row12-format87-key-narrower-spare3"></a>stock-mean | 3.14 | 3 | 3.29 | mean | 300 |
| <a id="stock-most-t13-n19-f12-row12-format87-key-narrower-spare3"></a>stock-most | 9 | 9 | 9 | mean | 1 |
| <a id="store-t13-n19-f12-row12-format87-key-narrower-spare3"></a>store | 1.39 MB | 1.39 MB | 1.39 MB | mean | 2 |
| <a id="store-pool-t13-n19-f12-row12-format87-key-narrower-spare3"></a>store-pool | 1.28 MB | 1.22 MB | 1.34 MB | mean | 300 |
| <a id="waits-t13-n19-f12-row12-format87-key-narrower-spare3"></a>waits | 0.0667 | 0 | 0.133 | mean | 300 |
| <a id="wall-t13-n19-f12-row12-format87-key-narrower-spare3"></a>wall | 805 ms | 778 ms | 832 ms | median | 300 |
| <a id="wall-offline-t13-n19-f12-row12-format87-key-narrower-spare3"></a>wall-offline | 315 ms | 305 ms | 325 ms | median | 300 |
| <a id="wall-online-t13-n19-f12-row12-format87-key-narrower-spare3"></a>wall-online | 491 ms | 454 ms | 528 ms | median | 300 |
| <a id="wall-online-p90-t13-n19-f12-row12-format87-key-narrower-spare3"></a>wall-online-p90 | 1.24 s | 328 ms | 3.09 s | p90 | 300 |

<a id="t13-n19-f12-row12-format87-key-narrower"></a>

## t = 13, n = 19, f = 12, row = 12, format = 87, key = narrower

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="file-bytes-t13-n19-f12-row12-format87-key-narrower"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-row12-format87-key-narrower"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-row12-format87-key-narrower"></a>verify-time | 317 µs | 317 µs | 319 µs | median | 496 |
| <a id="wall-load-t13-n19-f12-row12-format87-key-narrower"></a>wall-load | 10.3 s | 10.3 s | 10.3 s | median | 2 |
| <a id="wall-make-t13-n19-f12-row12-format87-key-narrower"></a>wall-make | 50.7 s | 50.7 s | 50.7 s | median | 1 |
| <a id="wall-new-set-t13-n19-f12-row12-format87-key-narrower"></a>wall-new-set | 8.48 s | 8.46 s | 8.49 s | median | 2 |

<a id="t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare0"></a>

## t = 13, n = 19, f = 12, row = 13, format = 87, key = narrower, groups of three, spare = 0

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare0"></a>bytes-first | 141 kB | 84.3 kB | 409 kB | mean | 15 |
| <a id="in-bytes-first-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare0"></a>in-bytes-first | 145 kB | 86.2 kB | 432 kB | mean | 15 |
| <a id="rounds-first-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare0"></a>rounds-first | 16 | 9 | 49 | mean | 15 |
| <a id="waits-first-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare0"></a>waits-first | 0.333 | 0 | 1 | mean | 15 |

<a id="t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>

## t = 13, n = 19, f = 12, row = 13, format = 87, key = narrower, groups of three, spare = 3

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>accept | 0.0325 | 0.0283 | 0.0364 | mean | 13856 |
| <a id="attempts-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>attempts | 46.2 | 42.4 | 50.7 | mean | 300 |
| <a id="bytes-later-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>bytes-later | 121 kB | 111 kB | 132 kB | mean | 300 |
| <a id="bytes-offline-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>bytes-offline | 64.3 kB | 56 kB | 67.2 kB | mean | 300 |
| <a id="bytes-online-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>bytes-online | 56.8 kB | 45.4 kB | 65.8 kB | mean | 300 |
| <a id="coordinator-bytes-later-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>coordinator-bytes-later | 1.62 MB | 1.49 MB | 1.78 MB | mean | 300 |
| <a id="coordinator-bytes-offline-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>coordinator-bytes-offline | 829 kB | 722 kB | 866 kB | mean | 300 |
| <a id="coordinator-bytes-online-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>coordinator-bytes-online | 792 kB | 639 kB | 920 kB | mean | 300 |
| <a id="cpu-coordinator-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>cpu-coordinator | 911 ms | 826 ms | 940 ms | median | 300 |
| <a id="cpu-coordinator-offline-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>cpu-coordinator-offline | 428 ms | 428 ms | 431 ms | median | 300 |
| <a id="cpu-coordinator-online-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>cpu-coordinator-online | 483 ms | 462 ms | 504 ms | median | 300 |
| <a id="cpu-party-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>cpu-party | 248 ms | 228 ms | 258 ms | median | 300 |
| <a id="cpu-party-mean-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>cpu-party-mean | 246 ms | 226 ms | 256 ms | median | 300 |
| <a id="cpu-party-mean-offline-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>cpu-party-mean-offline | 44.2 ms | 44 ms | 44.2 ms | median | 300 |
| <a id="cpu-party-mean-online-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>cpu-party-mean-online | 202 ms | 189 ms | 211 ms | median | 300 |
| <a id="cpu-party-offline-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>cpu-party-offline | 44.9 ms | 44.8 ms | 45.3 ms | median | 300 |
| <a id="cpu-party-online-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>cpu-party-online | 204 ms | 190 ms | 213 ms | median | 300 |
| <a id="in-bytes-later-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>in-bytes-later | 125 kB | 114 kB | 137 kB | mean | 300 |
| <a id="in-bytes-offline-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>in-bytes-offline | 63.8 kB | 55.5 kB | 66.6 kB | mean | 300 |
| <a id="in-bytes-online-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>in-bytes-online | 60.9 kB | 49.1 kB | 70.8 kB | mean | 300 |
| <a id="past-stock-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>past-stock | 0.273 | 0.2 | 0.367 | mean | 300 |
| <a id="responses-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>responses | 1.25 | 1.17 | 1.28 | mean | 300 |
| <a id="rounds-offline-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 290 |
| <a id="rounds-online-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>rounds-online | 7.8 | 7 | 8.47 | mean | 300 |
| <a id="rounds-online-p90-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>rounds-online-p90 | 16 | 5 | 46 | p90 | 300 |
| <a id="sessions-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>sessions | 2.89 | 2.65 | 3.17 | mean | 300 |
| <a id="stock-mean-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>stock-mean | 3.04 | 3 | 3.18 | mean | 300 |
| <a id="stock-most-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>stock-most | 6 | 6 | 6 | mean | 1 |
| <a id="store-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>store | 803 kB | 803 kB | 803 kB | mean | 5 |
| <a id="store-pool-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>store-pool | 1.9 MB | 1.87 MB | 2 MB | mean | 300 |
| <a id="waits-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>waits | 0.04 | 0 | 0.2 | mean | 300 |
| <a id="wall-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>wall | 1.18 s | 1.07 s | 1.22 s | median | 300 |
| <a id="wall-offline-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>wall-offline | 480 ms | 479 ms | 482 ms | median | 300 |
| <a id="wall-online-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>wall-online | 701 ms | 665 ms | 733 ms | median | 300 |
| <a id="wall-online-p90-t13-n19-f12-row13-format87-key-narrower-groups-of-three-spare3"></a>wall-online-p90 | 1.82 s | 262 ms | 5.9 s | p90 | 300 |

<a id="t13-n19-f12-row13-format87-key-narrower-groups-of-three"></a>

## t = 13, n = 19, f = 12, row = 13, format = 87, key = narrower, groups of three

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="file-bytes-t13-n19-f12-row13-format87-key-narrower-groups-of-three"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-row13-format87-key-narrower-groups-of-three"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-row13-format87-key-narrower-groups-of-three"></a>verify-time | 317 µs | 317 µs | 318 µs | median | 496 |
| <a id="wall-load-t13-n19-f12-row13-format87-key-narrower-groups-of-three"></a>wall-load | 215 ms | 214 ms | 215 ms | median | 5 |
| <a id="wall-make-t13-n19-f12-row13-format87-key-narrower-groups-of-three"></a>wall-make | 50.9 s | 50.9 s | 50.9 s | median | 1 |
| <a id="wall-new-set-t13-n19-f12-row13-format87-key-narrower-groups-of-three"></a>wall-new-set | 77.4 ms | 77.1 ms | 77.6 ms | median | 5 |

<a id="t17-n25-f16-row14-format87-key-narrower-groups-of-five-check-none"></a>

## t = 17, n = 25, f = 16, row = 14, format = 87, key = narrower, groups of five, check = none

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n25-f16-row14-format87-key-narrower-groups-of-five-check-none"></a>bytes-keygen | 439 kB | 439 kB | 439 kB | mean | 8 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-row14-format87-key-narrower-groups-of-five-check-none"></a>coordinator-bytes-keygen | 30.9 MB | 30.9 MB | 30.9 MB | mean | 8 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-row14-format87-key-narrower-groups-of-five-check-none"></a>cpu-coordinator-keygen | 26.2 ms | 26.1 ms | 27.1 ms | median | 8 |
| <a id="cpu-party-keygen-t17-n25-f16-row14-format87-key-narrower-groups-of-five-check-none"></a>cpu-party-keygen | 2.19 s | 2.18 s | 2.2 s | median | 8 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-row14-format87-key-narrower-groups-of-five-check-none"></a>cpu-party-mean-keygen | 2.15 s | 2.15 s | 2.16 s | median | 8 |
| <a id="in-bytes-keygen-t17-n25-f16-row14-format87-key-narrower-groups-of-five-check-none"></a>in-bytes-keygen | 1.26 MB | 1.26 MB | 1.26 MB | mean | 8 |
| <a id="rounds-keygen-t17-n25-f16-row14-format87-key-narrower-groups-of-five-check-none"></a>rounds-keygen | 5 | 5 | 5 | mean | 8 |
| <a id="wall-keygen-t17-n25-f16-row14-format87-key-narrower-groups-of-five-check-none"></a>wall-keygen | 2.23 s | 2.21 s | 2.24 s | median | 8 |

<a id="t17-n25-f16-row17-format87-key-narrower-groups-of-three-check-none"></a>

## t = 17, n = 25, f = 16, row = 17, format = 87, key = narrower, groups of three, check = none

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n25-f16-row17-format87-key-narrower-groups-of-three-check-none"></a>bytes-keygen | 92.8 kB | 92.8 kB | 92.8 kB | mean | 6 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-row17-format87-key-narrower-groups-of-three-check-none"></a>coordinator-bytes-keygen | 24.2 MB | 24.2 MB | 24.2 MB | mean | 6 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-row17-format87-key-narrower-groups-of-three-check-none"></a>cpu-coordinator-keygen | 12.2 ms | 12 ms | 12.5 ms | median | 6 |
| <a id="cpu-party-keygen-t17-n25-f16-row17-format87-key-narrower-groups-of-three-check-none"></a>cpu-party-keygen | 1.94 s | 1.93 s | 1.97 s | median | 6 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-row17-format87-key-narrower-groups-of-three-check-none"></a>cpu-party-mean-keygen | 1.91 s | 1.91 s | 1.91 s | median | 6 |
| <a id="in-bytes-keygen-t17-n25-f16-row17-format87-key-narrower-groups-of-three-check-none"></a>in-bytes-keygen | 969 kB | 969 kB | 969 kB | mean | 6 |
| <a id="rounds-keygen-t17-n25-f16-row17-format87-key-narrower-groups-of-three-check-none"></a>rounds-keygen | 5 | 5 | 5 | mean | 6 |
| <a id="wall-keygen-t17-n25-f16-row17-format87-key-narrower-groups-of-three-check-none"></a>wall-keygen | 1.97 s | 1.97 s | 1.99 s | median | 6 |

<a id="t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare0"></a>

## t = 17, n = 25, f = 16, row = 14, format = 87, key = narrower, groups of five, spare = 0

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare0"></a>bytes-first | 574 kB | 307 kB | 1.23 MB | mean | 16 |
| <a id="in-bytes-first-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare0"></a>in-bytes-first | 578 kB | 311 kB | 1.25 MB | mean | 16 |
| <a id="rounds-first-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare0"></a>rounds-first | 18.2 | 9 | 43 | mean | 16 |
| <a id="waits-first-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare0"></a>waits-first | 0.312 | 0 | 2 | mean | 16 |

<a id="t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>

## t = 17, n = 25, f = 16, row = 14, format = 87, key = narrower, groups of five, spare = 3

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>accept | 0.00803 | 0.00698 | 0.00931 | mean | 55560 |
| <a id="attempts-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>attempts | 191 | 157 | 254 | mean | 291 |
| <a id="bytes-later-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>bytes-later | 488 kB | 401 kB | 648 kB | mean | 291 |
| <a id="bytes-offline-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>bytes-offline | 215 kB | 88.7 kB | 263 kB | mean | 291 |
| <a id="bytes-online-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>bytes-online | 273 kB | 193 kB | 389 kB | mean | 291 |
| <a id="coordinator-bytes-later-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>coordinator-bytes-later | 8.43 MB | 6.91 MB | 11.2 MB | mean | 291 |
| <a id="coordinator-bytes-offline-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>coordinator-bytes-offline | 3.4 MB | 1.4 MB | 4.17 MB | mean | 291 |
| <a id="coordinator-bytes-online-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>coordinator-bytes-online | 5.02 MB | 3.67 MB | 7.1 MB | mean | 291 |
| <a id="cpu-coordinator-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>cpu-coordinator | 3.63 s | 3.24 s | 3.97 s | median | 291 |
| <a id="cpu-coordinator-offline-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>cpu-coordinator-offline | 1.57 s | 1.33 s | 1.61 s | median | 291 |
| <a id="cpu-coordinator-online-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>cpu-coordinator-online | 2.3 s | 2.03 s | 2.54 s | median | 291 |
| <a id="cpu-party-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>cpu-party | 1.27 s | 1.13 s | 1.39 s | median | 291 |
| <a id="cpu-party-mean-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>cpu-party-mean | 1.26 s | 1.12 s | 1.38 s | median | 291 |
| <a id="cpu-party-mean-offline-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>cpu-party-mean-offline | 307 ms | 262 ms | 314 ms | median | 291 |
| <a id="cpu-party-mean-online-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>cpu-party-mean-online | 949 ms | 922 ms | 1.07 s | median | 291 |
| <a id="cpu-party-offline-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>cpu-party-offline | 315 ms | 268 ms | 321 ms | median | 291 |
| <a id="cpu-party-online-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>cpu-party-online | 960 ms | 932 ms | 1.08 s | median | 291 |
| <a id="in-bytes-later-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>in-bytes-later | 496 kB | 406 kB | 659 kB | mean | 291 |
| <a id="in-bytes-offline-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>in-bytes-offline | 200 kB | 82.5 kB | 245 kB | mean | 291 |
| <a id="in-bytes-online-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>in-bytes-online | 296 kB | 216 kB | 418 kB | mean | 291 |
| <a id="past-stock-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>past-stock | 0.285 | 0.109 | 0.429 | mean | 291 |
| <a id="responses-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>responses | 1.3 | 1.2 | 1.46 | mean | 291 |
| <a id="rounds-offline-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 244 |
| <a id="rounds-online-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>rounds-online | 9.08 | 7.74 | 11.5 | mean | 291 |
| <a id="rounds-online-p90-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>rounds-online-p90 | 19 | 6 | 47 | p90 | 291 |
| <a id="sessions-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>sessions | 3.18 | 2.61 | 4.23 | mean | 291 |
| <a id="stock-mean-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>stock-mean | 3.66 | 3 | 5.89 | mean | 291 |
| <a id="stock-most-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>stock-most | 14 | 14 | 14 | mean | 1 |
| <a id="store-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>store | 1.19 MB | 1.19 MB | 1.19 MB | mean | 8 |
| <a id="store-pool-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>store-pool | 8.2 MB | 6.69 MB | 13.2 MB | mean | 291 |
| <a id="waits-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>waits | 0.186 | 0 | 0.783 | mean | 291 |
| <a id="wall-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>wall | 5.01 s | 4.46 s | 5.49 s | median | 291 |
| <a id="wall-offline-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>wall-offline | 1.92 s | 1.63 s | 1.97 s | median | 291 |
| <a id="wall-online-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>wall-online | 3.37 s | 3.06 s | 3.6 s | median | 291 |
| <a id="wall-online-p90-t17-n25-f16-row14-format87-key-narrower-groups-of-five-spare3"></a>wall-online-p90 | 8.86 s | 2.47 s | 23.5 s | p90 | 291 |

<a id="t17-n25-f16-row14-format87-key-narrower-groups-of-five"></a>

## t = 17, n = 25, f = 16, row = 14, format = 87, key = narrower, groups of five

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="file-bytes-t17-n25-f16-row14-format87-key-narrower-groups-of-five"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row14-format87-key-narrower-groups-of-five"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row14-format87-key-narrower-groups-of-five"></a>verify-time | 316 µs | 316 µs | 317 µs | median | 496 |
| <a id="wall-load-t17-n25-f16-row14-format87-key-narrower-groups-of-five"></a>wall-load | 698 ms | 697 ms | 701 ms | median | 8 |
| <a id="wall-make-t17-n25-f16-row14-format87-key-narrower-groups-of-five"></a>wall-make | 49.9 s | 49.9 s | 49.9 s | median | 1 |
| <a id="wall-new-set-t17-n25-f16-row14-format87-key-narrower-groups-of-five"></a>wall-new-set | 263 ms | 263 ms | 263 ms | median | 8 |

<a id="t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare0"></a>

## t = 17, n = 25, f = 16, row = 17, format = 87, key = narrower, groups of three, spare = 0

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare0"></a>bytes-first | 1.15 MB | 644 kB | 1.93 MB | mean | 12 |
| <a id="in-bytes-first-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare0"></a>in-bytes-first | 1.13 MB | 648 kB | 1.95 MB | mean | 12 |
| <a id="rounds-first-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare0"></a>rounds-first | 15.3 | 9 | 32 | mean | 12 |
| <a id="waits-first-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare0"></a>waits-first | 0.583 | 0 | 1 | mean | 12 |

<a id="t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>

## t = 17, n = 25, f = 16, row = 17, format = 87, key = narrower, groups of three, spare = 3

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>accept | 0.00547 | 0.00495 | 0.00666 | mean | 78303 |
| <a id="attempts-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>attempts | 326 | 252 | 352 | mean | 240 |
| <a id="bytes-later-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>bytes-later | 816 kB | 629 kB | 879 kB | mean | 240 |
| <a id="bytes-offline-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>bytes-offline | 462 kB | 303 kB | 527 kB | mean | 240 |
| <a id="bytes-online-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>bytes-online | 354 kB | 238 kB | 576 kB | mean | 240 |
| <a id="coordinator-bytes-later-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>coordinator-bytes-later | 13.9 MB | 10.7 MB | 15 MB | mean | 240 |
| <a id="coordinator-bytes-offline-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>coordinator-bytes-offline | 7.34 MB | 4.82 MB | 8.38 MB | mean | 240 |
| <a id="coordinator-bytes-online-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>coordinator-bytes-online | 6.6 MB | 4.53 MB | 10.2 MB | mean | 240 |
| <a id="cpu-coordinator-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>cpu-coordinator | 6.24 s | 6.1 s | 6.46 s | median | 240 |
| <a id="cpu-coordinator-offline-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>cpu-coordinator-offline | 3.22 s | 2.63 s | 3.26 s | median | 240 |
| <a id="cpu-coordinator-online-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>cpu-coordinator-online | 2.98 s | 2.9 s | 3.16 s | median | 240 |
| <a id="cpu-party-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>cpu-party | 2.04 s | 2 s | 2.11 s | median | 240 |
| <a id="cpu-party-mean-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>cpu-party-mean | 2.02 s | 1.98 s | 2.08 s | median | 240 |
| <a id="cpu-party-mean-offline-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>cpu-party-mean-offline | 630 ms | 513 ms | 637 ms | median | 240 |
| <a id="cpu-party-mean-online-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>cpu-party-mean-online | 1.38 s | 1.35 s | 1.45 s | median | 240 |
| <a id="cpu-party-offline-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>cpu-party-offline | 638 ms | 522 ms | 646 ms | median | 240 |
| <a id="cpu-party-online-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>cpu-party-online | 1.4 s | 1.37 s | 1.47 s | median | 240 |
| <a id="in-bytes-later-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>in-bytes-later | 820 kB | 632 kB | 884 kB | mean | 240 |
| <a id="in-bytes-offline-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>in-bytes-offline | 432 kB | 284 kB | 493 kB | mean | 240 |
| <a id="in-bytes-online-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>in-bytes-online | 388 kB | 266 kB | 600 kB | mean | 240 |
| <a id="past-stock-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>past-stock | 0.204 | 0.1 | 0.3 | mean | 240 |
| <a id="responses-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>responses | 1.44 | 1.2 | 1.6 | mean | 240 |
| <a id="rounds-offline-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>rounds-offline | 3 | 3 | 3 | mean | 217 |
| <a id="rounds-online-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>rounds-online | 7.23 | 5.8 | 8.85 | mean | 240 |
| <a id="rounds-online-p90-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>rounds-online-p90 | 15 | 5 | 30 | p90 | 240 |
| <a id="sessions-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>sessions | 2.53 | 1.95 | 2.73 | mean | 240 |
| <a id="stock-mean-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>stock-mean | 3.18 | 3 | 3.7 | mean | 240 |
| <a id="stock-most-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>stock-most | 8 | 8 | 8 | mean | 1 |
| <a id="store-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>store | 859 kB | 859 kB | 859 kB | mean | 6 |
| <a id="store-pool-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>store-pool | 15.1 MB | 14.2 MB | 17.6 MB | mean | 240 |
| <a id="waits-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>waits | 0.104 | 0 | 0.45 | mean | 240 |
| <a id="wall-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>wall | 8.42 s | 8.23 s | 8.73 s | median | 240 |
| <a id="wall-offline-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>wall-offline | 3.91 s | 3.2 s | 3.96 s | median | 240 |
| <a id="wall-online-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>wall-online | 4.46 s | 4.34 s | 4.72 s | median | 240 |
| <a id="wall-online-p90-t17-n25-f16-row17-format87-key-narrower-groups-of-three-spare3"></a>wall-online-p90 | 11.5 s | 1.55 s | 28.3 s | p90 | 240 |

<a id="t17-n25-f16-row17-format87-key-narrower-groups-of-three"></a>

## t = 17, n = 25, f = 16, row = 17, format = 87, key = narrower, groups of three

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="file-bytes-t17-n25-f16-row17-format87-key-narrower-groups-of-three"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row17-format87-key-narrower-groups-of-three"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row17-format87-key-narrower-groups-of-three"></a>verify-time | 316 µs | 316 µs | 317 µs | median | 496 |
| <a id="wall-load-t17-n25-f16-row17-format87-key-narrower-groups-of-three"></a>wall-load | 627 ms | 625 ms | 631 ms | median | 6 |
| <a id="wall-make-t17-n25-f16-row17-format87-key-narrower-groups-of-three"></a>wall-make | 49.1 s | 49.1 s | 49.1 s | median | 1 |
| <a id="wall-new-set-t17-n25-f16-row17-format87-key-narrower-groups-of-three"></a>wall-new-set | 228 ms | 228 ms | 230 ms | median | 6 |
