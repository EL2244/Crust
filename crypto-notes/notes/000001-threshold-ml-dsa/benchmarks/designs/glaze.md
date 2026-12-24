# Measured costs: Glaze

Keys are dealt. They are checked on all signer sets up to 11 of 15. In larger cells they are checked on the set that signs, and where the row key-check-passes shows that all tried keys passed, the first keys of these runs pass on all sets. With coins = engine the signers make the pool; with coins = dealt its making is not counted. A run uses up one pool, with a stock of blocks committed before each message, and a Commit for which a message waits counts as online. A message that outlasts the pool continues on a spare pool, whose used blocks count at the price of the first. The first-signature rows come from separate runs on pools of one block (six on the engine) with one block committed ahead. The row store is the entry for one set, at 8 bytes per value (under half when packed), with the public part, and store-pool is the pool in memory with its stock. See the [page](../../ideas/test-hidden/glaze.md), [specification](../../specs/glaze.md), [glaze-proof](../../code/glaze/proof), [glaze](../../code/glaze/core), [glaze-engine](../../code/glaze/engine).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *signers*: signers that take part, where named; *keys*: keys of the run; *of*: keys that were checked; *sets*: the check reads all signer sets of this size; *stock*: blocks committed before each message; *pool*: attempts of the pool.

Costs of this design: *attempts*: attempts up to the one that the coordinator calls, per signature; *blocks*: blocks used, per signature; *format-pass*: signatures over called attempts; *rounds-pool*: rounds of a pool; *bytes-pool*: bytes sent for a pool; *in-bytes-pool*: bytes received for it; *rounds-commit*: rounds of Commit before the message, for a signature; *store-pool*: the pool in memory with its stock; *key-check-passes*: keys that passed the check on all signer sets of this size, of those checked there.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh glaze-proof` | measured, 4 | `6902b337dfd3` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh glaze 5-of-7 7-of-10 8-of-8 12-of-12` | measured, 8 | `672a12c22e3f` |
| <a id="run-3"></a>3 | `taskset -c 0-4 bash code/bench.sh glaze-engine bench=signing 5-of-7 repeats=3` | measured, 5 | `5f144c4c6d6a` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh glaze-engine bench=signing 8-of-8 repeats=3` | measured, 8 | `5f144c4c6d6a` |
| <a id="run-5"></a>5 | `taskset -c 0-6 bash code/bench.sh glaze-engine bench=signing 7-of-10 repeats=3` | measured, 7 | `5f144c4c6d6a` |
| <a id="run-6"></a>6 | `taskset -c 0-11 bash code/bench.sh glaze-engine bench=signing 12-of-12 repeats=3` | measured, 12 | `5f144c4c6d6a` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh glaze 9-of-13 11-of-15` | measured, 8 | `672a12c22e3f` |
| <a id="run-8"></a>8 | `taskset -c 0-8 bash code/bench.sh glaze-engine bench=signing 9-of-13 repeats=3 threads=9` | measured, 9 | `5f144c4c6d6a` |
| <a id="run-9"></a>9 | `taskset -c 0-10 bash code/bench.sh glaze-engine bench=signing 11-of-15 repeats=3 threads=11` | measured, 11 | `5f144c4c6d6a` |
| <a id="run-10"></a>10 | `taskset -c 0-15 bash code/bench.sh glaze 13-of-19 format=65 keys=2 signatures=30 threads=16` | measured, 16 | `672a12c22e3f` |
| <a id="run-11"></a>11 | `taskset -c 0-15 bash code/bench.sh glaze-engine bench=signing 13-of-19 format=65 signers=13 keys=1 check=all repeats=0 threads=16` | measured, 16 | `5f144c4c6d6a` |
| <a id="run-12"></a>12 | `taskset -c 0-12 bash code/bench.sh glaze-engine bench=signing 13-of-19 format=65 signers=13 keys=1 repeats=3 threads=13` | measured, 13 | `5f144c4c6d6a` |
| <a id="run-13"></a>13 | `taskset -c 0-18 bash code/bench.sh glaze-engine bench=signing 13-of-19 format=65 signers=19 keys=1 repeats=3 threads=19` | measured, 19 | `5f144c4c6d6a` |
| <a id="run-14"></a>14 | `taskset -c 0-15 bash code/bench.sh glaze 17-of-25 format=65 signers=25 keys=2 signatures=80 threads=16` | measured, 16 | `672a12c22e3f` |
| <a id="run-15"></a>15 | `taskset -c 0-17 bash code/bench.sh glaze 17-of-25 format=65 signers=18 keys=2 signatures=30 threads=16` | measured, 18 | `672a12c22e3f` |
| <a id="run-16"></a>16 | `taskset -c 0-63 bash code/bench.sh glaze-engine bench=signing 17-of-25 format=65 signers=18 keys=1 check=all repeats=0 threads=64` | measured, 64 | `5f144c4c6d6a` |
| <a id="run-17"></a>17 | `taskset -c 0-24 bash code/bench.sh glaze-engine bench=signing 17-of-25 format=65 signers=25 keys=1 repeats=3 threads=25` | measured, 25 | `5f144c4c6d6a` |
| <a id="run-18"></a>18 | `taskset -c 0-17 bash code/bench.sh glaze-engine bench=signing 17-of-25 format=65 signers=18 keys=1 repeats=3 threads=18` | measured, 18 | `5f144c4c6d6a` |

<a id="security192-log-n13-queries27"></a>

## security = 192, log-n = 13, queries = 27

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cap-bytes-security192-log-n13-queries27"></a>cap-bytes | 12.3 kB | 12.3 kB | 12.3 kB | mean | 1 |
| <a id="commit-bytes-security192-log-n13-queries27"></a>commit-bytes | 48 B | 48 B | 48 B | mean | 1 |
| <a id="commit-bytes-sent-security192-log-n13-queries27"></a>commit-bytes-sent | 64 B | 64 B | 64 B | mean | 1 |
| <a id="commit-ms-security192-log-n13-queries27"></a>commit-ms | 62.4 ms | 62.1 ms | 62.8 ms | median | 25 |
| <a id="leaf-bytes-security192-log-n13-queries27"></a>leaf-bytes | 5.72 kB | 5.72 kB | 5.72 kB | mean | 1 |
| <a id="leaf-bytes-sent-security192-log-n13-queries27"></a>leaf-bytes-sent | 6.23 kB | 6.23 kB | 6.23 kB | mean | 1 |
| <a id="proof-bytes-security192-log-n13-queries27"></a>proof-bytes | 49.9 kB | 49.1 kB | 50.3 kB | mean | 25 |
| <a id="prove-cap-ms-security192-log-n13-queries27"></a>prove-cap-ms | 31.8 ms | 30.7 ms | 33.9 ms | median | 25 |
| <a id="prove-ms-security192-log-n13-queries27"></a>prove-ms | 85.3 ms | 84.9 ms | 87.6 ms | median | 25 |
| <a id="soundness-bits-security192-log-n13-queries27"></a>soundness-bits | 197 | 197 | 197 | mean | 1 |
| <a id="verify-ms-security192-log-n13-queries27"></a>verify-ms | 7.79 ms | 7.78 ms | 7.8 ms | median | 31 |

<a id="security228-log-n13-queries32"></a>

## security = 228, log-n = 13, queries = 32

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cap-bytes-security228-log-n13-queries32"></a>cap-bytes | 16.4 kB | 16.4 kB | 16.4 kB | mean | 1 |
| <a id="commit-bytes-security228-log-n13-queries32"></a>commit-bytes | 64 B | 64 B | 64 B | mean | 1 |
| <a id="commit-bytes-sent-security228-log-n13-queries32"></a>commit-bytes-sent | 64 B | 64 B | 64 B | mean | 1 |
| <a id="commit-ms-security228-log-n13-queries32"></a>commit-ms | 67.5 ms | 67.1 ms | 67.7 ms | median | 25 |
| <a id="leaf-bytes-security228-log-n13-queries32"></a>leaf-bytes | 5.72 kB | 5.72 kB | 5.72 kB | mean | 1 |
| <a id="leaf-bytes-sent-security228-log-n13-queries32"></a>leaf-bytes-sent | 6.24 kB | 6.24 kB | 6.24 kB | mean | 1 |
| <a id="proof-bytes-security228-log-n13-queries32"></a>proof-bytes | 63.7 kB | 63 kB | 64.4 kB | mean | 25 |
| <a id="prove-cap-ms-security228-log-n13-queries32"></a>prove-cap-ms | 37.3 ms | 36.6 ms | 39.2 ms | median | 25 |
| <a id="prove-ms-security228-log-n13-queries32"></a>prove-ms | 93.9 ms | 93 ms | 95.4 ms | median | 25 |
| <a id="soundness-bits-security228-log-n13-queries32"></a>soundness-bits | 228 | 228 | 228 | mean | 1 |
| <a id="verify-ms-security228-log-n13-queries32"></a>verify-ms | 9.3 ms | 9.24 ms | 9.32 ms | median | 31 |

<a id="t5-n7-f4-bits192-coins-dealt-key-groups-of10-sets-all"></a>

## t = 5, n = 7, f = 4, bits = 192, coins = dealt, key = groups, of = 10, sets = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="key-check-passes-t5-n7-f4-bits192-coins-dealt-key-groups-of10-sets-all"></a>key-check-passes | 10 | 10 | 10 | mean | 1 |

<a id="t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>

## t = 5, n = 7, f = 4, bits = 192, coins = dealt, key = groups, stock = 4, pool = 320

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>accept | 0.159 | 0.153 | 0.162 | mean | 574 |
| <a id="attempts-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>attempts | 6.38 | 6.16 | 6.55 | mean | 90 |
| <a id="blocks-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>blocks | 1.36 | 1.31 | 1.38 | mean | 90 |
| <a id="bytes-first-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>bytes-first | 83.2 kB | 76.5 kB | 109 kB | mean | 15 |
| <a id="bytes-later-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>bytes-later | 83.1 kB | 81.7 kB | 84.9 kB | mean | 90 |
| <a id="bytes-offline-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>bytes-offline | 20.8 kB | 19.5 kB | 21.6 kB | mean | 90 |
| <a id="bytes-online-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>bytes-online | 62.3 kB | 61.3 kB | 63.4 kB | mean | 90 |
| <a id="bytes-pool-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>bytes-pool | 8.05 kB | 8.05 kB | 8.05 kB | mean | 3 |
| <a id="coordinator-bytes-later-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>coordinator-bytes-later | 1.27 MB | 1.25 MB | 1.3 MB | mean | 90 |
| <a id="coordinator-bytes-offline-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>coordinator-bytes-offline | 1.85 kB | 1.78 kB | 1.89 kB | mean | 90 |
| <a id="coordinator-bytes-online-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>coordinator-bytes-online | 1.27 MB | 1.25 MB | 1.3 MB | mean | 90 |
| <a id="cpu-coordinator-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>cpu-coordinator | 5.37 ms | 5.29 ms | 5.42 ms | median | 90 |
| <a id="cpu-coordinator-offline-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>cpu-coordinator-offline | 0.785 µs | 0.747 µs | 0.854 µs | median | 90 |
| <a id="cpu-coordinator-online-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>cpu-coordinator-online | 5.37 ms | 5.29 ms | 5.42 ms | median | 90 |
| <a id="cpu-party-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>cpu-party | 466 ms | 460 ms | 467 ms | median | 90 |
| <a id="cpu-party-mean-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>cpu-party-mean | 463 ms | 456 ms | 464 ms | median | 90 |
| <a id="cpu-party-mean-offline-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>cpu-party-mean-offline | 212 ms | 205 ms | 213 ms | median | 90 |
| <a id="cpu-party-mean-online-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>cpu-party-mean-online | 252 ms | 250 ms | 253 ms | median | 90 |
| <a id="cpu-party-offline-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>cpu-party-offline | 213 ms | 206 ms | 215 ms | median | 90 |
| <a id="cpu-party-online-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>cpu-party-online | 255 ms | 253 ms | 255 ms | median | 90 |
| <a id="format-pass-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>format-pass | 0.989 | 0.967 | 1 | mean | 91 |
| <a id="in-bytes-later-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>in-bytes-later | 254 kB | 251 kB | 260 kB | mean | 90 |
| <a id="in-bytes-offline-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>in-bytes-offline | 370 B | 357 B | 377 B | mean | 90 |
| <a id="in-bytes-online-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>in-bytes-online | 254 kB | 250 kB | 260 kB | mean | 90 |
| <a id="in-bytes-pool-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>in-bytes-pool | 9.58 kB | 9.58 kB | 9.58 kB | mean | 3 |
| <a id="rounds-commit-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>rounds-commit | 1.33 | 1.25 | 1.38 | mean | 90 |
| <a id="rounds-online-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>rounds-online | 4.76 | 4.69 | 4.83 | mean | 90 |
| <a id="rounds-online-p90-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>rounds-online-p90 | 6 | 4 | 12 | p90 | 90 |
| <a id="rounds-pool-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>rounds-pool | 6 | 6 | 6 | mean | 3 |
| <a id="store-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>store | 50.3 kB | 50.3 kB | 50.3 kB | mean | 1 |
| <a id="store-pool-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>store-pool | 3.08 MB | 3.08 MB | 3.08 MB | mean | 1 |
| <a id="verify-bytes-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="wall-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>wall | 478 ms | 472 ms | 479 ms | median | 90 |
| <a id="wall-first-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>wall-first | 414 ms | 410 ms | 597 ms | median | 15 |
| <a id="wall-offline-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>wall-offline | 214 ms | 208 ms | 216 ms | median | 90 |
| <a id="wall-online-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>wall-online | 264 ms | 263 ms | 264 ms | median | 90 |
| <a id="wall-online-p90-t5-n7-f4-bits192-coins-dealt-key-groups-stock4-pool320"></a>wall-online-p90 | 291 ms | 249 ms | 512 ms | p90 | 90 |

<a id="t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>

## t = 5, n = 7, f = 4, bits = 192, coins = engine, key = groups, stock = 4, pool = 16384

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>accept | 0.131 | 0.13 | 0.132 | mean | 31623 |
| <a id="attempts-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>attempts | 7.83 | 7.76 | 7.88 | mean | 4041 |
| <a id="blocks-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>blocks | 1.52 | 1.52 | 1.53 | mean | 4041 |
| <a id="bytes-first-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>bytes-first | 9.53 MB | 9.5 MB | 9.59 MB | mean | 3 |
| <a id="bytes-later-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>bytes-later | 106 kB | 106 kB | 106 kB | mean | 4041 |
| <a id="bytes-offline-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>bytes-offline | 41.9 kB | 41.8 kB | 42.1 kB | mean | 4041 |
| <a id="bytes-online-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>bytes-online | 63.9 kB | 63.7 kB | 64.1 kB | mean | 4041 |
| <a id="bytes-pool-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>bytes-pool | 25.3 MB | 25.3 MB | 25.3 MB | mean | 3 |
| <a id="coordinator-bytes-later-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>coordinator-bytes-later | 1.4 MB | 1.39 MB | 1.4 MB | mean | 4041 |
| <a id="coordinator-bytes-offline-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>coordinator-bytes-offline | 81.4 kB | 81.3 kB | 81.7 kB | mean | 4041 |
| <a id="coordinator-bytes-online-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>coordinator-bytes-online | 1.31 MB | 1.31 MB | 1.32 MB | mean | 4041 |
| <a id="cpu-coordinator-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>cpu-coordinator | 5.99 ms | 5.93 ms | 6.04 ms | median | 4041 |
| <a id="cpu-coordinator-offline-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>cpu-coordinator-offline | 376 µs | 372 µs | 434 µs | median | 4041 |
| <a id="cpu-coordinator-online-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>cpu-coordinator-online | 5.6 ms | 5.55 ms | 5.61 ms | median | 4041 |
| <a id="cpu-party-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>cpu-party | 501 ms | 490 ms | 504 ms | median | 4041 |
| <a id="cpu-party-mean-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>cpu-party-mean | 495 ms | 487 ms | 498 ms | median | 4041 |
| <a id="cpu-party-mean-offline-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>cpu-party-mean-offline | 231 ms | 229 ms | 237 ms | median | 4041 |
| <a id="cpu-party-mean-online-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>cpu-party-mean-online | 258 ms | 255 ms | 261 ms | median | 4041 |
| <a id="cpu-party-offline-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>cpu-party-offline | 233 ms | 230 ms | 240 ms | median | 4041 |
| <a id="cpu-party-online-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>cpu-party-online | 261 ms | 257 ms | 264 ms | median | 4041 |
| <a id="format-pass-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>format-pass | 0.975 | 0.973 | 0.978 | mean | 4143 |
| <a id="in-bytes-later-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>in-bytes-later | 279 kB | 279 kB | 280 kB | mean | 4041 |
| <a id="in-bytes-offline-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>in-bytes-offline | 16.4 kB | 16.3 kB | 16.4 kB | mean | 4041 |
| <a id="in-bytes-online-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>in-bytes-online | 263 kB | 262 kB | 263 kB | mean | 4041 |
| <a id="in-bytes-pool-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>in-bytes-pool | 22 MB | 22 MB | 22 MB | mean | 3 |
| <a id="rounds-commit-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>rounds-commit | 1.5 | 1.49 | 1.5 | mean | 4041 |
| <a id="rounds-online-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>rounds-online | 5.11 | 5.11 | 5.12 | mean | 4041 |
| <a id="rounds-online-p90-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>rounds-online-p90 | 8 | 4 | 22 | p90 | 4041 |
| <a id="rounds-pool-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>rounds-pool | 26 | 26 | 26 | mean | 3 |
| <a id="store-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>store | 50.3 kB | 50.3 kB | 50.3 kB | mean | 1 |
| <a id="store-pool-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>store-pool | 111 MB | 111 MB | 111 MB | mean | 1 |
| <a id="verify-bytes-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>verify-time | 202 µs | 202 µs | 203 µs | median | 992 |
| <a id="wall-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>wall | 527 ms | 508 ms | 528 ms | median | 4041 |
| <a id="wall-first-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>wall-first | 4.16 s | 4.06 s | 4.31 s | median | 3 |
| <a id="wall-offline-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>wall-offline | 240 ms | 234 ms | 246 ms | median | 4041 |
| <a id="wall-online-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>wall-online | 276 ms | 269 ms | 281 ms | median | 4041 |
| <a id="wall-online-p90-t5-n7-f4-bits192-coins-engine-key-groups-stock4-pool16384"></a>wall-online-p90 | 334 ms | 248 ms | 1.14 s | p90 | 4041 |

<a id="t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>

## t = 8, n = 8, f = 7, bits = 192, coins = dealt, key = dealt, stock = 4, pool = 480

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>accept | 0.0832 | 0.0765 | 0.0948 | mean | 998 |
| <a id="attempts-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>attempts | 12.2 | 10.5 | 13.2 | mean | 82 |
| <a id="blocks-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>blocks | 1.5 | 1.29 | 1.64 | mean | 82 |
| <a id="bytes-first-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>bytes-first | 89.5 kB | 84.5 kB | 109 kB | mean | 15 |
| <a id="bytes-later-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>bytes-later | 97.2 kB | 91.6 kB | 102 kB | mean | 82 |
| <a id="bytes-offline-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>bytes-offline | 34 kB | 30.2 kB | 36.5 kB | mean | 82 |
| <a id="bytes-online-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>bytes-online | 63.3 kB | 61.4 kB | 65.7 kB | mean | 82 |
| <a id="bytes-pool-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>bytes-pool | 11.9 kB | 11.9 kB | 11.9 kB | mean | 3 |
| <a id="coordinator-bytes-later-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>coordinator-bytes-later | 3.55 MB | 3.47 MB | 3.67 MB | mean | 82 |
| <a id="coordinator-bytes-offline-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>coordinator-bytes-offline | 4.75 kB | 4.1 kB | 5.19 kB | mean | 82 |
| <a id="coordinator-bytes-online-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>coordinator-bytes-online | 3.55 MB | 3.47 MB | 3.66 MB | mean | 82 |
| <a id="cpu-coordinator-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>cpu-coordinator | 7.94 ms | 7.47 ms | 7.99 ms | median | 82 |
| <a id="cpu-coordinator-offline-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>cpu-coordinator-offline | 1.5 µs | 1.35 µs | 1.53 µs | median | 82 |
| <a id="cpu-coordinator-online-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>cpu-coordinator-online | 7.94 ms | 7.46 ms | 7.99 ms | median | 82 |
| <a id="cpu-party-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>cpu-party | 696 ms | 651 ms | 699 ms | median | 82 |
| <a id="cpu-party-mean-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>cpu-party-mean | 686 ms | 644 ms | 692 ms | median | 82 |
| <a id="cpu-party-mean-offline-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>cpu-party-mean-offline | 317 ms | 288 ms | 317 ms | median | 82 |
| <a id="cpu-party-mean-online-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>cpu-party-mean-online | 370 ms | 356 ms | 375 ms | median | 82 |
| <a id="cpu-party-offline-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>cpu-party-offline | 321 ms | 292 ms | 322 ms | median | 82 |
| <a id="cpu-party-online-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>cpu-party-online | 377 ms | 361 ms | 380 ms | median | 82 |
| <a id="format-pass-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>format-pass | 0.988 | 0.962 | 1 | mean | 83 |
| <a id="in-bytes-later-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>in-bytes-later | 444 kB | 434 kB | 459 kB | mean | 82 |
| <a id="in-bytes-offline-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>in-bytes-offline | 594 B | 513 B | 649 B | mean | 82 |
| <a id="in-bytes-online-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>in-bytes-online | 443 kB | 434 kB | 458 kB | mean | 82 |
| <a id="in-bytes-pool-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>in-bytes-pool | 14.5 kB | 14.5 kB | 14.5 kB | mean | 3 |
| <a id="rounds-commit-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>rounds-commit | 1.45 | 1.29 | 1.56 | mean | 82 |
| <a id="rounds-online-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>rounds-online | 5.07 | 4.58 | 5.44 | mean | 82 |
| <a id="rounds-online-p90-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>rounds-online-p90 | 8 | 4 | 13 | p90 | 82 |
| <a id="rounds-pool-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>rounds-pool | 6 | 6 | 6 | mean | 3 |
| <a id="store-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>store | 50.3 kB | 50.3 kB | 50.3 kB | mean | 1 |
| <a id="store-pool-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>store-pool | 4.65 MB | 4.65 MB | 4.65 MB | mean | 1 |
| <a id="verify-bytes-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>verify-time | 201 µs | 201 µs | 208 µs | median | 992 |
| <a id="wall-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>wall | 729 ms | 679 ms | 730 ms | median | 82 |
| <a id="wall-first-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>wall-first | 560 ms | 550 ms | 565 ms | median | 15 |
| <a id="wall-offline-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>wall-offline | 328 ms | 297 ms | 330 ms | median | 82 |
| <a id="wall-online-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>wall-online | 399 ms | 381 ms | 400 ms | median | 82 |
| <a id="wall-online-p90-t8-n8-f7-bits192-coins-dealt-key-dealt-stock4-pool480"></a>wall-online-p90 | 443 ms | 354 ms | 873 ms | p90 | 82 |

<a id="t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>

## t = 8, n = 8, f = 7, bits = 192, coins = engine, key = dealt, stock = 4, pool = 16380

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>accept | 0.0847 | 0.0831 | 0.088 | mean | 31611 |
| <a id="attempts-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>attempts | 12.1 | 11.6 | 12.4 | mean | 2612 |
| <a id="blocks-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>blocks | 1.57 | 1.54 | 1.58 | mean | 2612 |
| <a id="bytes-first-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>bytes-first | 9.53 MB | 9.51 MB | 9.56 MB | mean | 3 |
| <a id="bytes-later-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>bytes-later | 130 kB | 128 kB | 131 kB | mean | 2612 |
| <a id="bytes-offline-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>bytes-offline | 65.4 kB | 64.4 kB | 66.1 kB | mean | 2612 |
| <a id="bytes-online-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>bytes-online | 64.3 kB | 63.7 kB | 64.7 kB | mean | 2612 |
| <a id="bytes-pool-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>bytes-pool | 26.1 MB | 26.1 MB | 26.1 MB | mean | 3 |
| <a id="coordinator-bytes-later-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>coordinator-bytes-later | 3.85 MB | 3.82 MB | 3.87 MB | mean | 2612 |
| <a id="coordinator-bytes-offline-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>coordinator-bytes-offline | 208 kB | 204 kB | 210 kB | mean | 2612 |
| <a id="coordinator-bytes-online-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>coordinator-bytes-online | 3.64 MB | 3.61 MB | 3.66 MB | mean | 2612 |
| <a id="cpu-coordinator-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-coordinator | 8.69 ms | 8.65 ms | 8.72 ms | median | 2612 |
| <a id="cpu-coordinator-offline-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-coordinator-offline | 837 µs | 825 µs | 844 µs | median | 2612 |
| <a id="cpu-coordinator-online-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-coordinator-online | 7.88 ms | 7.81 ms | 7.9 ms | median | 2612 |
| <a id="cpu-party-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-party | 669 ms | 661 ms | 670 ms | median | 2612 |
| <a id="cpu-party-mean-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-party-mean | 668 ms | 660 ms | 669 ms | median | 2612 |
| <a id="cpu-party-mean-offline-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-party-mean-offline | 302 ms | 300 ms | 303 ms | median | 2612 |
| <a id="cpu-party-mean-online-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-party-mean-online | 364 ms | 358 ms | 366 ms | median | 2612 |
| <a id="cpu-party-offline-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-party-offline | 303 ms | 301 ms | 304 ms | median | 2612 |
| <a id="cpu-party-online-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-party-online | 365 ms | 359 ms | 367 ms | median | 2612 |
| <a id="format-pass-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>format-pass | 0.975 | 0.971 | 0.981 | mean | 2679 |
| <a id="in-bytes-later-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>in-bytes-later | 481 kB | 477 kB | 484 kB | mean | 2612 |
| <a id="in-bytes-offline-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>in-bytes-offline | 26.2 kB | 25.7 kB | 26.5 kB | mean | 2612 |
| <a id="in-bytes-online-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>in-bytes-online | 455 kB | 452 kB | 457 kB | mean | 2612 |
| <a id="in-bytes-pool-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>in-bytes-pool | 22.8 MB | 22.8 MB | 22.8 MB | mean | 3 |
| <a id="rounds-commit-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>rounds-commit | 1.54 | 1.52 | 1.55 | mean | 2612 |
| <a id="rounds-online-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>rounds-online | 5.22 | 5.14 | 5.27 | mean | 2612 |
| <a id="rounds-online-p90-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>rounds-online-p90 | 8 | 4 | 27 | p90 | 2612 |
| <a id="rounds-pool-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>rounds-pool | 27 | 27 | 27 | mean | 3 |
| <a id="store-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>store | 50.3 kB | 50.3 kB | 50.3 kB | mean | 1 |
| <a id="store-pool-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>store-pool | 111 MB | 111 MB | 111 MB | mean | 1 |
| <a id="verify-bytes-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>verify-time | 202 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>wall | 690 ms | 684 ms | 692 ms | median | 2612 |
| <a id="wall-first-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>wall-first | 4.62 s | 4.48 s | 4.63 s | median | 3 |
| <a id="wall-offline-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>wall-offline | 308 ms | 307 ms | 309 ms | median | 2612 |
| <a id="wall-online-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>wall-online | 380 ms | 376 ms | 383 ms | median | 2612 |
| <a id="wall-online-p90-t8-n8-f7-bits192-coins-engine-key-dealt-stock4-pool16380"></a>wall-online-p90 | 460 ms | 338 ms | 1.64 s | p90 | 2612 |

<a id="t7-n10-f6-bits192-coins-dealt-key-groups-of10-sets-all"></a>

## t = 7, n = 10, f = 6, bits = 192, coins = dealt, key = groups, of = 10, sets = all

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="key-check-passes-t7-n10-f6-bits192-coins-dealt-key-groups-of10-sets-all"></a>key-check-passes | 10 | 10 | 10 | mean | 1 |

<a id="t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>

## t = 7, n = 10, f = 6, bits = 192, coins = dealt, key = groups, stock = 4, pool = 720

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>accept | 0.0585 | 0.0557 | 0.0604 | mean | 1420 |
| <a id="attempts-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>attempts | 18.4 | 17.9 | 19.4 | mean | 77 |
| <a id="blocks-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>blocks | 1.6 | 1.56 | 1.64 | mean | 77 |
| <a id="bytes-first-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>bytes-first | 113 kB | 96.4 kB | 168 kB | mean | 15 |
| <a id="bytes-later-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>bytes-later | 122 kB | 121 kB | 124 kB | mean | 77 |
| <a id="bytes-offline-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>bytes-offline | 54.2 kB | 52 kB | 56.1 kB | mean | 77 |
| <a id="bytes-online-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>bytes-online | 68 kB | 67.7 kB | 68.6 kB | mean | 77 |
| <a id="bytes-pool-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>bytes-pool | 17.6 kB | 17.6 kB | 17.6 kB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>coordinator-bytes-later | 3.01 MB | 2.99 MB | 3.02 MB | mean | 77 |
| <a id="coordinator-bytes-offline-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>coordinator-bytes-offline | 5.94 kB | 5.78 kB | 6.1 kB | mean | 77 |
| <a id="coordinator-bytes-online-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>coordinator-bytes-online | 3 MB | 2.98 MB | 3.02 MB | mean | 77 |
| <a id="cpu-coordinator-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>cpu-coordinator | 9.56 ms | 9.54 ms | 9.68 ms | median | 77 |
| <a id="cpu-coordinator-offline-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>cpu-coordinator-offline | 1.99 µs | 1.97 µs | 2.44 µs | median | 77 |
| <a id="cpu-coordinator-online-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>cpu-coordinator-online | 9.55 ms | 9.54 ms | 9.68 ms | median | 77 |
| <a id="cpu-party-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>cpu-party | 823 ms | 814 ms | 831 ms | median | 77 |
| <a id="cpu-party-mean-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>cpu-party-mean | 818 ms | 809 ms | 824 ms | median | 77 |
| <a id="cpu-party-mean-offline-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>cpu-party-mean-offline | 422 ms | 412 ms | 427 ms | median | 77 |
| <a id="cpu-party-mean-online-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>cpu-party-mean-online | 397 ms | 397 ms | 398 ms | median | 77 |
| <a id="cpu-party-offline-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>cpu-party-offline | 425 ms | 416 ms | 432 ms | median | 77 |
| <a id="cpu-party-online-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>cpu-party-online | 400 ms | 400 ms | 400 ms | median | 77 |
| <a id="format-pass-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>format-pass | 0.928 | 0.926 | 0.931 | mean | 83 |
| <a id="in-bytes-later-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>in-bytes-later | 429 kB | 427 kB | 432 kB | mean | 77 |
| <a id="in-bytes-offline-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>in-bytes-offline | 848 B | 825 B | 871 B | mean | 77 |
| <a id="in-bytes-online-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>in-bytes-online | 429 kB | 426 kB | 431 kB | mean | 77 |
| <a id="in-bytes-pool-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>in-bytes-pool | 19.9 kB | 19.9 kB | 19.9 kB | mean | 3 |
| <a id="rounds-commit-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>rounds-commit | 1.55 | 1.48 | 1.6 | mean | 77 |
| <a id="rounds-online-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>rounds-online | 5.4 | 5.33 | 5.48 | mean | 77 |
| <a id="rounds-online-p90-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>rounds-online-p90 | 8.8 | 4 | 13 | p90 | 77 |
| <a id="rounds-pool-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>rounds-pool | 6 | 6 | 6 | mean | 3 |
| <a id="store-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>store | 50.4 kB | 50.4 kB | 50.4 kB | mean | 1 |
| <a id="store-pool-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>store-pool | 6.9 MB | 6.9 MB | 6.9 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>wall | 860 ms | 846 ms | 860 ms | median | 77 |
| <a id="wall-first-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>wall-first | 636 ms | 624 ms | 970 ms | median | 15 |
| <a id="wall-offline-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>wall-offline | 436 ms | 424 ms | 440 ms | median | 77 |
| <a id="wall-online-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>wall-online | 418 ms | 418 ms | 421 ms | median | 77 |
| <a id="wall-online-p90-t7-n10-f6-bits192-coins-dealt-key-groups-stock4-pool720"></a>wall-online-p90 | 640 ms | 352 ms | 884 ms | p90 | 77 |

<a id="t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>

## t = 7, n = 10, f = 6, bits = 192, coins = engine, key = groups, stock = 4, pool = 16380

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>accept | 0.0612 | 0.0588 | 0.0632 | mean | 30136 |
| <a id="attempts-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>attempts | 17.3 | 16.6 | 18.2 | mean | 1741 |
| <a id="blocks-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>blocks | 1.57 | 1.53 | 1.62 | mean | 1741 |
| <a id="bytes-first-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>bytes-first | 9.59 MB | 9.53 MB | 9.67 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>bytes-later | 166 kB | 163 kB | 170 kB | mean | 1741 |
| <a id="bytes-offline-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>bytes-offline | 99.5 kB | 97.3 kB | 103 kB | mean | 1741 |
| <a id="bytes-online-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>bytes-online | 66.7 kB | 65.9 kB | 67.5 kB | mean | 1741 |
| <a id="bytes-pool-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>bytes-pool | 26.8 MB | 26.8 MB | 26.8 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>coordinator-bytes-later | 3.25 MB | 3.21 MB | 3.3 MB | mean | 1741 |
| <a id="coordinator-bytes-offline-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>coordinator-bytes-offline | 280 kB | 273 kB | 289 kB | mean | 1741 |
| <a id="coordinator-bytes-online-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>coordinator-bytes-online | 2.98 MB | 2.94 MB | 3.01 MB | mean | 1741 |
| <a id="cpu-coordinator-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-coordinator | 10.6 ms | 10.5 ms | 10.7 ms | median | 1741 |
| <a id="cpu-coordinator-offline-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-coordinator-offline | 1.16 ms | 1.14 ms | 1.18 ms | median | 1741 |
| <a id="cpu-coordinator-online-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-coordinator-online | 9.48 ms | 9.32 ms | 9.54 ms | median | 1741 |
| <a id="cpu-party-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-party | 806 ms | 791 ms | 824 ms | median | 1741 |
| <a id="cpu-party-mean-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-mean | 803 ms | 789 ms | 818 ms | median | 1741 |
| <a id="cpu-party-mean-offline-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-mean-offline | 407 ms | 402 ms | 414 ms | median | 1741 |
| <a id="cpu-party-mean-online-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-mean-online | 384 ms | 380 ms | 404 ms | median | 1741 |
| <a id="cpu-party-offline-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-offline | 410 ms | 404 ms | 416 ms | median | 1741 |
| <a id="cpu-party-online-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-online | 384 ms | 380 ms | 408 ms | median | 1741 |
| <a id="format-pass-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>format-pass | 0.944 | 0.935 | 0.953 | mean | 1844 |
| <a id="in-bytes-later-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>in-bytes-later | 465 kB | 459 kB | 472 kB | mean | 1741 |
| <a id="in-bytes-offline-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>in-bytes-offline | 40.2 kB | 39.3 kB | 41.5 kB | mean | 1741 |
| <a id="in-bytes-online-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>in-bytes-online | 425 kB | 420 kB | 430 kB | mean | 1741 |
| <a id="in-bytes-pool-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>in-bytes-pool | 23.3 MB | 23.3 MB | 23.3 MB | mean | 3 |
| <a id="rounds-commit-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>rounds-commit | 1.54 | 1.51 | 1.59 | mean | 1741 |
| <a id="rounds-online-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>rounds-online | 5.28 | 5.19 | 5.41 | mean | 1741 |
| <a id="rounds-online-p90-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>rounds-online-p90 | 8 | 4 | 22 | p90 | 1741 |
| <a id="rounds-pool-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>rounds-pool | 28 | 28 | 28 | mean | 3 |
| <a id="store-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>store | 50.4 kB | 50.4 kB | 50.4 kB | mean | 1 |
| <a id="store-pool-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>store-pool | 112 MB | 112 MB | 112 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>verify-time | 202 µs | 202 µs | 202 µs | median | 992 |
| <a id="wall-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>wall | 827 ms | 812 ms | 855 ms | median | 1741 |
| <a id="wall-first-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>wall-first | 5.48 s | 5.02 s | 5.6 s | median | 3 |
| <a id="wall-offline-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>wall-offline | 423 ms | 414 ms | 425 ms | median | 1741 |
| <a id="wall-online-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>wall-online | 400 ms | 396 ms | 430 ms | median | 1741 |
| <a id="wall-online-p90-t7-n10-f6-bits192-coins-engine-key-groups-stock4-pool16380"></a>wall-online-p90 | 580 ms | 354 ms | 1.84 s | p90 | 1741 |

<a id="t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>

## t = 12, n = 12, f = 11, bits = 192, coins = dealt, key = dealt, stock = 4, pool = 1400

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>accept | 0.0327 | 0.0298 | 0.0373 | mean | 2540 |
| <a id="attempts-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>attempts | 33.4 | 29.9 | 37.2 | mean | 76 |
| <a id="blocks-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>blocks | 1.59 | 1.48 | 1.78 | mean | 76 |
| <a id="bytes-first-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>bytes-first | 184 kB | 130 kB | 336 kB | mean | 15 |
| <a id="bytes-later-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>bytes-later | 176 kB | 163 kB | 194 kB | mean | 76 |
| <a id="bytes-offline-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>bytes-offline | 107 kB | 101 kB | 116 kB | mean | 76 |
| <a id="bytes-online-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>bytes-online | 69.2 kB | 61.8 kB | 78.3 kB | mean | 76 |
| <a id="bytes-pool-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>bytes-pool | 34 kB | 34 kB | 34 kB | mean | 3 |
| <a id="coordinator-bytes-later-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>coordinator-bytes-later | 9.64 MB | 8.84 MB | 10.4 MB | mean | 76 |
| <a id="coordinator-bytes-offline-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>coordinator-bytes-offline | 18.8 kB | 17.5 kB | 21.1 kB | mean | 76 |
| <a id="coordinator-bytes-online-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>coordinator-bytes-online | 9.62 MB | 8.83 MB | 10.4 MB | mean | 76 |
| <a id="cpu-coordinator-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>cpu-coordinator | 21.2 ms | 20.7 ms | 22.6 ms | median | 76 |
| <a id="cpu-coordinator-offline-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>cpu-coordinator-offline | 6.4 µs | 5.91 µs | 7.75 µs | median | 76 |
| <a id="cpu-coordinator-online-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>cpu-coordinator-online | 21.2 ms | 20.7 ms | 22.6 ms | median | 76 |
| <a id="cpu-party-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>cpu-party | 1.35 s | 1.32 s | 1.44 s | median | 76 |
| <a id="cpu-party-mean-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>cpu-party-mean | 1.35 s | 1.31 s | 1.43 s | median | 76 |
| <a id="cpu-party-mean-offline-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>cpu-party-mean-offline | 709 ms | 695 ms | 748 ms | median | 76 |
| <a id="cpu-party-mean-online-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>cpu-party-mean-online | 638 ms | 613 ms | 682 ms | median | 76 |
| <a id="cpu-party-offline-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>cpu-party-offline | 718 ms | 703 ms | 754 ms | median | 76 |
| <a id="cpu-party-online-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>cpu-party-online | 643 ms | 619 ms | 687 ms | median | 76 |
| <a id="format-pass-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>format-pass | 0.916 | 0.852 | 1 | mean | 83 |
| <a id="in-bytes-later-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>in-bytes-later | 803 kB | 737 kB | 868 kB | mean | 76 |
| <a id="in-bytes-offline-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>in-bytes-offline | 1.57 kB | 1.46 kB | 1.76 kB | mean | 76 |
| <a id="in-bytes-online-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>in-bytes-online | 801 kB | 736 kB | 866 kB | mean | 76 |
| <a id="in-bytes-pool-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>in-bytes-pool | 38.1 kB | 38.1 kB | 38.1 kB | mean | 3 |
| <a id="rounds-commit-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>rounds-commit | 1.57 | 1.48 | 1.7 | mean | 76 |
| <a id="rounds-online-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>rounds-online | 5.39 | 4.96 | 6 | mean | 76 |
| <a id="rounds-online-p90-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>rounds-online-p90 | 8 | 4 | 17 | p90 | 76 |
| <a id="rounds-pool-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>rounds-pool | 6 | 6 | 6 | mean | 3 |
| <a id="store-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>store | 50.5 kB | 50.5 kB | 50.5 kB | mean | 1 |
| <a id="store-pool-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>store-pool | 13.4 MB | 13.4 MB | 13.4 MB | mean | 1 |
| <a id="verify-bytes-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="wall-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>wall | 1.44 s | 1.4 s | 1.52 s | median | 76 |
| <a id="wall-first-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>wall-first | 1.05 s | 1.03 s | 1.89 s | median | 15 |
| <a id="wall-offline-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>wall-offline | 747 ms | 729 ms | 776 ms | median | 76 |
| <a id="wall-online-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>wall-online | 698 ms | 668 ms | 741 ms | median | 76 |
| <a id="wall-online-p90-t12-n12-f11-bits192-coins-dealt-key-dealt-stock4-pool1400"></a>wall-online-p90 | 871 ms | 564 ms | 2.4 s | p90 | 76 |

<a id="t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>

## t = 12, n = 12, f = 11, bits = 192, coins = engine, key = dealt, stock = 4, pool = 16380

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>accept | 0.0324 | 0.0311 | 0.0333 | mean | 29381 |
| <a id="attempts-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>attempts | 33.9 | 33.6 | 34.5 | mean | 866 |
| <a id="blocks-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>blocks | 1.62 | 1.61 | 1.62 | mean | 866 |
| <a id="bytes-first-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>bytes-first | 9.68 MB | 9.64 MB | 9.77 MB | mean | 3 |
| <a id="bytes-later-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>bytes-later | 276 kB | 275 kB | 277 kB | mean | 866 |
| <a id="bytes-offline-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>bytes-offline | 205 kB | 204 kB | 206 kB | mean | 866 |
| <a id="bytes-online-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>bytes-online | 70.9 kB | 69.1 kB | 72.7 kB | mean | 866 |
| <a id="bytes-pool-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>bytes-pool | 28.5 MB | 28.5 MB | 28.5 MB | mean | 3 |
| <a id="coordinator-bytes-later-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>coordinator-bytes-later | 10.8 MB | 10.6 MB | 11 MB | mean | 866 |
| <a id="coordinator-bytes-offline-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>coordinator-bytes-offline | 1.03 MB | 1.03 MB | 1.03 MB | mean | 866 |
| <a id="coordinator-bytes-online-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>coordinator-bytes-online | 9.77 MB | 9.57 MB | 9.93 MB | mean | 866 |
| <a id="cpu-coordinator-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-coordinator | 25.2 ms | 25.2 ms | 25.4 ms | median | 866 |
| <a id="cpu-coordinator-offline-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-coordinator-offline | 3.42 ms | 3.42 ms | 3.58 ms | median | 866 |
| <a id="cpu-coordinator-online-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-coordinator-online | 21.8 ms | 21.8 ms | 21.8 ms | median | 866 |
| <a id="cpu-party-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-party | 1.37 s | 1.36 s | 1.37 s | median | 866 |
| <a id="cpu-party-mean-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-party-mean | 1.36 s | 1.36 s | 1.36 s | median | 866 |
| <a id="cpu-party-mean-offline-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-party-mean-offline | 715 ms | 712 ms | 716 ms | median | 866 |
| <a id="cpu-party-mean-online-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-party-mean-online | 645 ms | 643 ms | 651 ms | median | 866 |
| <a id="cpu-party-offline-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-party-offline | 719 ms | 716 ms | 719 ms | median | 866 |
| <a id="cpu-party-online-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>cpu-party-online | 647 ms | 646 ms | 653 ms | median | 866 |
| <a id="format-pass-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>format-pass | 0.91 | 0.892 | 0.932 | mean | 952 |
| <a id="in-bytes-later-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>in-bytes-later | 901 kB | 884 kB | 913 kB | mean | 866 |
| <a id="in-bytes-offline-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>in-bytes-offline | 86.4 kB | 86 kB | 86.6 kB | mean | 866 |
| <a id="in-bytes-online-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>in-bytes-online | 814 kB | 798 kB | 827 kB | mean | 866 |
| <a id="in-bytes-pool-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>in-bytes-pool | 24.9 MB | 24.9 MB | 24.9 MB | mean | 3 |
| <a id="rounds-commit-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>rounds-commit | 1.58 | 1.57 | 1.59 | mean | 866 |
| <a id="rounds-online-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>rounds-online | 5.48 | 5.43 | 5.51 | mean | 866 |
| <a id="rounds-online-p90-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>rounds-online-p90 | 8 | 4 | 26 | p90 | 866 |
| <a id="rounds-pool-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>rounds-pool | 30 | 30 | 30 | mean | 3 |
| <a id="store-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>store | 50.5 kB | 50.5 kB | 50.5 kB | mean | 1 |
| <a id="store-pool-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>store-pool | 114 MB | 114 MB | 114 MB | mean | 1 |
| <a id="verify-bytes-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>verify-time | 202 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>wall | 1.42 s | 1.42 s | 1.43 s | median | 866 |
| <a id="wall-first-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>wall-first | 5.11 s | 5.1 s | 5.58 s | median | 3 |
| <a id="wall-offline-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>wall-offline | 734 ms | 734 ms | 736 ms | median | 866 |
| <a id="wall-online-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>wall-online | 684 ms | 681 ms | 693 ms | median | 866 |
| <a id="wall-online-p90-t12-n12-f11-bits192-coins-engine-key-dealt-stock4-pool16380"></a>wall-online-p90 | 985 ms | 554 ms | 3.84 s | p90 | 866 |

<a id="t9-n13-f8-bits192-coins-dealt-key-groups-of3-sets-all"></a>

## t = 9, n = 13, f = 8, bits = 192, coins = dealt, key = groups, of = 3, sets = all

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="key-check-passes-t9-n13-f8-bits192-coins-dealt-key-groups-of3-sets-all"></a>key-check-passes | 3 | 3 | 3 | mean | 1 |

<a id="t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>

## t = 9, n = 13, f = 8, bits = 192, coins = dealt, key = groups, stock = 4, pool = 1640

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>accept | 0.0251 | 0.0213 | 0.0303 | mean | 3392 |
| <a id="attempts-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>attempts | 45.8 | 39.4 | 53.1 | mean | 74 |
| <a id="blocks-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>blocks | 1.7 | 1.58 | 1.91 | mean | 74 |
| <a id="bytes-first-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>bytes-first | 188 kB | 141 kB | 444 kB | mean | 15 |
| <a id="bytes-later-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>bytes-later | 207 kB | 199 kB | 223 kB | mean | 74 |
| <a id="bytes-offline-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>bytes-offline | 129 kB | 123 kB | 139 kB | mean | 74 |
| <a id="bytes-online-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>bytes-online | 77.4 kB | 72.4 kB | 83.6 kB | mean | 74 |
| <a id="bytes-pool-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>bytes-pool | 39.7 kB | 39.7 kB | 39.7 kB | mean | 3 |
| <a id="coordinator-bytes-later-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>coordinator-bytes-later | 6 MB | 5.84 MB | 6.09 MB | mean | 74 |
| <a id="coordinator-bytes-offline-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>coordinator-bytes-offline | 16.9 kB | 15.6 kB | 18.9 kB | mean | 74 |
| <a id="coordinator-bytes-online-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>coordinator-bytes-online | 5.99 MB | 5.82 MB | 6.08 MB | mean | 74 |
| <a id="cpu-coordinator-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>cpu-coordinator | 20.3 ms | 20.1 ms | 21.6 ms | median | 74 |
| <a id="cpu-coordinator-offline-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>cpu-coordinator-offline | 6.47 µs | 5.83 µs | 6.48 µs | median | 74 |
| <a id="cpu-coordinator-online-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>cpu-coordinator-online | 20.3 ms | 20.1 ms | 21.6 ms | median | 74 |
| <a id="cpu-party-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>cpu-party | 1.46 s | 1.45 s | 1.55 s | median | 74 |
| <a id="cpu-party-mean-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>cpu-party-mean | 1.46 s | 1.44 s | 1.55 s | median | 74 |
| <a id="cpu-party-mean-offline-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>cpu-party-mean-offline | 841 ms | 825 ms | 882 ms | median | 74 |
| <a id="cpu-party-mean-online-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>cpu-party-mean-online | 624 ms | 619 ms | 670 ms | median | 74 |
| <a id="cpu-party-offline-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>cpu-party-offline | 843 ms | 829 ms | 884 ms | median | 74 |
| <a id="cpu-party-online-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>cpu-party-online | 625 ms | 621 ms | 675 ms | median | 74 |
| <a id="format-pass-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>format-pass | 0.871 | 0.839 | 0.893 | mean | 85 |
| <a id="in-bytes-later-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>in-bytes-later | 667 kB | 649 kB | 677 kB | mean | 74 |
| <a id="in-bytes-offline-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>in-bytes-offline | 1.87 kB | 1.74 kB | 2.1 kB | mean | 74 |
| <a id="in-bytes-online-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>in-bytes-online | 665 kB | 647 kB | 675 kB | mean | 74 |
| <a id="in-bytes-pool-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>in-bytes-pool | 42.7 kB | 42.7 kB | 42.7 kB | mean | 3 |
| <a id="rounds-commit-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>rounds-commit | 1.62 | 1.54 | 1.74 | mean | 74 |
| <a id="rounds-online-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>rounds-online | 5.78 | 5.56 | 6.26 | mean | 74 |
| <a id="rounds-online-p90-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>rounds-online-p90 | 10 | 4 | 16 | p90 | 74 |
| <a id="rounds-pool-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>rounds-pool | 6 | 6 | 6 | mean | 3 |
| <a id="store-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>store | 50.5 kB | 50.5 kB | 50.5 kB | mean | 1 |
| <a id="store-pool-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>store-pool | 15.7 MB | 15.7 MB | 15.7 MB | mean | 1 |
| <a id="verify-bytes-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="wall-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>wall | 1.5 s | 1.49 s | 1.6 s | median | 74 |
| <a id="wall-first-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>wall-first | 1.03 s | 1 s | 1.71 s | median | 15 |
| <a id="wall-offline-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>wall-offline | 851 ms | 837 ms | 891 ms | median | 74 |
| <a id="wall-online-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>wall-online | 656 ms | 655 ms | 708 ms | median | 74 |
| <a id="wall-online-p90-t9-n13-f8-bits192-coins-dealt-key-groups-stock4-pool1640"></a>wall-online-p90 | 1.12 s | 590 ms | 2.96 s | p90 | 74 |

<a id="t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>

## t = 9, n = 13, f = 8, bits = 192, coins = engine, key = groups, stock = 4, pool = 16359

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>accept | 0.0283 | 0.027 | 0.0302 | mean | 29259 |
| <a id="attempts-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>attempts | 40.1 | 37.3 | 42 | mean | 730 |
| <a id="blocks-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>blocks | 1.64 | 1.57 | 1.69 | mean | 730 |
| <a id="bytes-first-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>bytes-first | 9.66 MB | 9.66 MB | 9.66 MB | mean | 3 |
| <a id="bytes-later-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>bytes-later | 318 kB | 306 kB | 325 kB | mean | 730 |
| <a id="bytes-offline-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>bytes-offline | 245 kB | 235 kB | 250 kB | mean | 730 |
| <a id="bytes-online-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>bytes-online | 73 kB | 70.7 kB | 74.7 kB | mean | 730 |
| <a id="bytes-pool-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>bytes-pool | 28.5 MB | 28.5 MB | 28.5 MB | mean | 3 |
| <a id="coordinator-bytes-later-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>coordinator-bytes-later | 6.85 MB | 6.71 MB | 6.93 MB | mean | 730 |
| <a id="coordinator-bytes-offline-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>coordinator-bytes-offline | 911 kB | 871 kB | 938 kB | mean | 730 |
| <a id="coordinator-bytes-online-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>coordinator-bytes-online | 5.93 MB | 5.84 MB | 6 MB | mean | 730 |
| <a id="cpu-coordinator-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>cpu-coordinator | 24.7 ms | 24.1 ms | 24.7 ms | median | 730 |
| <a id="cpu-coordinator-offline-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>cpu-coordinator-offline | 3.61 ms | 3.55 ms | 3.62 ms | median | 730 |
| <a id="cpu-coordinator-online-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>cpu-coordinator-online | 21.1 ms | 20.5 ms | 21.2 ms | median | 730 |
| <a id="cpu-party-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>cpu-party | 1.51 s | 1.47 s | 1.52 s | median | 730 |
| <a id="cpu-party-mean-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>cpu-party-mean | 1.5 s | 1.46 s | 1.5 s | median | 730 |
| <a id="cpu-party-mean-offline-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>cpu-party-mean-offline | 863 ms | 843 ms | 867 ms | median | 730 |
| <a id="cpu-party-mean-online-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>cpu-party-mean-online | 634 ms | 616 ms | 635 ms | median | 730 |
| <a id="cpu-party-offline-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>cpu-party-offline | 872 ms | 850 ms | 879 ms | median | 730 |
| <a id="cpu-party-online-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>cpu-party-online | 639 ms | 620 ms | 643 ms | median | 730 |
| <a id="format-pass-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>format-pass | 0.881 | 0.872 | 0.888 | mean | 829 |
| <a id="in-bytes-later-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>in-bytes-later | 761 kB | 746 kB | 770 kB | mean | 730 |
| <a id="in-bytes-offline-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>in-bytes-offline | 102 kB | 97.1 kB | 105 kB | mean | 730 |
| <a id="in-bytes-online-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>in-bytes-online | 659 kB | 649 kB | 667 kB | mean | 730 |
| <a id="in-bytes-pool-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>in-bytes-pool | 24.7 MB | 24.7 MB | 24.7 MB | mean | 3 |
| <a id="rounds-commit-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>rounds-commit | 1.62 | 1.56 | 1.64 | mean | 730 |
| <a id="rounds-online-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>rounds-online | 5.59 | 5.4 | 5.7 | mean | 730 |
| <a id="rounds-online-p90-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>rounds-online-p90 | 8 | 4 | 18 | p90 | 730 |
| <a id="rounds-pool-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>rounds-pool | 30 | 30 | 30 | mean | 3 |
| <a id="store-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>store | 50.5 kB | 50.5 kB | 50.5 kB | mean | 1 |
| <a id="store-pool-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>store-pool | 114 MB | 114 MB | 114 MB | mean | 1 |
| <a id="verify-bytes-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>verify-time | 202 µs | 202 µs | 203 µs | median | 992 |
| <a id="wall-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>wall | 1.6 s | 1.56 s | 1.64 s | median | 730 |
| <a id="wall-first-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>wall-first | 5.03 s | 4.99 s | 5.19 s | median | 3 |
| <a id="wall-offline-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>wall-offline | 910 ms | 888 ms | 934 ms | median | 730 |
| <a id="wall-online-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>wall-online | 694 ms | 674 ms | 710 ms | median | 730 |
| <a id="wall-online-p90-t9-n13-f8-bits192-coins-engine-key-groups-stock4-pool16359"></a>wall-online-p90 | 1.06 s | 541 ms | 2.81 s | p90 | 730 |

<a id="t11-n15-f10-bits192-coins-dealt-key-groups-of3-sets-all"></a>

## t = 11, n = 15, f = 10, bits = 192, coins = dealt, key = groups, of = 3, sets = all

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="key-check-passes-t11-n15-f10-bits192-coins-dealt-key-groups-of3-sets-all"></a>key-check-passes | 3 | 3 | 3 | mean | 1 |

<a id="t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>

## t = 11, n = 15, f = 10, bits = 192, coins = dealt, key = groups, stock = 4, pool = 3600

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>accept | 0.0136 | 0.0128 | 0.0141 | mean | 6602 |
| <a id="attempts-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>attempts | 91.7 | 78.7 | 103 | mean | 72 |
| <a id="blocks-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>blocks | 1.75 | 1.48 | 1.95 | mean | 72 |
| <a id="bytes-first-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>bytes-first | 351 kB | 237 kB | 650 kB | mean | 15 |
| <a id="bytes-later-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>bytes-later | 384 kB | 328 kB | 424 kB | mean | 72 |
| <a id="bytes-offline-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>bytes-offline | 285 kB | 259 kB | 303 kB | mean | 72 |
| <a id="bytes-online-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>bytes-online | 99.5 kB | 69.2 kB | 121 kB | mean | 72 |
| <a id="bytes-pool-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>bytes-pool | 86.8 kB | 86.8 kB | 86.8 kB | mean | 3 |
| <a id="coordinator-bytes-later-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>coordinator-bytes-later | 11.3 MB | 9.93 MB | 12.2 MB | mean | 72 |
| <a id="coordinator-bytes-offline-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>coordinator-bytes-offline | 44.2 kB | 37.4 kB | 49.3 kB | mean | 72 |
| <a id="coordinator-bytes-online-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>coordinator-bytes-online | 11.3 MB | 9.9 MB | 12.1 MB | mean | 72 |
| <a id="cpu-coordinator-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>cpu-coordinator | 53.8 ms | 48.3 ms | 54.8 ms | median | 72 |
| <a id="cpu-coordinator-offline-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>cpu-coordinator-offline | 17.6 µs | 15.8 µs | 18.3 µs | median | 72 |
| <a id="cpu-coordinator-online-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>cpu-coordinator-online | 53.8 ms | 48.3 ms | 54.8 ms | median | 72 |
| <a id="cpu-party-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>cpu-party | 3.14 s | 2.83 s | 3.2 s | median | 72 |
| <a id="cpu-party-mean-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>cpu-party-mean | 3.13 s | 2.82 s | 3.19 s | median | 72 |
| <a id="cpu-party-mean-offline-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>cpu-party-mean-offline | 1.84 s | 1.72 s | 1.86 s | median | 72 |
| <a id="cpu-party-mean-online-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>cpu-party-mean-online | 1.29 s | 1.1 s | 1.33 s | median | 72 |
| <a id="cpu-party-offline-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>cpu-party-offline | 1.84 s | 1.72 s | 1.87 s | median | 72 |
| <a id="cpu-party-online-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>cpu-party-online | 1.3 s | 1.11 s | 1.34 s | median | 72 |
| <a id="format-pass-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>format-pass | 0.8 | 0.742 | 0.9 | mean | 90 |
| <a id="in-bytes-later-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>in-bytes-later | 1.03 MB | 903 kB | 1.11 MB | mean | 72 |
| <a id="in-bytes-offline-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>in-bytes-offline | 4.02 kB | 3.4 kB | 4.48 kB | mean | 72 |
| <a id="in-bytes-online-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>in-bytes-online | 1.03 MB | 900 kB | 1.1 MB | mean | 72 |
| <a id="in-bytes-pool-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>in-bytes-pool | 90.5 kB | 90.5 kB | 90.5 kB | mean | 3 |
| <a id="rounds-commit-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>rounds-commit | 1.62 | 1.48 | 1.73 | mean | 72 |
| <a id="rounds-online-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>rounds-online | 6.12 | 5.19 | 6.77 | mean | 72 |
| <a id="rounds-online-p90-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>rounds-online-p90 | 11.8 | 4 | 18 | p90 | 72 |
| <a id="rounds-pool-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>rounds-pool | 6 | 6 | 6 | mean | 3 |
| <a id="store-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>store | 50.6 kB | 50.6 kB | 50.6 kB | mean | 1 |
| <a id="store-pool-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>store-pool | 34.4 MB | 34.4 MB | 34.4 MB | mean | 1 |
| <a id="verify-bytes-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>verify-time | 200 µs | 200 µs | 200 µs | median | 992 |
| <a id="wall-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>wall | 3.24 s | 2.93 s | 3.31 s | median | 72 |
| <a id="wall-first-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>wall-first | 1.87 s | 1.82 s | 3.52 s | median | 15 |
| <a id="wall-offline-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>wall-offline | 1.86 s | 1.74 s | 1.89 s | median | 72 |
| <a id="wall-online-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>wall-online | 1.38 s | 1.19 s | 1.42 s | median | 72 |
| <a id="wall-online-p90-t11-n15-f10-bits192-coins-dealt-key-groups-stock4-pool3600"></a>wall-online-p90 | 2.19 s | 763 ms | 5.61 s | p90 | 72 |

<a id="t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>

## t = 11, n = 15, f = 10, bits = 192, coins = engine, key = groups, stock = 4, pool = 16380

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>accept | 0.0142 | 0.0139 | 0.0147 | mean | 27846 |
| <a id="attempts-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>attempts | 88.7 | 82.4 | 95.7 | mean | 314 |
| <a id="blocks-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>blocks | 1.75 | 1.61 | 1.93 | mean | 314 |
| <a id="bytes-first-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>bytes-first | 10.1 MB | 9.82 MB | 10.6 MB | mean | 3 |
| <a id="bytes-later-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>bytes-later | 670 kB | 618 kB | 734 kB | mean | 314 |
| <a id="bytes-offline-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>bytes-offline | 580 kB | 537 kB | 632 kB | mean | 314 |
| <a id="bytes-online-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>bytes-online | 90.4 kB | 80.3 kB | 101 kB | mean | 314 |
| <a id="bytes-pool-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>bytes-pool | 30 MB | 30 MB | 30 MB | mean | 3 |
| <a id="coordinator-bytes-later-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>coordinator-bytes-later | 14.2 MB | 13.3 MB | 15.2 MB | mean | 314 |
| <a id="coordinator-bytes-offline-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>coordinator-bytes-offline | 2.75 MB | 2.52 MB | 3.03 MB | mean | 314 |
| <a id="coordinator-bytes-online-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>coordinator-bytes-online | 11.4 MB | 10.8 MB | 12.2 MB | mean | 314 |
| <a id="cpu-coordinator-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-coordinator | 59.5 ms | 57 ms | 62.8 ms | median | 314 |
| <a id="cpu-coordinator-offline-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-coordinator-offline | 9.44 ms | 8.99 ms | 10.4 ms | median | 314 |
| <a id="cpu-coordinator-online-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-coordinator-online | 50.1 ms | 48 ms | 52.4 ms | median | 314 |
| <a id="cpu-party-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-party | 2.91 s | 2.8 s | 3.04 s | median | 314 |
| <a id="cpu-party-mean-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-mean | 2.91 s | 2.79 s | 3.04 s | median | 314 |
| <a id="cpu-party-mean-offline-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-mean-offline | 1.78 s | 1.73 s | 1.86 s | median | 314 |
| <a id="cpu-party-mean-online-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-mean-online | 1.13 s | 1.07 s | 1.18 s | median | 314 |
| <a id="cpu-party-offline-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-offline | 1.79 s | 1.73 s | 1.86 s | median | 314 |
| <a id="cpu-party-online-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-online | 1.13 s | 1.07 s | 1.18 s | median | 314 |
| <a id="format-pass-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>format-pass | 0.795 | 0.754 | 0.826 | mean | 395 |
| <a id="in-bytes-later-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>in-bytes-later | 1.29 MB | 1.21 MB | 1.38 MB | mean | 314 |
| <a id="in-bytes-offline-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>in-bytes-offline | 251 kB | 230 kB | 276 kB | mean | 314 |
| <a id="in-bytes-online-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>in-bytes-online | 1.04 MB | 983 kB | 1.11 MB | mean | 314 |
| <a id="in-bytes-pool-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>in-bytes-pool | 26.1 MB | 26.1 MB | 26.1 MB | mean | 3 |
| <a id="rounds-commit-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>rounds-commit | 1.68 | 1.58 | 1.82 | mean | 314 |
| <a id="rounds-online-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>rounds-online | 6.09 | 5.66 | 6.61 | mean | 314 |
| <a id="rounds-online-p90-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>rounds-online-p90 | 10 | 4 | 32 | p90 | 314 |
| <a id="rounds-pool-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>rounds-pool | 32 | 32 | 32 | mean | 3 |
| <a id="store-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>store | 50.6 kB | 50.6 kB | 50.6 kB | mean | 1 |
| <a id="store-pool-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>store-pool | 120 MB | 120 MB | 120 MB | mean | 1 |
| <a id="verify-bytes-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>verify-time | 202 µs | 202 µs | 202 µs | median | 992 |
| <a id="wall-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>wall | 3.01 s | 2.89 s | 3.13 s | median | 314 |
| <a id="wall-first-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>wall-first | 5.85 s | 5.79 s | 8.61 s | median | 3 |
| <a id="wall-offline-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>wall-offline | 1.82 s | 1.76 s | 1.89 s | median | 314 |
| <a id="wall-online-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>wall-online | 1.19 s | 1.13 s | 1.24 s | median | 314 |
| <a id="wall-online-p90-t11-n15-f10-bits192-coins-engine-key-groups-stock4-pool16380"></a>wall-online-p90 | 1.88 s | 760 ms | 10.4 s | p90 | 314 |

<a id="t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>

## t = 13, n = 19, f = 12, signers = 13, keys = 2, bits = 192, cell-bits = 11, coins = dealt, key = groups, stock = 4, pool = 13320

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>accept | 0.00547 | 0.00539 | 0.00557 | mean | 15714 |
| <a id="attempts-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>attempts | 231 | 227 | 236 | mean | 68 |
| <a id="blocks-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>blocks | 1.79 | 1.72 | 1.88 | mean | 68 |
| <a id="bytes-first-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>bytes-first | 943 kB | 537 kB | 2.09 MB | mean | 10 |
| <a id="bytes-later-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>bytes-later | 931 kB | 895 kB | 973 kB | mean | 68 |
| <a id="bytes-offline-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>bytes-offline | 823 kB | 778 kB | 875 kB | mean | 68 |
| <a id="bytes-online-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>bytes-online | 108 kB | 98.3 kB | 117 kB | mean | 68 |
| <a id="bytes-pool-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>bytes-pool | 320 kB | 320 kB | 320 kB | mean | 2 |
| <a id="coordinator-bytes-later-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>coordinator-bytes-later | 22.5 MB | 21.7 MB | 23.5 MB | mean | 68 |
| <a id="coordinator-bytes-offline-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>coordinator-bytes-offline | 127 kB | 122 kB | 133 kB | mean | 68 |
| <a id="coordinator-bytes-online-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>coordinator-bytes-online | 22.4 MB | 21.6 MB | 23.3 MB | mean | 68 |
| <a id="cpu-coordinator-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>cpu-coordinator | 142 ms | 139 ms | 144 ms | median | 68 |
| <a id="cpu-coordinator-offline-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>cpu-coordinator-offline | 44.2 µs | 43.5 µs | 44.9 µs | median | 68 |
| <a id="cpu-coordinator-online-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>cpu-coordinator-online | 142 ms | 139 ms | 144 ms | median | 68 |
| <a id="cpu-party-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>cpu-party | 6.76 s | 6.62 s | 6.9 s | median | 68 |
| <a id="cpu-party-mean-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>cpu-party-mean | 6.71 s | 6.57 s | 6.84 s | median | 68 |
| <a id="cpu-party-mean-offline-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>cpu-party-mean-offline | 4.48 s | 4.35 s | 4.6 s | median | 68 |
| <a id="cpu-party-mean-online-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>cpu-party-mean-online | 2.23 s | 2.22 s | 2.24 s | median | 68 |
| <a id="cpu-party-offline-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>cpu-party-offline | 4.51 s | 4.38 s | 4.64 s | median | 68 |
| <a id="cpu-party-online-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>cpu-party-online | 2.25 s | 2.24 s | 2.26 s | median | 68 |
| <a id="format-pass-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>format-pass | 0.791 | 0.762 | 0.818 | mean | 86 |
| <a id="in-bytes-later-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>in-bytes-later | 1.73 MB | 1.67 MB | 1.81 MB | mean | 68 |
| <a id="in-bytes-offline-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>in-bytes-offline | 9.76 kB | 9.37 kB | 10.2 kB | mean | 68 |
| <a id="in-bytes-online-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>in-bytes-online | 1.72 MB | 1.66 MB | 1.8 MB | mean | 68 |
| <a id="in-bytes-pool-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>in-bytes-pool | 325 kB | 325 kB | 325 kB | mean | 2 |
| <a id="rounds-commit-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>rounds-commit | 1.74 | 1.64 | 1.84 | mean | 68 |
| <a id="rounds-online-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>rounds-online | 6.18 | 5.97 | 6.41 | mean | 68 |
| <a id="rounds-online-p90-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>rounds-online-p90 | 12 | 4 | 19 | p90 | 68 |
| <a id="rounds-pool-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>rounds-pool | 6 | 6 | 6 | mean | 2 |
| <a id="store-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>store | 73.2 kB | 73.2 kB | 73.2 kB | mean | 1 |
| <a id="store-pool-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>store-pool | 114 MB | 114 MB | 114 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>verify-time | 203 µs | 202 µs | 206 µs | median | 992 |
| <a id="wall-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>wall | 7.02 s | 6.91 s | 7.14 s | median | 68 |
| <a id="wall-first-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>wall-first | 4.04 s | 3.99 s | 9.27 s | median | 10 |
| <a id="wall-offline-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>wall-offline | 4.59 s | 4.47 s | 4.7 s | median | 68 |
| <a id="wall-online-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>wall-online | 2.44 s | 2.43 s | 2.44 s | median | 68 |
| <a id="wall-online-p90-t13-n19-f12-signers13-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool13320"></a>wall-online-p90 | 4.55 s | 1.47 s | 8.94 s | p90 | 68 |

<a id="t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>

## t = 13, n = 19, f = 12, signers = 19, keys = 2, bits = 192, cell-bits = 11, coins = dealt, key = groups, stock = 4, pool = 2340

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>accept | 0.0269 | 0.0254 | 0.0285 | mean | 2824 |
| <a id="attempts-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>attempts | 38.2 | 36 | 40.5 | mean | 74 |
| <a id="blocks-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>blocks | 1.62 | 1.58 | 1.67 | mean | 74 |
| <a id="bytes-first-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>bytes-first | 187 kB | 145 kB | 313 kB | mean | 10 |
| <a id="bytes-later-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>bytes-later | 199 kB | 195 kB | 203 kB | mean | 74 |
| <a id="bytes-offline-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>bytes-offline | 131 kB | 130 kB | 132 kB | mean | 74 |
| <a id="bytes-online-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>bytes-online | 68.1 kB | 63.6 kB | 72.8 kB | mean | 74 |
| <a id="bytes-pool-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>bytes-pool | 56.5 kB | 56.5 kB | 56.5 kB | mean | 2 |
| <a id="coordinator-bytes-later-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>coordinator-bytes-later | 22.9 MB | 22.8 MB | 23 MB | mean | 74 |
| <a id="coordinator-bytes-offline-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>coordinator-bytes-offline | 33.5 kB | 32.7 kB | 34.4 kB | mean | 74 |
| <a id="coordinator-bytes-online-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>coordinator-bytes-online | 22.9 MB | 22.8 MB | 23 MB | mean | 74 |
| <a id="cpu-coordinator-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>cpu-coordinator | 35.2 ms | 34.8 ms | 35.6 ms | median | 74 |
| <a id="cpu-coordinator-offline-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>cpu-coordinator-offline | 9.69 µs | 9.58 µs | 9.81 µs | median | 74 |
| <a id="cpu-coordinator-online-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>cpu-coordinator-online | 35.2 ms | 34.8 ms | 35.6 ms | median | 74 |
| <a id="cpu-party-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>cpu-party | 1.66 s | 1.65 s | 1.67 s | median | 74 |
| <a id="cpu-party-mean-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>cpu-party-mean | 1.64 s | 1.63 s | 1.65 s | median | 74 |
| <a id="cpu-party-mean-offline-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>cpu-party-mean-offline | 790 ms | 788 ms | 792 ms | median | 74 |
| <a id="cpu-party-mean-online-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>cpu-party-mean-online | 854 ms | 842 ms | 867 ms | median | 74 |
| <a id="cpu-party-offline-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>cpu-party-offline | 796 ms | 794 ms | 797 ms | median | 74 |
| <a id="cpu-party-online-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>cpu-party-online | 867 ms | 854 ms | 879 ms | median | 74 |
| <a id="format-pass-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>format-pass | 0.974 | 0.973 | 0.974 | mean | 76 |
| <a id="in-bytes-later-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>in-bytes-later | 1.21 MB | 1.2 MB | 1.21 MB | mean | 74 |
| <a id="in-bytes-offline-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>in-bytes-offline | 1.76 kB | 1.72 kB | 1.81 kB | mean | 74 |
| <a id="in-bytes-online-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>in-bytes-online | 1.2 MB | 1.2 MB | 1.21 MB | mean | 74 |
| <a id="in-bytes-pool-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>in-bytes-pool | 63.3 kB | 63.3 kB | 63.3 kB | mean | 2 |
| <a id="rounds-commit-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>rounds-commit | 1.57 | 1.56 | 1.58 | mean | 74 |
| <a id="rounds-online-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>rounds-online | 5.35 | 5.21 | 5.5 | mean | 74 |
| <a id="rounds-online-p90-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>rounds-online-p90 | 8 | 4 | 21 | p90 | 74 |
| <a id="rounds-pool-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>rounds-pool | 6 | 6 | 6 | mean | 2 |
| <a id="store-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>store | 73.2 kB | 73.2 kB | 73.2 kB | mean | 1 |
| <a id="store-pool-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>store-pool | 20.2 MB | 20.2 MB | 20.2 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>verify-time | 202 µs | 201 µs | 203 µs | median | 992 |
| <a id="wall-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>wall | 1.74 s | 1.74 s | 1.74 s | median | 74 |
| <a id="wall-first-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>wall-first | 1.33 s | 1.27 s | 2.01 s | median | 10 |
| <a id="wall-offline-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>wall-offline | 814 ms | 809 ms | 820 ms | median | 74 |
| <a id="wall-online-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>wall-online | 927 ms | 918 ms | 936 ms | median | 74 |
| <a id="wall-online-p90-t13-n19-f12-signers19-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool2340"></a>wall-online-p90 | 1.11 s | 785 ms | 3.74 s | p90 | 74 |

<a id="t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-of1-sets-all"></a>

## t = 13, n = 19, f = 12, signers = 13, keys = 1, bits = 192, cell-bits = 11, coins = engine, key = groups, of = 1, sets = all

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="key-check-passes-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-of1-sets-all"></a>key-check-passes | 1 | 1 | 1 | mean | 1 |

<a id="t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>

## t = 13, n = 19, f = 12, signers = 13, keys = 1, bits = 192, cell-bits = 11, coins = engine, key = groups, stock = 4, pool = 16206

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>accept | 0.00609 | 0.00599 | 0.00623 | mean | 27075 |
| <a id="attempts-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>attempts | 207 | 195 | 220 | mean | 131 |
| <a id="blocks-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>blocks | 1.69 | 1.55 | 1.79 | mean | 131 |
| <a id="bytes-first-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>bytes-first | 11 MB | 11 MB | 11 MB | mean | 3 |
| <a id="bytes-later-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>bytes-later | 1.62 MB | 1.49 MB | 1.71 MB | mean | 131 |
| <a id="bytes-offline-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>bytes-offline | 1.51 MB | 1.4 MB | 1.58 MB | mean | 131 |
| <a id="bytes-online-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>bytes-online | 102 kB | 87 kB | 129 kB | mean | 131 |
| <a id="bytes-pool-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>bytes-pool | 32.2 MB | 32.2 MB | 32.2 MB | mean | 3 |
| <a id="coordinator-bytes-later-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>coordinator-bytes-later | 30.1 MB | 28.2 MB | 31.9 MB | mean | 131 |
| <a id="coordinator-bytes-offline-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>coordinator-bytes-offline | 8.43 MB | 7.77 MB | 8.93 MB | mean | 131 |
| <a id="coordinator-bytes-online-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>coordinator-bytes-online | 21.7 MB | 20.5 MB | 23 MB | mean | 131 |
| <a id="cpu-coordinator-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>cpu-coordinator | 170 ms | 160 ms | 172 ms | median | 131 |
| <a id="cpu-coordinator-offline-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>cpu-coordinator-offline | 31.5 ms | 29.2 ms | 31.6 ms | median | 131 |
| <a id="cpu-coordinator-online-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>cpu-coordinator-online | 138 ms | 131 ms | 140 ms | median | 131 |
| <a id="cpu-party-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>cpu-party | 6.51 s | 6.14 s | 6.6 s | median | 131 |
| <a id="cpu-party-mean-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>cpu-party-mean | 6.46 s | 6.11 s | 6.55 s | median | 131 |
| <a id="cpu-party-mean-offline-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>cpu-party-mean-offline | 4.32 s | 4.1 s | 4.35 s | median | 131 |
| <a id="cpu-party-mean-online-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>cpu-party-mean-online | 2.08 s | 1.98 s | 2.2 s | median | 131 |
| <a id="cpu-party-offline-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>cpu-party-offline | 4.34 s | 4.12 s | 4.39 s | median | 131 |
| <a id="cpu-party-online-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>cpu-party-online | 2.09 s | 1.99 s | 2.22 s | median | 131 |
| <a id="format-pass-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>format-pass | 0.794 | 0.75 | 0.825 | mean | 165 |
| <a id="in-bytes-later-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>in-bytes-later | 2.32 MB | 2.18 MB | 2.46 MB | mean | 131 |
| <a id="in-bytes-offline-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>in-bytes-offline | 652 kB | 600 kB | 690 kB | mean | 131 |
| <a id="in-bytes-online-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>in-bytes-online | 1.67 MB | 1.58 MB | 1.77 MB | mean | 131 |
| <a id="in-bytes-pool-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>in-bytes-pool | 28.2 MB | 28.2 MB | 28.2 MB | mean | 3 |
| <a id="rounds-commit-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>rounds-commit | 1.64 | 1.53 | 1.71 | mean | 131 |
| <a id="rounds-online-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>rounds-online | 5.94 | 5.55 | 6.33 | mean | 131 |
| <a id="rounds-online-p90-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>rounds-online-p90 | 10 | 4 | 19 | p90 | 131 |
| <a id="rounds-pool-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>rounds-pool | 35 | 35 | 35 | mean | 3 |
| <a id="store-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>store | 73.2 kB | 73.2 kB | 73.2 kB | mean | 1 |
| <a id="store-pool-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>store-pool | 133 MB | 133 MB | 133 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>verify-time | 202 µs | 201 µs | 203 µs | median | 992 |
| <a id="wall-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>wall | 6.88 s | 6.43 s | 6.96 s | median | 131 |
| <a id="wall-first-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>wall-first | 8.59 s | 8.57 s | 8.62 s | median | 3 |
| <a id="wall-offline-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>wall-offline | 4.45 s | 4.2 s | 4.52 s | median | 131 |
| <a id="wall-online-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>wall-online | 2.3 s | 2.16 s | 2.44 s | median | 131 |
| <a id="wall-online-p90-t13-n19-f12-signers13-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16206"></a>wall-online-p90 | 4.08 s | 1.38 s | 9.45 s | p90 | 131 |

<a id="t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>

## t = 13, n = 19, f = 12, signers = 19, keys = 1, bits = 192, cell-bits = 11, coins = engine, key = groups, stock = 4, pool = 16380

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>accept | 0.0282 | 0.0257 | 0.0301 | mean | 29865 |
| <a id="attempts-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>attempts | 37.3 | 35 | 41.7 | mean | 800 |
| <a id="blocks-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>blocks | 1.58 | 1.51 | 1.7 | mean | 800 |
| <a id="bytes-first-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>bytes-first | 9.75 MB | 9.72 MB | 9.8 MB | mean | 3 |
| <a id="bytes-later-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>bytes-later | 303 kB | 293 kB | 323 kB | mean | 800 |
| <a id="bytes-offline-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>bytes-offline | 235 kB | 227 kB | 253 kB | mean | 800 |
| <a id="bytes-online-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>bytes-online | 68.1 kB | 66.2 kB | 69.8 kB | mean | 800 |
| <a id="bytes-pool-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>bytes-pool | 28.6 MB | 28.6 MB | 28.6 MB | mean | 3 |
| <a id="coordinator-bytes-later-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>coordinator-bytes-later | 25.3 MB | 24.8 MB | 26 MB | mean | 800 |
| <a id="coordinator-bytes-offline-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>coordinator-bytes-offline | 1.82 MB | 1.74 MB | 1.96 MB | mean | 800 |
| <a id="coordinator-bytes-online-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>coordinator-bytes-online | 23.5 MB | 23.1 MB | 24.1 MB | mean | 800 |
| <a id="cpu-coordinator-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>cpu-coordinator | 39.1 ms | 38.9 ms | 41.2 ms | median | 800 |
| <a id="cpu-coordinator-offline-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>cpu-coordinator-offline | 5.65 ms | 5.48 ms | 5.8 ms | median | 800 |
| <a id="cpu-coordinator-online-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>cpu-coordinator-online | 33.5 ms | 33.4 ms | 35.4 ms | median | 800 |
| <a id="cpu-party-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>cpu-party | 1.61 s | 1.6 s | 1.7 s | median | 800 |
| <a id="cpu-party-mean-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-mean | 1.6 s | 1.59 s | 1.68 s | median | 800 |
| <a id="cpu-party-mean-offline-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-mean-offline | 760 ms | 750 ms | 803 ms | median | 800 |
| <a id="cpu-party-mean-online-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-mean-online | 844 ms | 842 ms | 872 ms | median | 800 |
| <a id="cpu-party-offline-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-offline | 766 ms | 754 ms | 815 ms | median | 800 |
| <a id="cpu-party-online-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>cpu-party-online | 853 ms | 847 ms | 886 ms | median | 800 |
| <a id="format-pass-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>format-pass | 0.949 | 0.932 | 0.965 | mean | 843 |
| <a id="in-bytes-later-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>in-bytes-later | 1.33 MB | 1.31 MB | 1.37 MB | mean | 800 |
| <a id="in-bytes-offline-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>in-bytes-offline | 96 kB | 92 kB | 104 kB | mean | 800 |
| <a id="in-bytes-online-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>in-bytes-online | 1.24 MB | 1.21 MB | 1.27 MB | mean | 800 |
| <a id="in-bytes-pool-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>in-bytes-pool | 25.6 MB | 25.6 MB | 25.6 MB | mean | 3 |
| <a id="rounds-commit-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>rounds-commit | 1.55 | 1.48 | 1.66 | mean | 800 |
| <a id="rounds-online-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>rounds-online | 5.29 | 5.14 | 5.58 | mean | 800 |
| <a id="rounds-online-p90-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>rounds-online-p90 | 8 | 4 | 18 | p90 | 800 |
| <a id="rounds-pool-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>rounds-pool | 30 | 30 | 30 | mean | 3 |
| <a id="store-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>store | 73.2 kB | 73.2 kB | 73.2 kB | mean | 1 |
| <a id="store-pool-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>store-pool | 114 MB | 114 MB | 114 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>verify-time | 202 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>wall | 1.8 s | 1.73 s | 1.94 s | median | 800 |
| <a id="wall-first-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>wall-first | 5.84 s | 5.79 s | 6.12 s | median | 3 |
| <a id="wall-offline-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>wall-offline | 837 ms | 799 ms | 913 ms | median | 800 |
| <a id="wall-online-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>wall-online | 964 ms | 927 ms | 1.03 s | median | 800 |
| <a id="wall-online-p90-t13-n19-f12-signers19-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16380"></a>wall-online-p90 | 1.37 s | 879 ms | 3.47 s | p90 | 800 |

<a id="t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>

## t = 17, n = 25, f = 16, signers = 25, keys = 2, bits = 192, cell-bits = 11, coins = dealt, key = groups, stock = 4, pool = 15200

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>accept | 0.0118 | 0.0118 | 0.0118 | mean | 18422 |
| <a id="attempts-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>attempts | 92.1 | 91.8 | 92.5 | mean | 200 |
| <a id="blocks-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>blocks | 1.6 | 1.57 | 1.63 | mean | 200 |
| <a id="bytes-first-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>bytes-first | 353 kB | 265 kB | 530 kB | mean | 10 |
| <a id="bytes-later-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>bytes-later | 393 kB | 386 kB | 400 kB | mean | 200 |
| <a id="bytes-offline-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>bytes-offline | 320 kB | 314 kB | 325 kB | mean | 200 |
| <a id="bytes-online-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>bytes-online | 73 kB | 71.5 kB | 74.6 kB | mean | 200 |
| <a id="bytes-pool-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>bytes-pool | 365 kB | 365 kB | 365 kB | mean | 2 |
| <a id="coordinator-bytes-later-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>coordinator-bytes-later | 46 MB | 45.6 MB | 46.4 MB | mean | 200 |
| <a id="coordinator-bytes-offline-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>coordinator-bytes-offline | 94.9 kB | 93 kB | 96.8 kB | mean | 200 |
| <a id="coordinator-bytes-online-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>coordinator-bytes-online | 45.9 MB | 45.5 MB | 46.3 MB | mean | 200 |
| <a id="cpu-coordinator-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>cpu-coordinator | 102 ms | 101 ms | 103 ms | median | 200 |
| <a id="cpu-coordinator-offline-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>cpu-coordinator-offline | 32.6 µs | 31.7 µs | 33.6 µs | median | 200 |
| <a id="cpu-coordinator-online-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>cpu-coordinator-online | 102 ms | 101 ms | 103 ms | median | 200 |
| <a id="cpu-party-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>cpu-party | 3.23 s | 3.21 s | 3.26 s | median | 200 |
| <a id="cpu-party-mean-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>cpu-party-mean | 3.21 s | 3.19 s | 3.24 s | median | 200 |
| <a id="cpu-party-mean-offline-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>cpu-party-mean-offline | 1.78 s | 1.76 s | 1.79 s | median | 200 |
| <a id="cpu-party-mean-online-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>cpu-party-mean-online | 1.43 s | 1.42 s | 1.45 s | median | 200 |
| <a id="cpu-party-offline-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>cpu-party-offline | 1.78 s | 1.77 s | 1.8 s | median | 200 |
| <a id="cpu-party-online-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>cpu-party-online | 1.45 s | 1.44 s | 1.46 s | median | 200 |
| <a id="format-pass-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>format-pass | 0.922 | 0.916 | 0.927 | mean | 217 |
| <a id="in-bytes-later-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>in-bytes-later | 1.84 MB | 1.82 MB | 1.86 MB | mean | 200 |
| <a id="in-bytes-offline-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>in-bytes-offline | 3.79 kB | 3.72 kB | 3.87 kB | mean | 200 |
| <a id="in-bytes-online-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>in-bytes-online | 1.84 MB | 1.82 MB | 1.85 MB | mean | 200 |
| <a id="in-bytes-pool-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>in-bytes-pool | 374 kB | 374 kB | 374 kB | mean | 2 |
| <a id="rounds-commit-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>rounds-commit | 1.57 | 1.55 | 1.6 | mean | 200 |
| <a id="rounds-online-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>rounds-online | 5.39 | 5.31 | 5.48 | mean | 200 |
| <a id="rounds-online-p90-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>rounds-online-p90 | 8 | 4 | 21 | p90 | 200 |
| <a id="rounds-pool-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>rounds-pool | 6 | 6 | 6 | mean | 2 |
| <a id="store-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>store | 73.4 kB | 73.4 kB | 73.4 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>store-pool | 111 MB | 111 MB | 111 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="wall-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>wall | 3.39 s | 3.37 s | 3.41 s | median | 200 |
| <a id="wall-first-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>wall-first | 2.4 s | 2.34 s | 4.02 s | median | 10 |
| <a id="wall-offline-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>wall-offline | 1.81 s | 1.8 s | 1.82 s | median | 200 |
| <a id="wall-online-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>wall-online | 1.58 s | 1.57 s | 1.59 s | median | 200 |
| <a id="wall-online-p90-t17-n25-f16-signers25-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool15200"></a>wall-online-p90 | 2.2 s | 1.23 s | 7.79 s | p90 | 200 |

<a id="t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>

## t = 17, n = 25, f = 16, signers = 18, keys = 2, bits = 192, cell-bits = 11, coins = dealt, key = groups, stock = 4, pool = 22320

[Run 15](#run-15)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>accept | 0.00425 | 0.00388 | 0.00464 | mean | 21871 |
| <a id="attempts-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>attempts | 312 | 308 | 317 | mean | 70 |
| <a id="blocks-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>blocks | 1.71 | 1.67 | 1.76 | mean | 70 |
| <a id="bytes-first-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>bytes-first | 1.91 MB | 859 kB | 4.17 MB | mean | 10 |
| <a id="bytes-later-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>bytes-later | 1.45 MB | 1.4 MB | 1.5 MB | mean | 70 |
| <a id="bytes-offline-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>bytes-offline | 1.33 MB | 1.32 MB | 1.33 MB | mean | 70 |
| <a id="bytes-online-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>bytes-online | 120 kB | 77.7 kB | 164 kB | mean | 70 |
| <a id="bytes-pool-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>bytes-pool | 536 kB | 536 kB | 536 kB | mean | 2 |
| <a id="coordinator-bytes-later-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>coordinator-bytes-later | 48.2 MB | 45.1 MB | 51.5 MB | mean | 70 |
| <a id="coordinator-bytes-offline-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>coordinator-bytes-offline | 280 kB | 272 kB | 288 kB | mean | 70 |
| <a id="coordinator-bytes-online-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>coordinator-bytes-online | 47.9 MB | 44.9 MB | 51.2 MB | mean | 70 |
| <a id="cpu-coordinator-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>cpu-coordinator | 306 ms | 302 ms | 311 ms | median | 70 |
| <a id="cpu-coordinator-offline-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>cpu-coordinator-offline | 97.4 µs | 95.4 µs | 99.4 µs | median | 70 |
| <a id="cpu-coordinator-online-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>cpu-coordinator-online | 306 ms | 302 ms | 311 ms | median | 70 |
| <a id="cpu-party-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>cpu-party | 10.6 s | 10.4 s | 10.8 s | median | 70 |
| <a id="cpu-party-mean-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>cpu-party-mean | 10.6 s | 10.4 s | 10.8 s | median | 70 |
| <a id="cpu-party-mean-offline-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>cpu-party-mean-offline | 7.1 s | 7.09 s | 7.12 s | median | 70 |
| <a id="cpu-party-mean-online-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>cpu-party-mean-online | 3.48 s | 3.32 s | 3.65 s | median | 70 |
| <a id="cpu-party-offline-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>cpu-party-offline | 7.11 s | 7.1 s | 7.13 s | median | 70 |
| <a id="cpu-party-online-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>cpu-party-online | 3.49 s | 3.32 s | 3.66 s | median | 70 |
| <a id="format-pass-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>format-pass | 0.753 | 0.68 | 0.837 | mean | 93 |
| <a id="in-bytes-later-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>in-bytes-later | 2.68 MB | 2.51 MB | 2.86 MB | mean | 70 |
| <a id="in-bytes-offline-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>in-bytes-offline | 15.6 kB | 15.1 kB | 16 kB | mean | 70 |
| <a id="in-bytes-online-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>in-bytes-online | 2.66 MB | 2.49 MB | 2.84 MB | mean | 70 |
| <a id="in-bytes-pool-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>in-bytes-pool | 542 kB | 542 kB | 542 kB | mean | 2 |
| <a id="rounds-commit-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>rounds-commit | 1.67 | 1.67 | 1.68 | mean | 70 |
| <a id="rounds-online-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>rounds-online | 6.13 | 5.72 | 6.56 | mean | 70 |
| <a id="rounds-online-p90-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>rounds-online-p90 | 10 | 4 | 25 | p90 | 70 |
| <a id="rounds-pool-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>rounds-pool | 6 | 6 | 6 | mean | 2 |
| <a id="store-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>store | 73.4 kB | 73.4 kB | 73.4 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>store-pool | 192 MB | 192 MB | 192 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>wall | 11 s | 10.8 s | 11.2 s | median | 70 |
| <a id="wall-first-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>wall-first | 12.7 s | 6.54 s | 18.8 s | median | 10 |
| <a id="wall-offline-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>wall-offline | 7.17 s | 7.14 s | 7.19 s | median | 70 |
| <a id="wall-online-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>wall-online | 3.84 s | 3.66 s | 4.02 s | median | 70 |
| <a id="wall-online-p90-t17-n25-f16-signers18-keys2-bits192-cell-bits11-coins-dealt-key-groups-stock4-pool22320"></a>wall-online-p90 | 7.21 s | 2.27 s | 26.6 s | p90 | 70 |

<a id="t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-of1-sets-all"></a>

## t = 17, n = 25, f = 16, signers = 18, keys = 1, bits = 192, cell-bits = 11, coins = engine, key = groups, of = 1, sets = all

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="key-check-passes-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-of1-sets-all"></a>key-check-passes | 1 | 1 | 1 | mean | 1 |

<a id="t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>

## t = 17, n = 25, f = 16, signers = 25, keys = 1, bits = 192, cell-bits = 11, coins = engine, key = groups, stock = 4, pool = 16340

[Run 17](#run-17)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>accept | 0.0115 | 0.0109 | 0.0119 | mean | 29920 |
| <a id="attempts-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>attempts | 97.8 | 93.5 | 105 | mean | 306 |
| <a id="blocks-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>blocks | 1.69 | 1.63 | 1.77 | mean | 306 |
| <a id="bytes-first-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>bytes-first | 9.92 MB | 9.92 MB | 9.92 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>bytes-later | 713 kB | 690 kB | 746 kB | mean | 306 |
| <a id="bytes-offline-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>bytes-offline | 630 kB | 608 kB | 668 kB | mean | 306 |
| <a id="bytes-online-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>bytes-online | 82.8 kB | 78.1 kB | 87.6 kB | mean | 306 |
| <a id="bytes-pool-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>bytes-pool | 30.9 MB | 30.9 MB | 30.9 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>coordinator-bytes-later | 54.6 MB | 53.5 MB | 56.2 MB | mean | 306 |
| <a id="coordinator-bytes-offline-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>coordinator-bytes-offline | 6.89 MB | 6.65 MB | 7.23 MB | mean | 306 |
| <a id="coordinator-bytes-online-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>coordinator-bytes-online | 47.7 MB | 46.8 MB | 48.9 MB | mean | 306 |
| <a id="cpu-coordinator-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>cpu-coordinator | 131 ms | 129 ms | 133 ms | median | 306 |
| <a id="cpu-coordinator-offline-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>cpu-coordinator-offline | 22 ms | 21.2 ms | 23.1 ms | median | 306 |
| <a id="cpu-coordinator-online-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>cpu-coordinator-online | 107 ms | 107 ms | 110 ms | median | 306 |
| <a id="cpu-party-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>cpu-party | 3.45 s | 3.4 s | 3.49 s | median | 306 |
| <a id="cpu-party-mean-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>cpu-party-mean | 3.42 s | 3.38 s | 3.47 s | median | 306 |
| <a id="cpu-party-mean-offline-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>cpu-party-mean-offline | 1.87 s | 1.83 s | 1.91 s | median | 306 |
| <a id="cpu-party-mean-online-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>cpu-party-mean-online | 1.56 s | 1.55 s | 1.56 s | median | 306 |
| <a id="cpu-party-offline-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>cpu-party-offline | 1.88 s | 1.84 s | 1.93 s | median | 306 |
| <a id="cpu-party-online-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>cpu-party-online | 1.57 s | 1.56 s | 1.57 s | median | 306 |
| <a id="format-pass-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>format-pass | 0.892 | 0.874 | 0.906 | mean | 343 |
| <a id="in-bytes-later-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>in-bytes-later | 2.18 MB | 2.14 MB | 2.25 MB | mean | 306 |
| <a id="in-bytes-offline-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>in-bytes-offline | 277 kB | 268 kB | 291 kB | mean | 306 |
| <a id="in-bytes-online-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>in-bytes-online | 1.91 MB | 1.87 MB | 1.96 MB | mean | 306 |
| <a id="in-bytes-pool-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>in-bytes-pool | 28.2 MB | 28.2 MB | 28.2 MB | mean | 3 |
| <a id="rounds-commit-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>rounds-commit | 1.63 | 1.57 | 1.74 | mean | 306 |
| <a id="rounds-online-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>rounds-online | 5.68 | 5.54 | 5.87 | mean | 306 |
| <a id="rounds-online-p90-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>rounds-online-p90 | 10 | 4 | 33 | p90 | 306 |
| <a id="rounds-pool-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>rounds-pool | 33 | 33 | 33 | mean | 3 |
| <a id="store-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>store | 73.4 kB | 73.4 kB | 73.4 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>store-pool | 120 MB | 120 MB | 120 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>verify-time | 202 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>wall | 3.77 s | 3.68 s | 3.86 s | median | 306 |
| <a id="wall-first-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>wall-first | 7.85 s | 7.63 s | 7.96 s | median | 3 |
| <a id="wall-offline-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>wall-offline | 2.04 s | 1.95 s | 2.07 s | median | 306 |
| <a id="wall-online-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>wall-online | 1.74 s | 1.73 s | 1.79 s | median | 306 |
| <a id="wall-online-p90-t17-n25-f16-signers25-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16340"></a>wall-online-p90 | 2.74 s | 1.32 s | 13.4 s | p90 | 306 |

<a id="t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>

## t = 17, n = 25, f = 16, signers = 18, keys = 1, bits = 192, cell-bits = 11, coins = engine, key = groups, stock = 4, pool = 16368

[Run 18](#run-18)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>accept | 0.00375 | 0.00303 | 0.00507 | mean | 27719 |
| <a id="attempts-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>attempts | 385 | 350 | 422 | mean | 72 |
| <a id="blocks-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>blocks | 1.89 | 1.8 | 2.09 | mean | 72 |
| <a id="bytes-first-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>bytes-first | 12.5 MB | 12.3 MB | 13 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>bytes-later | 3 MB | 2.86 MB | 3.33 MB | mean | 72 |
| <a id="bytes-offline-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>bytes-offline | 2.83 MB | 2.65 MB | 3.15 MB | mean | 72 |
| <a id="bytes-online-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>bytes-online | 170 kB | 117 kB | 209 kB | mean | 72 |
| <a id="bytes-pool-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>bytes-pool | 33.2 MB | 33.2 MB | 33.2 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>coordinator-bytes-later | 75.1 MB | 69.8 MB | 86.2 MB | mean | 72 |
| <a id="coordinator-bytes-offline-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>coordinator-bytes-offline | 22.6 MB | 21.5 MB | 25 MB | mean | 72 |
| <a id="coordinator-bytes-online-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>coordinator-bytes-online | 52.5 MB | 48.3 MB | 61.2 MB | mean | 72 |
| <a id="cpu-coordinator-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>cpu-coordinator | 399 ms | 395 ms | 428 ms | median | 72 |
| <a id="cpu-coordinator-offline-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>cpu-coordinator-offline | 71.5 ms | 70.8 ms | 75.8 ms | median | 72 |
| <a id="cpu-coordinator-online-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>cpu-coordinator-online | 327 ms | 325 ms | 352 ms | median | 72 |
| <a id="cpu-party-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>cpu-party | 11.5 s | 11.4 s | 12.6 s | median | 72 |
| <a id="cpu-party-mean-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>cpu-party-mean | 11.3 s | 11.2 s | 12.3 s | median | 72 |
| <a id="cpu-party-mean-offline-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>cpu-party-mean-offline | 7.54 s | 7.36 s | 8.15 s | median | 72 |
| <a id="cpu-party-mean-online-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>cpu-party-mean-online | 4.09 s | 3.84 s | 4.35 s | median | 72 |
| <a id="cpu-party-offline-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>cpu-party-offline | 7.63 s | 7.5 s | 8.31 s | median | 72 |
| <a id="cpu-party-online-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>cpu-party-online | 4.18 s | 3.9 s | 4.46 s | median | 72 |
| <a id="format-pass-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>format-pass | 0.692 | 0.564 | 0.781 | mean | 104 |
| <a id="in-bytes-later-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>in-bytes-later | 4.18 MB | 3.89 MB | 4.8 MB | mean | 72 |
| <a id="in-bytes-offline-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>in-bytes-offline | 1.26 MB | 1.2 MB | 1.4 MB | mean | 72 |
| <a id="in-bytes-online-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>in-bytes-online | 2.92 MB | 2.68 MB | 3.4 MB | mean | 72 |
| <a id="in-bytes-pool-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>in-bytes-pool | 29.4 MB | 29.4 MB | 29.4 MB | mean | 3 |
| <a id="rounds-commit-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>rounds-commit | 1.79 | 1.64 | 2 | mean | 72 |
| <a id="rounds-online-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>rounds-online | 6.76 | 6.28 | 7.82 | mean | 72 |
| <a id="rounds-online-p90-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>rounds-online-p90 | 10 | 6 | 25 | p90 | 72 |
| <a id="rounds-pool-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>rounds-pool | 36 | 36 | 36 | mean | 3 |
| <a id="store-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>store | 73.4 kB | 73.4 kB | 73.4 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>store-pool | 154 MB | 154 MB | 154 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>verify-time | 202 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>wall | 13.2 s | 12.9 s | 15 s | median | 72 |
| <a id="wall-first-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>wall-first | 15.3 s | 14.1 s | 16.6 s | median | 3 |
| <a id="wall-offline-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>wall-offline | 8.34 s | 8.27 s | 9.46 s | median | 72 |
| <a id="wall-online-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>wall-online | 5.01 s | 4.62 s | 5.57 s | median | 72 |
| <a id="wall-online-p90-t17-n25-f16-signers18-keys1-bits192-cell-bits11-coins-engine-key-groups-stock4-pool16368"></a>wall-online-p90 | 8.46 s | 3.95 s | 28.6 s | p90 | 72 |
