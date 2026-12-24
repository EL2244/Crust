# Measured costs: Glaze with no dealer

The parties generate the key in five rounds, and the engine makes the coins. Each key signs on its centred row until one pool is used up. A message that outlasts the pool continues on a spare pool, whose used blocks count at the price of the first. First signatures come from separate runs on pools of six blocks, with one block committed ahead, whatever pool and stock the setting names. The row store holds the file of the row and the kept pass of its test. Party 0 makes the file and sends it through the coordinator. The rows ending in -file count this, the summary shows it beside key generation, and the rows ending in -first-file add it to a first signature. See the [page](../../ideas/test-hidden/glaze-centred.md), [specification](../../specs/glaze-keygen.md), [glaze-keygen](../../code/glaze/keygen).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *kind*: 2 for the bound form and 3 for the late one, where named; *row*: the number of the row in the specification of the centred row, or of the joined form for rows 201 and 211; *format*: ML-DSA-65 or ML-DSA-87; *sets*: all signer sets of the row's size, or the number of listed sets; *keys*: keys made; *threads*: threads inside a party, where more than one; *stock*: blocks that are committed ahead of a message.

Costs of this design: *runs-keygen*: runs of key generation for a key that passes its check; *cpu-party-set*: a signer's time to take its key for one set from its store; *store-entry*: description, certificate and string, without the file; *store-pool*: a ready pool with its stock of committed blocks, in memory; *sessions*: sessions of the engine until a pool is ready; *sessions-first*: sessions of the engine for a first signature; *rounds-commit*: rounds of Commit before the message, for a signature; *file-bytes*: bytes of the file; *files-tried*: files until one passes its test; *wall-make*: the making of the file, less its tests; *wall-install*: the test of the file at one party.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh glaze-keygen row=1 keys=1 blocks=2730` | measured, 8 | `ae8c5a3ab66f` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh glaze-keygen row=3 keys=1 blocks=1365` | measured, 8 | `ae8c5a3ab66f` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh glaze-keygen features=joined kind=2 row=211 sets=all keys=3` | measured, 8 | `261ca24771b0` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh glaze-keygen features=joined kind=3 row=211 sets=all keys=3` | measured, 8 | `261ca24771b0` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh glaze-keygen features=joined kind=2 row=201 sets=all keys=3` | measured, 8 | `261ca24771b0` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh glaze-keygen features=joined kind=3 row=201 sets=all keys=3` | measured, 8 | `261ca24771b0` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh glaze-keygen row=25 keys=1 blocks=1365` | measured, 8 | `ae8c5a3ab66f` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh glaze-keygen row=25 sets=7 keys=3 blocks=0` | measured, 8 | `ae8c5a3ab66f` |
| <a id="run-9"></a>9 | `taskset -c 0-31 bash code/bench.sh glaze-keygen row=26 sets=11 keys=1 blocks=655 inside=32` | measured, 32 | `ae8c5a3ab66f` |
| <a id="run-10"></a>10 | `taskset -c 0-31 bash code/bench.sh glaze-keygen row=26 sets=all keys=1 blocks=655 inside=32` | measured, 32 | `ae8c5a3ab66f` |

<a id="t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>

## t = 5, n = 7, f = 4, row = 1, format = 65, sets = all, keys = 1, pool = 16380, coins = engine, stock = 4

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>accept | 0.168 | 0.168 | 0.168 | mean | 10880 |
| <a id="attempts-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>attempts | 6.04 | 6.04 | 6.04 | mean | 1801 |
| <a id="blocks-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>blocks | 1.52 | 1.52 | 1.52 | mean | 1801 |
| <a id="bytes-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-file | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="bytes-first-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-first | 9.49 MB | 9.49 MB | 9.49 MB | mean | 3 |
| <a id="bytes-first-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-first-file | 10.1 MB | 10.1 MB | 10.1 MB | mean | 3 |
| <a id="bytes-later-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-later | 95.8 kB | 95.8 kB | 95.8 kB | mean | 1801 |
| <a id="bytes-offline-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-offline | 32.7 kB | 32.7 kB | 32.7 kB | mean | 1801 |
| <a id="bytes-online-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-online | 63.1 kB | 63.1 kB | 63.1 kB | mean | 1801 |
| <a id="bytes-pool-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-pool | 24.6 MB | 24.6 MB | 24.6 MB | mean | 1 |
| <a id="coordinator-bytes-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-file | 3.71 MB | 3.71 MB | 3.71 MB | mean | 1 |
| <a id="coordinator-bytes-first-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-first | 40.2 MB | 40.2 MB | 40.2 MB | mean | 3 |
| <a id="coordinator-bytes-first-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-first-file | 43.9 MB | 43.9 MB | 43.9 MB | mean | 3 |
| <a id="coordinator-bytes-later-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-later | 1.34 MB | 1.34 MB | 1.34 MB | mean | 1801 |
| <a id="coordinator-bytes-offline-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-offline | 59.1 kB | 59.1 kB | 59.1 kB | mean | 1801 |
| <a id="coordinator-bytes-online-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-online | 1.28 MB | 1.28 MB | 1.28 MB | mean | 1801 |
| <a id="coordinator-bytes-pool-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-pool | 106 MB | 106 MB | 106 MB | mean | 1 |
| <a id="cpu-coordinator-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator | 5.82 ms | 5.82 ms | 5.82 ms | median | 1801 |
| <a id="cpu-coordinator-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-file | 18.1 s | 18.1 s | 18.1 s | median | 1 |
| <a id="cpu-coordinator-first-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-first | 169 ms | 169 ms | 169 ms | median | 3 |
| <a id="cpu-coordinator-first-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-first-file | 18.3 s | 18.3 s | 18.3 s | median | 3 |
| <a id="cpu-coordinator-offline-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-offline | 277 µs | 277 µs | 277 µs | median | 1801 |
| <a id="cpu-coordinator-online-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-online | 5.54 ms | 5.54 ms | 5.54 ms | median | 1801 |
| <a id="cpu-coordinator-pool-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-pool | 499 ms | 499 ms | 499 ms | median | 1 |
| <a id="cpu-party-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party | 436 ms | 436 ms | 436 ms | median | 1801 |
| <a id="cpu-party-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-file | 65.4 s | 65.4 s | 65.4 s | median | 1 |
| <a id="cpu-party-first-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-first | 3.72 s | 3.72 s | 3.72 s | median | 3 |
| <a id="cpu-party-first-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-first-file | 69 s | 69 s | 69 s | median | 3 |
| <a id="cpu-party-mean-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-mean | 436 ms | 436 ms | 436 ms | median | 1801 |
| <a id="cpu-party-mean-offline-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-mean-offline | 194 ms | 194 ms | 194 ms | median | 1801 |
| <a id="cpu-party-mean-online-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-mean-online | 242 ms | 242 ms | 242 ms | median | 1801 |
| <a id="cpu-party-offline-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-offline | 194 ms | 194 ms | 194 ms | median | 1801 |
| <a id="cpu-party-online-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-online | 242 ms | 242 ms | 242 ms | median | 1801 |
| <a id="cpu-party-pool-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-pool | 183 s | 183 s | 183 s | median | 1 |
| <a id="file-bytes-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="files-tried-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>files-tried | 1 | 1 | 1 | mean | 1 |
| <a id="format-pass-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>format-pass | 0.986 | 0.986 | 0.986 | mean | 1827 |
| <a id="in-bytes-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-file | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="in-bytes-first-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-first | 8.09 MB | 8.09 MB | 8.09 MB | mean | 3 |
| <a id="in-bytes-first-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-first-file | 8.71 MB | 8.71 MB | 8.71 MB | mean | 3 |
| <a id="in-bytes-later-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-later | 268 kB | 268 kB | 268 kB | mean | 1801 |
| <a id="in-bytes-offline-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-offline | 11.9 kB | 11.9 kB | 11.9 kB | mean | 1801 |
| <a id="in-bytes-online-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-online | 256 kB | 256 kB | 256 kB | mean | 1801 |
| <a id="in-bytes-pool-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-pool | 21.3 MB | 21.3 MB | 21.3 MB | mean | 1 |
| <a id="rounds-commit-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-commit | 1.5 | 1.5 | 1.5 | mean | 1801 |
| <a id="rounds-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-file | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-first-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-first | 30 | 30 | 30 | mean | 3 |
| <a id="rounds-first-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-first-file | 31 | 31 | 31 | mean | 3 |
| <a id="rounds-online-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-online | 5.08 | 5.08 | 5.08 | mean | 1801 |
| <a id="rounds-online-p90-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-online-p90 | 8 | 4 | 22 | p90 | 1801 |
| <a id="rounds-pool-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-pool | 25 | 25 | 25 | mean | 1 |
| <a id="sessions-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>sessions | 1 | 1 | 1 | mean | 1 |
| <a id="sessions-first-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>sessions-first | 1 | 1 | 1 | mean | 3 |
| <a id="store-pool-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>store-pool | 110 MB | 110 MB | 110 MB | mean | 1 |
| <a id="verify-bytes-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>verify-bytes-first | 40.4 kB | 40.4 kB | 40.4 kB | mean | 1 |
| <a id="verify-time-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>verify-time | 200 µs | 199 µs | 200 µs | median | 992 |
| <a id="verify-time-first-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>verify-time-first | 1.54 ms | 1.54 ms | 1.54 ms | median | 124 |
| <a id="wall-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall | 447 ms | 447 ms | 447 ms | median | 1801 |
| <a id="wall-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-file | 83.5 s | 83.5 s | 83.5 s | median | 1 |
| <a id="wall-first-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-first | 3.94 s | 3.94 s | 3.94 s | median | 3 |
| <a id="wall-first-file-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-first-file | 87.5 s | 87.5 s | 87.5 s | median | 3 |
| <a id="wall-install-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-install | 18.1 s | 18.1 s | 18.1 s | median | 1 |
| <a id="wall-make-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-make | 47.3 s | 47.3 s | 47.3 s | median | 1 |
| <a id="wall-offline-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-offline | 196 ms | 196 ms | 196 ms | median | 1801 |
| <a id="wall-online-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-online | 252 ms | 252 ms | 252 ms | median | 1801 |
| <a id="wall-online-p90-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-online-p90 | 284 ms | 236 ms | 714 ms | p90 | 1801 |
| <a id="wall-pool-t5-n7-f4-row1-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-pool | 183 s | 183 s | 183 s | median | 1 |

<a id="t5-n7-f4-row1-format65-sets-all-keys1"></a>

## t = 5, n = 7, f = 4, row = 1, format = 65, sets = all, keys = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t5-n7-f4-row1-format65-sets-all-keys1"></a>bytes-keygen | 19.6 kB | 19.6 kB | 19.6 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t5-n7-f4-row1-format65-sets-all-keys1"></a>coordinator-bytes-keygen | 526 kB | 526 kB | 526 kB | mean | 1 |
| <a id="cpu-coordinator-keygen-t5-n7-f4-row1-format65-sets-all-keys1"></a>cpu-coordinator-keygen | 538 µs | 538 µs | 538 µs | median | 1 |
| <a id="cpu-party-keygen-t5-n7-f4-row1-format65-sets-all-keys1"></a>cpu-party-keygen | 39.1 ms | 39.1 ms | 39.1 ms | median | 1 |
| <a id="cpu-party-mean-keygen-t5-n7-f4-row1-format65-sets-all-keys1"></a>cpu-party-mean-keygen | 38.8 ms | 38.8 ms | 38.8 ms | median | 1 |
| <a id="cpu-party-set-t5-n7-f4-row1-format65-sets-all-keys1"></a>cpu-party-set | 16.2 ms | 16.2 ms | 16.2 ms | median | 1 |
| <a id="in-bytes-keygen-t5-n7-f4-row1-format65-sets-all-keys1"></a>in-bytes-keygen | 75.2 kB | 75.2 kB | 75.2 kB | mean | 1 |
| <a id="rounds-keygen-t5-n7-f4-row1-format65-sets-all-keys1"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="runs-keygen-t5-n7-f4-row1-format65-sets-all-keys1"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t5-n7-f4-row1-format65-sets-all-keys1"></a>store | 686 kB | 686 kB | 686 kB | mean | 1 |
| <a id="store-entry-t5-n7-f4-row1-format65-sets-all-keys1"></a>store-entry | 67 kB | 67 kB | 67 kB | mean | 1 |
| <a id="wall-keygen-t5-n7-f4-row1-format65-sets-all-keys1"></a>wall-keygen | 39.8 ms | 39.8 ms | 39.8 ms | median | 1 |

<a id="t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>

## t = 7, n = 10, f = 6, row = 3, format = 65, sets = all, keys = 1, pool = 16380, coins = engine, stock = 4

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>accept | 0.08 | 0.08 | 0.08 | mean | 10946 |
| <a id="attempts-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>attempts | 12.9 | 12.9 | 12.9 | mean | 848 |
| <a id="blocks-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>blocks | 1.61 | 1.61 | 1.61 | mean | 848 |
| <a id="bytes-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-file | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="bytes-first-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-first | 9.52 MB | 9.51 MB | 9.54 MB | mean | 3 |
| <a id="bytes-first-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-first-file | 10.1 MB | 10.1 MB | 10.2 MB | mean | 3 |
| <a id="bytes-later-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-later | 136 kB | 136 kB | 136 kB | mean | 848 |
| <a id="bytes-offline-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-offline | 70.7 kB | 70.7 kB | 70.7 kB | mean | 848 |
| <a id="bytes-online-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-online | 65 kB | 65 kB | 65 kB | mean | 848 |
| <a id="bytes-pool-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-pool | 26.1 MB | 26.1 MB | 26.1 MB | mean | 1 |
| <a id="coordinator-bytes-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-file | 5.57 MB | 5.57 MB | 5.57 MB | mean | 1 |
| <a id="coordinator-bytes-first-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-first | 57.9 MB | 57.9 MB | 58 MB | mean | 3 |
| <a id="coordinator-bytes-first-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-first-file | 63.5 MB | 63.4 MB | 63.6 MB | mean | 3 |
| <a id="coordinator-bytes-later-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-later | 3 MB | 3 MB | 3 MB | mean | 848 |
| <a id="coordinator-bytes-offline-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-offline | 186 kB | 186 kB | 186 kB | mean | 848 |
| <a id="coordinator-bytes-online-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-online | 2.82 MB | 2.82 MB | 2.82 MB | mean | 848 |
| <a id="coordinator-bytes-pool-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-pool | 157 MB | 157 MB | 157 MB | mean | 1 |
| <a id="cpu-coordinator-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator | 8.74 ms | 8.74 ms | 8.74 ms | median | 848 |
| <a id="cpu-coordinator-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-file | 17.7 s | 17.7 s | 17.7 s | median | 1 |
| <a id="cpu-coordinator-first-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-first | 219 ms | 219 ms | 219 ms | median | 3 |
| <a id="cpu-coordinator-first-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-first-file | 17.9 s | 17.9 s | 17.9 s | median | 3 |
| <a id="cpu-coordinator-offline-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-offline | 792 µs | 792 µs | 792 µs | median | 848 |
| <a id="cpu-coordinator-online-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-online | 7.95 ms | 7.95 ms | 7.95 ms | median | 848 |
| <a id="cpu-coordinator-pool-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-pool | 672 ms | 672 ms | 672 ms | median | 1 |
| <a id="cpu-party-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party | 659 ms | 659 ms | 659 ms | median | 848 |
| <a id="cpu-party-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-file | 67.1 s | 67.1 s | 67.1 s | median | 1 |
| <a id="cpu-party-first-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-first | 4.08 s | 4.08 s | 4.08 s | median | 3 |
| <a id="cpu-party-first-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-first-file | 71 s | 71 s | 71 s | median | 3 |
| <a id="cpu-party-mean-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-mean | 654 ms | 654 ms | 654 ms | median | 848 |
| <a id="cpu-party-mean-offline-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-mean-offline | 312 ms | 312 ms | 312 ms | median | 848 |
| <a id="cpu-party-mean-online-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-mean-online | 343 ms | 343 ms | 343 ms | median | 848 |
| <a id="cpu-party-offline-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-offline | 314 ms | 314 ms | 314 ms | median | 848 |
| <a id="cpu-party-online-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-online | 345 ms | 345 ms | 345 ms | median | 848 |
| <a id="cpu-party-pool-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-pool | 100 s | 100 s | 100 s | median | 1 |
| <a id="file-bytes-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="files-tried-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>files-tried | 1 | 1 | 1 | mean | 1 |
| <a id="format-pass-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>format-pass | 0.968 | 0.968 | 0.968 | mean | 876 |
| <a id="in-bytes-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-file | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="in-bytes-first-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-first | 8.29 MB | 8.28 MB | 8.31 MB | mean | 3 |
| <a id="in-bytes-first-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-first-file | 8.91 MB | 8.9 MB | 8.92 MB | mean | 3 |
| <a id="in-bytes-later-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-later | 429 kB | 429 kB | 429 kB | mean | 848 |
| <a id="in-bytes-offline-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-offline | 26.7 kB | 26.7 kB | 26.7 kB | mean | 848 |
| <a id="in-bytes-online-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-online | 403 kB | 403 kB | 403 kB | mean | 848 |
| <a id="in-bytes-pool-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-pool | 22.6 MB | 22.6 MB | 22.6 MB | mean | 1 |
| <a id="rounds-commit-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-commit | 1.57 | 1.57 | 1.57 | mean | 848 |
| <a id="rounds-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-file | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-first-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-first | 33 | 32 | 35 | mean | 3 |
| <a id="rounds-first-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-first-file | 34 | 33 | 36 | mean | 3 |
| <a id="rounds-online-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-online | 5.32 | 5.32 | 5.32 | mean | 848 |
| <a id="rounds-online-p90-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-online-p90 | 8 | 4 | 24 | p90 | 848 |
| <a id="rounds-pool-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-pool | 27 | 27 | 27 | mean | 1 |
| <a id="sessions-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>sessions | 1 | 1 | 1 | mean | 1 |
| <a id="sessions-first-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>sessions-first | 1 | 1 | 1 | mean | 3 |
| <a id="store-pool-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>store-pool | 111 MB | 111 MB | 111 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>verify-bytes-first | 54.3 kB | 54.3 kB | 54.3 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>verify-time | 199 µs | 199 µs | 199 µs | median | 992 |
| <a id="verify-time-first-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>verify-time-first | 2.07 ms | 2.07 ms | 2.07 ms | median | 124 |
| <a id="wall-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall | 680 ms | 680 ms | 680 ms | median | 848 |
| <a id="wall-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-file | 84.7 s | 84.7 s | 84.7 s | median | 1 |
| <a id="wall-first-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-first | 4.34 s | 4.34 s | 4.34 s | median | 3 |
| <a id="wall-first-file-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-first-file | 89.1 s | 89.1 s | 89.1 s | median | 3 |
| <a id="wall-install-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-install | 17.7 s | 17.7 s | 17.7 s | median | 1 |
| <a id="wall-make-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-make | 49.4 s | 49.4 s | 49.4 s | median | 1 |
| <a id="wall-offline-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-offline | 320 ms | 320 ms | 320 ms | median | 848 |
| <a id="wall-online-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-online | 361 ms | 361 ms | 361 ms | median | 848 |
| <a id="wall-online-p90-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-online-p90 | 424 ms | 322 ms | 1.43 s | p90 | 848 |
| <a id="wall-pool-t7-n10-f6-row3-format65-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-pool | 101 s | 101 s | 101 s | median | 1 |

<a id="t7-n10-f6-row3-format65-sets-all-keys1"></a>

## t = 7, n = 10, f = 6, row = 3, format = 65, sets = all, keys = 1

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t7-n10-f6-row3-format65-sets-all-keys1"></a>bytes-keygen | 26.7 kB | 26.7 kB | 26.7 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-row3-format65-sets-all-keys1"></a>coordinator-bytes-keygen | 1.1 MB | 1.1 MB | 1.1 MB | mean | 1 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-row3-format65-sets-all-keys1"></a>cpu-coordinator-keygen | 926 µs | 926 µs | 926 µs | median | 1 |
| <a id="cpu-party-keygen-t7-n10-f6-row3-format65-sets-all-keys1"></a>cpu-party-keygen | 176 ms | 176 ms | 176 ms | median | 1 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-row3-format65-sets-all-keys1"></a>cpu-party-mean-keygen | 168 ms | 168 ms | 168 ms | median | 1 |
| <a id="cpu-party-set-t7-n10-f6-row3-format65-sets-all-keys1"></a>cpu-party-set | 39 ms | 39 ms | 39 ms | median | 1 |
| <a id="in-bytes-keygen-t7-n10-f6-row3-format65-sets-all-keys1"></a>in-bytes-keygen | 110 kB | 110 kB | 110 kB | mean | 1 |
| <a id="rounds-keygen-t7-n10-f6-row3-format65-sets-all-keys1"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="runs-keygen-t7-n10-f6-row3-format65-sets-all-keys1"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t7-n10-f6-row3-format65-sets-all-keys1"></a>store | 715 kB | 715 kB | 715 kB | mean | 1 |
| <a id="store-entry-t7-n10-f6-row3-format65-sets-all-keys1"></a>store-entry | 95.7 kB | 95.7 kB | 95.7 kB | mean | 1 |
| <a id="wall-keygen-t7-n10-f6-row3-format65-sets-all-keys1"></a>wall-keygen | 178 ms | 178 ms | 178 ms | median | 1 |

<a id="t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>

## t = 7, n = 10, f = 6, row = 211, format = 65, kind = 2, sets = all, keys = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>bytes-keygen | 27.6 kB | 27.6 kB | 27.6 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>coordinator-bytes-keygen | 1.16 MB | 1.16 MB | 1.16 MB | mean | 3 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>cpu-coordinator-keygen | 887 µs | 851 µs | 1.04 ms | median | 3 |
| <a id="cpu-party-keygen-t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>cpu-party-keygen | 174 ms | 173 ms | 175 ms | median | 3 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>cpu-party-mean-keygen | 169 ms | 168 ms | 169 ms | median | 3 |
| <a id="cpu-party-set-t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>cpu-party-set | 45.2 ms | 43.9 ms | 45.6 ms | median | 3 |
| <a id="in-bytes-keygen-t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>in-bytes-keygen | 116 kB | 116 kB | 116 kB | mean | 3 |
| <a id="rounds-keygen-t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="runs-keygen-t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>runs-keygen | 1 | 1 | 1 | mean | 3 |
| <a id="store-t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>store | 715 kB | 715 kB | 715 kB | mean | 3 |
| <a id="store-entry-t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>store-entry | 95.7 kB | 95.7 kB | 95.7 kB | mean | 3 |
| <a id="wall-keygen-t7-n10-f6-row211-format65-kind2-sets-all-keys3"></a>wall-keygen | 177 ms | 176 ms | 177 ms | median | 3 |

<a id="t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>

## t = 7, n = 10, f = 6, row = 211, format = 65, kind = 3, sets = all, keys = 3

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>bytes-keygen | 29.7 kB | 29.7 kB | 29.7 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>coordinator-bytes-keygen | 1.37 MB | 1.37 MB | 1.37 MB | mean | 3 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>cpu-coordinator-keygen | 1.11 ms | 1.11 ms | 1.23 ms | median | 3 |
| <a id="cpu-party-keygen-t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>cpu-party-keygen | 172 ms | 172 ms | 172 ms | median | 3 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>cpu-party-mean-keygen | 171 ms | 171 ms | 172 ms | median | 3 |
| <a id="cpu-party-set-t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>cpu-party-set | 39 ms | 38.8 ms | 41 ms | median | 3 |
| <a id="in-bytes-keygen-t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>in-bytes-keygen | 137 kB | 137 kB | 137 kB | mean | 3 |
| <a id="rounds-keygen-t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="runs-keygen-t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>runs-keygen | 1 | 1 | 1 | mean | 3 |
| <a id="store-t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>store | 723 kB | 723 kB | 723 kB | mean | 3 |
| <a id="store-entry-t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>store-entry | 104 kB | 104 kB | 104 kB | mean | 3 |
| <a id="wall-keygen-t7-n10-f6-row211-format65-kind3-sets-all-keys3"></a>wall-keygen | 174 ms | 174 ms | 174 ms | median | 3 |

<a id="t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>

## t = 7, n = 10, f = 6, row = 201, format = 87, kind = 2, sets = all, keys = 3

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>bytes-keygen | 29.1 kB | 29.1 kB | 29.1 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>coordinator-bytes-keygen | 1.3 MB | 1.3 MB | 1.3 MB | mean | 3 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>cpu-coordinator-keygen | 998 µs | 997 µs | 1.11 ms | median | 3 |
| <a id="cpu-party-keygen-t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>cpu-party-keygen | 194 ms | 193 ms | 194 ms | median | 3 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>cpu-party-mean-keygen | 191 ms | 191 ms | 191 ms | median | 3 |
| <a id="cpu-party-set-t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>cpu-party-set | 46.3 ms | 46.2 ms | 46.6 ms | median | 3 |
| <a id="in-bytes-keygen-t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>in-bytes-keygen | 131 kB | 131 kB | 131 kB | mean | 3 |
| <a id="rounds-keygen-t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="runs-keygen-t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>runs-keygen | 1 | 1 | 1 | mean | 3 |
| <a id="store-t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>store | 716 kB | 716 kB | 716 kB | mean | 3 |
| <a id="store-entry-t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>store-entry | 97.2 kB | 97.2 kB | 97.2 kB | mean | 3 |
| <a id="wall-keygen-t7-n10-f6-row201-format87-kind2-sets-all-keys3"></a>wall-keygen | 195 ms | 195 ms | 196 ms | median | 3 |

<a id="t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>

## t = 7, n = 10, f = 6, row = 201, format = 87, kind = 3, sets = all, keys = 3

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>bytes-keygen | 32 kB | 32 kB | 32 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>coordinator-bytes-keygen | 1.59 MB | 1.59 MB | 1.59 MB | mean | 3 |
| <a id="cpu-coordinator-keygen-t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>cpu-coordinator-keygen | 1.72 ms | 1.6 ms | 1.79 ms | median | 3 |
| <a id="cpu-party-keygen-t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>cpu-party-keygen | 217 ms | 216 ms | 217 ms | median | 3 |
| <a id="cpu-party-mean-keygen-t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>cpu-party-mean-keygen | 211 ms | 211 ms | 212 ms | median | 3 |
| <a id="cpu-party-set-t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>cpu-party-set | 48.6 ms | 48.4 ms | 50 ms | median | 3 |
| <a id="in-bytes-keygen-t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>in-bytes-keygen | 159 kB | 159 kB | 159 kB | mean | 3 |
| <a id="rounds-keygen-t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="runs-keygen-t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>runs-keygen | 1 | 1 | 1 | mean | 3 |
| <a id="store-t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>store | 727 kB | 727 kB | 727 kB | mean | 3 |
| <a id="store-entry-t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>store-entry | 108 kB | 108 kB | 108 kB | mean | 3 |
| <a id="wall-keygen-t7-n10-f6-row201-format87-kind3-sets-all-keys3"></a>wall-keygen | 219 ms | 218 ms | 219 ms | median | 3 |

<a id="t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>

## t = 13, n = 19, f = 12, row = 25, format = 87, sets = all, keys = 1, pool = 16380, coins = engine, stock = 4

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>accept | 0.0834 | 0.0834 | 0.0834 | mean | 10613 |
| <a id="attempts-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>attempts | 12.2 | 12.2 | 12.2 | mean | 872 |
| <a id="blocks-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>blocks | 1.57 | 1.57 | 1.57 | mean | 872 |
| <a id="bytes-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-file | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="bytes-first-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-first | 9.61 MB | 9.58 MB | 9.65 MB | mean | 3 |
| <a id="bytes-first-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-first-file | 10.2 MB | 10.2 MB | 10.3 MB | mean | 3 |
| <a id="bytes-later-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-later | 147 kB | 147 kB | 147 kB | mean | 872 |
| <a id="bytes-offline-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-offline | 82.1 kB | 82.1 kB | 82.1 kB | mean | 872 |
| <a id="bytes-online-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-online | 65.4 kB | 65.4 kB | 65.4 kB | mean | 872 |
| <a id="bytes-pool-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>bytes-pool | 26.2 MB | 26.2 MB | 26.2 MB | mean | 1 |
| <a id="coordinator-bytes-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-file | 11.1 MB | 11.1 MB | 11.1 MB | mean | 1 |
| <a id="coordinator-bytes-first-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-first | 120 MB | 119 MB | 120 MB | mean | 3 |
| <a id="coordinator-bytes-first-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-first-file | 131 MB | 130 MB | 131 MB | mean | 3 |
| <a id="coordinator-bytes-later-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-later | 10.3 MB | 10.3 MB | 10.3 MB | mean | 872 |
| <a id="coordinator-bytes-offline-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-offline | 342 kB | 342 kB | 342 kB | mean | 872 |
| <a id="coordinator-bytes-online-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-online | 9.92 MB | 9.92 MB | 9.92 MB | mean | 872 |
| <a id="coordinator-bytes-pool-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>coordinator-bytes-pool | 298 MB | 298 MB | 298 MB | mean | 1 |
| <a id="cpu-coordinator-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator | 15.4 ms | 15.4 ms | 15.4 ms | median | 872 |
| <a id="cpu-coordinator-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-file | 23.7 s | 23.7 s | 23.7 s | median | 1 |
| <a id="cpu-coordinator-first-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-first | 363 ms | 363 ms | 363 ms | median | 3 |
| <a id="cpu-coordinator-first-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-first-file | 24.1 s | 24.1 s | 24.1 s | median | 3 |
| <a id="cpu-coordinator-offline-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-offline | 1.2 ms | 1.2 ms | 1.2 ms | median | 872 |
| <a id="cpu-coordinator-online-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-online | 14.2 ms | 14.2 ms | 14.2 ms | median | 872 |
| <a id="cpu-coordinator-pool-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-coordinator-pool | 1.05 s | 1.05 s | 1.05 s | median | 1 |
| <a id="cpu-party-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party | 840 ms | 840 ms | 840 ms | median | 872 |
| <a id="cpu-party-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-file | 70.6 s | 70.6 s | 70.6 s | median | 1 |
| <a id="cpu-party-first-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-first | 4.52 s | 4.52 s | 4.52 s | median | 3 |
| <a id="cpu-party-first-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-first-file | 75 s | 75 s | 75 s | median | 3 |
| <a id="cpu-party-mean-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-mean | 837 ms | 837 ms | 837 ms | median | 872 |
| <a id="cpu-party-mean-offline-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-mean-offline | 329 ms | 329 ms | 329 ms | median | 872 |
| <a id="cpu-party-mean-online-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-mean-online | 509 ms | 509 ms | 509 ms | median | 872 |
| <a id="cpu-party-offline-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-offline | 329 ms | 329 ms | 329 ms | median | 872 |
| <a id="cpu-party-online-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-online | 512 ms | 512 ms | 512 ms | median | 872 |
| <a id="cpu-party-pool-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>cpu-party-pool | 99.1 s | 99.1 s | 99.1 s | median | 1 |
| <a id="file-bytes-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="files-tried-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>files-tried | 1 | 1 | 1 | mean | 1 |
| <a id="format-pass-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>format-pass | 0.985 | 0.985 | 0.985 | mean | 885 |
| <a id="in-bytes-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-file | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="in-bytes-first-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-first | 9.28 MB | 9.25 MB | 9.32 MB | mean | 3 |
| <a id="in-bytes-first-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-first-file | 9.81 MB | 9.78 MB | 9.85 MB | mean | 3 |
| <a id="in-bytes-later-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-later | 790 kB | 790 kB | 790 kB | mean | 872 |
| <a id="in-bytes-offline-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-offline | 26.4 kB | 26.4 kB | 26.4 kB | mean | 872 |
| <a id="in-bytes-online-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-online | 763 kB | 763 kB | 763 kB | mean | 872 |
| <a id="in-bytes-pool-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>in-bytes-pool | 23 MB | 23 MB | 23 MB | mean | 1 |
| <a id="rounds-commit-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-commit | 1.54 | 1.54 | 1.54 | mean | 872 |
| <a id="rounds-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-file | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-first-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-first | 35 | 32 | 38 | mean | 3 |
| <a id="rounds-first-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-first-file | 36 | 33 | 39 | mean | 3 |
| <a id="rounds-online-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-online | 5.19 | 5.19 | 5.19 | mean | 872 |
| <a id="rounds-online-p90-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-online-p90 | 8 | 4 | 22 | p90 | 872 |
| <a id="rounds-pool-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>rounds-pool | 27 | 27 | 27 | mean | 1 |
| <a id="sessions-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>sessions | 1 | 1 | 1 | mean | 1 |
| <a id="sessions-first-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>sessions-first | 1 | 1 | 1 | mean | 3 |
| <a id="store-pool-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>store-pool | 111 MB | 111 MB | 111 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-bytes-first-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>verify-bytes-first | 110 kB | 110 kB | 110 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>verify-time | 313 µs | 313 µs | 313 µs | median | 496 |
| <a id="verify-time-first-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>verify-time-first | 3.88 ms | 3.82 ms | 3.89 ms | median | 62 |
| <a id="wall-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall | 872 ms | 872 ms | 872 ms | median | 872 |
| <a id="wall-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-file | 94.3 s | 94.3 s | 94.3 s | median | 1 |
| <a id="wall-first-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-first | 4.94 s | 4.94 s | 4.94 s | median | 3 |
| <a id="wall-first-file-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-first-file | 99.3 s | 99.3 s | 99.3 s | median | 3 |
| <a id="wall-install-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-install | 23.7 s | 23.7 s | 23.7 s | median | 1 |
| <a id="wall-make-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-make | 46.9 s | 46.9 s | 46.9 s | median | 1 |
| <a id="wall-offline-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-offline | 335 ms | 335 ms | 335 ms | median | 872 |
| <a id="wall-online-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-online | 537 ms | 537 ms | 537 ms | median | 872 |
| <a id="wall-online-p90-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-online-p90 | 627 ms | 493 ms | 1.8 s | p90 | 872 |
| <a id="wall-pool-t13-n19-f12-row25-format87-sets-all-keys1-pool16380-coins-engine-stock4"></a>wall-pool | 100 s | 100 s | 100 s | median | 1 |

<a id="t13-n19-f12-row25-format87-sets-all-keys1"></a>

## t = 13, n = 19, f = 12, row = 25, format = 87, sets = all, keys = 1

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t13-n19-f12-row25-format87-sets-all-keys1"></a>bytes-keygen | 622 kB | 622 kB | 622 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t13-n19-f12-row25-format87-sets-all-keys1"></a>coordinator-bytes-keygen | 18.1 MB | 18.1 MB | 18.1 MB | mean | 1 |
| <a id="cpu-coordinator-keygen-t13-n19-f12-row25-format87-sets-all-keys1"></a>cpu-coordinator-keygen | 19.8 ms | 19.8 ms | 19.8 ms | median | 1 |
| <a id="cpu-party-keygen-t13-n19-f12-row25-format87-sets-all-keys1"></a>cpu-party-keygen | 38.2 s | 38.2 s | 38.2 s | median | 1 |
| <a id="cpu-party-mean-keygen-t13-n19-f12-row25-format87-sets-all-keys1"></a>cpu-party-mean-keygen | 38 s | 38 s | 38 s | median | 1 |
| <a id="cpu-party-set-t13-n19-f12-row25-format87-sets-all-keys1"></a>cpu-party-set | 6.11 s | 6.11 s | 6.11 s | median | 1 |
| <a id="in-bytes-keygen-t13-n19-f12-row25-format87-sets-all-keys1"></a>in-bytes-keygen | 971 kB | 971 kB | 971 kB | mean | 1 |
| <a id="rounds-keygen-t13-n19-f12-row25-format87-sets-all-keys1"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="runs-keygen-t13-n19-f12-row25-format87-sets-all-keys1"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t13-n19-f12-row25-format87-sets-all-keys1"></a>store | 1.4 MB | 1.4 MB | 1.4 MB | mean | 1 |
| <a id="store-entry-t13-n19-f12-row25-format87-sets-all-keys1"></a>store-entry | 779 kB | 779 kB | 779 kB | mean | 1 |
| <a id="wall-keygen-t13-n19-f12-row25-format87-sets-all-keys1"></a>wall-keygen | 38.3 s | 38.3 s | 38.3 s | median | 1 |

<a id="t13-n19-f12-row25-format87-sets-7-keys3"></a>

## t = 13, n = 19, f = 12, row = 25, format = 87, sets = 7, keys = 3

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t13-n19-f12-row25-format87-sets-7-keys3"></a>bytes-keygen | 622 kB | 622 kB | 622 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t13-n19-f12-row25-format87-sets-7-keys3"></a>coordinator-bytes-keygen | 18.1 MB | 18.1 MB | 18.1 MB | mean | 3 |
| <a id="cpu-coordinator-keygen-t13-n19-f12-row25-format87-sets-7-keys3"></a>cpu-coordinator-keygen | 14.4 ms | 14.4 ms | 16.9 ms | median | 3 |
| <a id="cpu-party-keygen-t13-n19-f12-row25-format87-sets-7-keys3"></a>cpu-party-keygen | 6.34 s | 6.34 s | 6.35 s | median | 3 |
| <a id="cpu-party-mean-keygen-t13-n19-f12-row25-format87-sets-7-keys3"></a>cpu-party-mean-keygen | 6.21 s | 6.19 s | 6.22 s | median | 3 |
| <a id="cpu-party-set-t13-n19-f12-row25-format87-sets-7-keys3"></a>cpu-party-set | 9.73 ms | 9.54 ms | 9.82 ms | median | 3 |
| <a id="in-bytes-keygen-t13-n19-f12-row25-format87-sets-7-keys3"></a>in-bytes-keygen | 971 kB | 971 kB | 971 kB | mean | 3 |
| <a id="rounds-keygen-t13-n19-f12-row25-format87-sets-7-keys3"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="runs-keygen-t13-n19-f12-row25-format87-sets-7-keys3"></a>runs-keygen | 1 | 1 | 1 | mean | 3 |
| <a id="store-t13-n19-f12-row25-format87-sets-7-keys3"></a>store | 914 kB | 914 kB | 914 kB | mean | 3 |
| <a id="store-entry-t13-n19-f12-row25-format87-sets-7-keys3"></a>store-entry | 295 kB | 295 kB | 295 kB | mean | 3 |
| <a id="wall-keygen-t13-n19-f12-row25-format87-sets-7-keys3"></a>wall-keygen | 6.36 s | 6.36 s | 6.37 s | median | 3 |

<a id="t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>

## t = 17, n = 25, f = 16, row = 26, format = 87, sets = 11, keys = 1, pool = 16375, coins = engine, stock = 4

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>accept | 0.0406 | 0.0406 | 0.0406 | mean | 10447 |
| <a id="attempts-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>attempts | 25.5 | 25.5 | 25.5 | mean | 410 |
| <a id="blocks-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>blocks | 1.6 | 1.6 | 1.6 | mean | 410 |
| <a id="bytes-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>bytes-file | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="bytes-first-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>bytes-first | 9.77 MB | 9.63 MB | 9.98 MB | mean | 3 |
| <a id="bytes-first-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>bytes-first-file | 10.4 MB | 10.3 MB | 10.6 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>bytes-later | 246 kB | 246 kB | 246 kB | mean | 410 |
| <a id="bytes-offline-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>bytes-offline | 179 kB | 179 kB | 179 kB | mean | 410 |
| <a id="bytes-online-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>bytes-online | 67.1 kB | 67.1 kB | 67.1 kB | mean | 410 |
| <a id="bytes-pool-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>bytes-pool | 27.7 MB | 27.7 MB | 27.7 MB | mean | 1 |
| <a id="coordinator-bytes-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-file | 14.9 MB | 14.9 MB | 14.9 MB | mean | 1 |
| <a id="coordinator-bytes-first-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-first | 175 MB | 168 MB | 189 MB | mean | 3 |
| <a id="coordinator-bytes-first-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-first-file | 190 MB | 183 MB | 203 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-later | 19.3 MB | 19.3 MB | 19.3 MB | mean | 410 |
| <a id="coordinator-bytes-offline-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-offline | 1.02 MB | 1.02 MB | 1.02 MB | mean | 410 |
| <a id="coordinator-bytes-online-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-online | 18.3 MB | 18.3 MB | 18.3 MB | mean | 410 |
| <a id="coordinator-bytes-pool-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-pool | 418 MB | 418 MB | 418 MB | mean | 1 |
| <a id="cpu-coordinator-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator | 32.6 ms | 32.6 ms | 32.6 ms | median | 410 |
| <a id="cpu-coordinator-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator-file | 24.1 s | 24.1 s | 24.1 s | median | 1 |
| <a id="cpu-coordinator-first-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator-first | 467 ms | 467 ms | 467 ms | median | 3 |
| <a id="cpu-coordinator-first-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator-first-file | 24.5 s | 24.5 s | 24.5 s | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator-offline | 3.27 ms | 3.27 ms | 3.27 ms | median | 410 |
| <a id="cpu-coordinator-online-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator-online | 29.3 ms | 29.3 ms | 29.3 ms | median | 410 |
| <a id="cpu-coordinator-pool-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator-pool | 1.34 s | 1.34 s | 1.34 s | median | 1 |
| <a id="cpu-party-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-party | 1.37 s | 1.37 s | 1.37 s | median | 410 |
| <a id="cpu-party-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-party-file | 72.8 s | 72.8 s | 72.8 s | median | 1 |
| <a id="cpu-party-first-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-party-first | 5.83 s | 5.83 s | 5.83 s | median | 3 |
| <a id="cpu-party-first-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-party-first-file | 78.4 s | 78.4 s | 78.4 s | median | 3 |
| <a id="cpu-party-mean-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-party-mean | 1.37 s | 1.37 s | 1.37 s | median | 410 |
| <a id="cpu-party-mean-offline-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-party-mean-offline | 599 ms | 599 ms | 599 ms | median | 410 |
| <a id="cpu-party-mean-online-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-party-mean-online | 767 ms | 767 ms | 767 ms | median | 410 |
| <a id="cpu-party-offline-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-party-offline | 602 ms | 602 ms | 602 ms | median | 410 |
| <a id="cpu-party-online-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-party-online | 768 ms | 768 ms | 768 ms | median | 410 |
| <a id="cpu-party-pool-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>cpu-party-pool | 57.3 s | 57.3 s | 57.3 s | median | 1 |
| <a id="file-bytes-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="files-tried-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>files-tried | 1 | 1 | 1 | mean | 1 |
| <a id="format-pass-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>format-pass | 0.967 | 0.967 | 0.967 | mean | 424 |
| <a id="in-bytes-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>in-bytes-file | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="in-bytes-first-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>in-bytes-first | 10.3 MB | 9.92 MB | 11.1 MB | mean | 3 |
| <a id="in-bytes-first-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>in-bytes-first-file | 11 MB | 10.5 MB | 11.7 MB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>in-bytes-later | 1.14 MB | 1.14 MB | 1.14 MB | mean | 410 |
| <a id="in-bytes-offline-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>in-bytes-offline | 60.3 kB | 60.3 kB | 60.3 kB | mean | 410 |
| <a id="in-bytes-online-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>in-bytes-online | 1.08 MB | 1.08 MB | 1.08 MB | mean | 410 |
| <a id="in-bytes-pool-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>in-bytes-pool | 24.7 MB | 24.7 MB | 24.7 MB | mean | 1 |
| <a id="rounds-commit-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>rounds-commit | 1.58 | 1.58 | 1.58 | mean | 410 |
| <a id="rounds-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>rounds-file | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-first-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>rounds-first | 39.7 | 34 | 48 | mean | 3 |
| <a id="rounds-first-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>rounds-first-file | 40.7 | 35 | 49 | mean | 3 |
| <a id="rounds-online-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>rounds-online | 5.28 | 5.28 | 5.28 | mean | 410 |
| <a id="rounds-online-p90-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>rounds-online-p90 | 8 | 4 | 22 | p90 | 410 |
| <a id="rounds-pool-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>rounds-pool | 29 | 29 | 29 | mean | 1 |
| <a id="sessions-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>sessions | 1 | 1 | 1 | mean | 1 |
| <a id="sessions-first-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>sessions-first | 1 | 1 | 1 | mean | 3 |
| <a id="store-pool-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>store-pool | 113 MB | 113 MB | 113 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-bytes-first-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>verify-bytes-first | 138 kB | 138 kB | 138 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>verify-time | 312 µs | 312 µs | 313 µs | median | 496 |
| <a id="verify-time-first-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>verify-time-first | 4.96 ms | 4.96 ms | 4.97 ms | median | 62 |
| <a id="wall-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>wall | 1.44 s | 1.44 s | 1.44 s | median | 410 |
| <a id="wall-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>wall-file | 96.9 s | 96.9 s | 96.9 s | median | 1 |
| <a id="wall-first-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>wall-first | 6.42 s | 6.42 s | 6.42 s | median | 3 |
| <a id="wall-first-file-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>wall-first-file | 103 s | 103 s | 103 s | median | 3 |
| <a id="wall-install-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>wall-install | 24.1 s | 24.1 s | 24.1 s | median | 1 |
| <a id="wall-make-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>wall-make | 48.8 s | 48.8 s | 48.8 s | median | 1 |
| <a id="wall-offline-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>wall-offline | 620 ms | 620 ms | 620 ms | median | 410 |
| <a id="wall-online-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>wall-online | 820 ms | 820 ms | 820 ms | median | 410 |
| <a id="wall-online-p90-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>wall-online-p90 | 1.04 s | 707 ms | 3.02 s | p90 | 410 |
| <a id="wall-pool-t17-n25-f16-row26-format87-sets-11-keys1-pool16375-coins-engine-stock4"></a>wall-pool | 58.9 s | 58.9 s | 58.9 s | median | 1 |

<a id="t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>

## t = 17, n = 25, f = 16, row = 26, format = 87, sets = all, keys = 1, pool = 16375, coins = engine, stock = 4

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>accept | 0.0406 | 0.0406 | 0.0406 | mean | 10391 |
| <a id="attempts-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>attempts | 25.8 | 25.8 | 25.8 | mean | 403 |
| <a id="blocks-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>blocks | 1.63 | 1.63 | 1.63 | mean | 403 |
| <a id="bytes-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>bytes-file | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="bytes-first-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>bytes-first | 9.66 MB | 9.63 MB | 9.7 MB | mean | 3 |
| <a id="bytes-first-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>bytes-first-file | 10.3 MB | 10.3 MB | 10.3 MB | mean | 3 |
| <a id="bytes-later-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>bytes-later | 250 kB | 250 kB | 250 kB | mean | 403 |
| <a id="bytes-offline-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>bytes-offline | 181 kB | 181 kB | 181 kB | mean | 403 |
| <a id="bytes-online-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>bytes-online | 69.4 kB | 69.4 kB | 69.4 kB | mean | 403 |
| <a id="bytes-pool-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>bytes-pool | 27.7 MB | 27.7 MB | 27.7 MB | mean | 1 |
| <a id="coordinator-bytes-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-file | 14.9 MB | 14.9 MB | 14.9 MB | mean | 1 |
| <a id="coordinator-bytes-first-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-first | 168 MB | 168 MB | 169 MB | mean | 3 |
| <a id="coordinator-bytes-first-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-first-file | 183 MB | 183 MB | 184 MB | mean | 3 |
| <a id="coordinator-bytes-later-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-later | 19.6 MB | 19.6 MB | 19.6 MB | mean | 403 |
| <a id="coordinator-bytes-offline-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-offline | 1.04 MB | 1.04 MB | 1.04 MB | mean | 403 |
| <a id="coordinator-bytes-online-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-online | 18.6 MB | 18.6 MB | 18.6 MB | mean | 403 |
| <a id="coordinator-bytes-pool-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>coordinator-bytes-pool | 418 MB | 418 MB | 418 MB | mean | 1 |
| <a id="cpu-coordinator-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator | 33.1 ms | 33.1 ms | 33.1 ms | median | 403 |
| <a id="cpu-coordinator-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator-file | 23.7 s | 23.7 s | 23.7 s | median | 1 |
| <a id="cpu-coordinator-first-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator-first | 460 ms | 460 ms | 460 ms | median | 3 |
| <a id="cpu-coordinator-first-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator-first-file | 24.2 s | 24.2 s | 24.2 s | median | 3 |
| <a id="cpu-coordinator-offline-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator-offline | 3.35 ms | 3.35 ms | 3.35 ms | median | 403 |
| <a id="cpu-coordinator-online-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator-online | 29.8 ms | 29.8 ms | 29.8 ms | median | 403 |
| <a id="cpu-coordinator-pool-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-coordinator-pool | 1.35 s | 1.35 s | 1.35 s | median | 1 |
| <a id="cpu-party-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-party | 1.38 s | 1.38 s | 1.38 s | median | 403 |
| <a id="cpu-party-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-party-file | 71.8 s | 71.8 s | 71.8 s | median | 1 |
| <a id="cpu-party-first-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-party-first | 5.09 s | 5.09 s | 5.09 s | median | 3 |
| <a id="cpu-party-first-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-party-first-file | 76.6 s | 76.6 s | 76.6 s | median | 3 |
| <a id="cpu-party-mean-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-party-mean | 1.38 s | 1.38 s | 1.38 s | median | 403 |
| <a id="cpu-party-mean-offline-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-party-mean-offline | 602 ms | 602 ms | 602 ms | median | 403 |
| <a id="cpu-party-mean-online-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-party-mean-online | 777 ms | 777 ms | 777 ms | median | 403 |
| <a id="cpu-party-offline-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-party-offline | 604 ms | 604 ms | 604 ms | median | 403 |
| <a id="cpu-party-online-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-party-online | 778 ms | 778 ms | 778 ms | median | 403 |
| <a id="cpu-party-pool-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>cpu-party-pool | 56.7 s | 56.7 s | 56.7 s | median | 1 |
| <a id="file-bytes-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="files-tried-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>files-tried | 1 | 1 | 1 | mean | 1 |
| <a id="format-pass-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>format-pass | 0.955 | 0.955 | 0.955 | mean | 422 |
| <a id="in-bytes-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>in-bytes-file | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="in-bytes-first-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>in-bytes-first | 9.95 MB | 9.92 MB | 9.99 MB | mean | 3 |
| <a id="in-bytes-first-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>in-bytes-first-file | 10.6 MB | 10.5 MB | 10.6 MB | mean | 3 |
| <a id="in-bytes-later-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>in-bytes-later | 1.15 MB | 1.15 MB | 1.15 MB | mean | 403 |
| <a id="in-bytes-offline-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>in-bytes-offline | 61.3 kB | 61.3 kB | 61.3 kB | mean | 403 |
| <a id="in-bytes-online-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>in-bytes-online | 1.09 MB | 1.09 MB | 1.09 MB | mean | 403 |
| <a id="in-bytes-pool-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>in-bytes-pool | 24.7 MB | 24.7 MB | 24.7 MB | mean | 1 |
| <a id="rounds-commit-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>rounds-commit | 1.59 | 1.59 | 1.59 | mean | 403 |
| <a id="rounds-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>rounds-file | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-first-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>rounds-first | 35 | 34 | 37 | mean | 3 |
| <a id="rounds-first-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>rounds-first-file | 36 | 35 | 38 | mean | 3 |
| <a id="rounds-online-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>rounds-online | 5.38 | 5.38 | 5.38 | mean | 403 |
| <a id="rounds-online-p90-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>rounds-online-p90 | 8 | 4 | 21 | p90 | 403 |
| <a id="rounds-pool-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>rounds-pool | 29 | 29 | 29 | mean | 1 |
| <a id="sessions-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>sessions | 1 | 1 | 1 | mean | 1 |
| <a id="sessions-first-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>sessions-first | 1 | 1 | 1 | mean | 3 |
| <a id="store-pool-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>store-pool | 113 MB | 113 MB | 113 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-bytes-first-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>verify-bytes-first | 138 kB | 138 kB | 138 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>verify-time | 314 µs | 314 µs | 315 µs | median | 496 |
| <a id="verify-time-first-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>verify-time-first | 4.95 ms | 4.94 ms | 4.96 ms | median | 62 |
| <a id="wall-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>wall | 1.45 s | 1.45 s | 1.45 s | median | 403 |
| <a id="wall-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>wall-file | 95.6 s | 95.6 s | 95.6 s | median | 1 |
| <a id="wall-first-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>wall-first | 5.63 s | 5.63 s | 5.63 s | median | 3 |
| <a id="wall-first-file-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>wall-first-file | 101 s | 101 s | 101 s | median | 3 |
| <a id="wall-install-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>wall-install | 23.7 s | 23.7 s | 23.7 s | median | 1 |
| <a id="wall-make-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>wall-make | 48.1 s | 48.1 s | 48.1 s | median | 1 |
| <a id="wall-offline-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>wall-offline | 621 ms | 621 ms | 621 ms | median | 403 |
| <a id="wall-online-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>wall-online | 829 ms | 829 ms | 829 ms | median | 403 |
| <a id="wall-online-p90-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>wall-online-p90 | 1.02 s | 695 ms | 3.1 s | p90 | 403 |
| <a id="wall-pool-t17-n25-f16-row26-format87-sets-all-keys1-pool16375-coins-engine-stock4"></a>wall-pool | 58.4 s | 58.4 s | 58.4 s | median | 1 |

<a id="t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>

## t = 17, n = 25, f = 16, row = 26, format = 87, sets = 11, keys = 1, threads = 32

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>bytes-keygen | 21.6 MB | 21.6 MB | 21.6 MB | mean | 1 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>coordinator-bytes-keygen | 538 MB | 538 MB | 538 MB | mean | 1 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>cpu-coordinator-keygen | 862 ms | 862 ms | 862 ms | median | 1 |
| <a id="cpu-party-keygen-t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>cpu-party-keygen | 267 s | 267 s | 267 s | median | 1 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>cpu-party-mean-keygen | 265 s | 265 s | 265 s | median | 1 |
| <a id="cpu-party-set-t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>cpu-party-set | 9.4 ms | 9.4 ms | 9.4 ms | median | 1 |
| <a id="in-bytes-keygen-t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>in-bytes-keygen | 21.6 MB | 21.6 MB | 21.6 MB | mean | 1 |
| <a id="rounds-keygen-t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="runs-keygen-t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>store | 1.03 MB | 1.03 MB | 1.03 MB | mean | 1 |
| <a id="store-entry-t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>store-entry | 414 kB | 414 kB | 414 kB | mean | 1 |
| <a id="wall-keygen-t17-n25-f16-row26-format87-sets-11-keys1-threads32"></a>wall-keygen | 10.5 s | 10.5 s | 10.5 s | median | 1 |

<a id="t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>

## t = 17, n = 25, f = 16, row = 26, format = 87, sets = all, keys = 1, threads = 32

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-keygen-t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>bytes-keygen | 21.6 MB | 21.6 MB | 21.6 MB | mean | 1 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>coordinator-bytes-keygen | 538 MB | 538 MB | 538 MB | mean | 1 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>cpu-coordinator-keygen | 879 ms | 879 ms | 879 ms | median | 1 |
| <a id="cpu-party-keygen-t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>cpu-party-keygen | 1,779 s | 1,779 s | 1,779 s | median | 1 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>cpu-party-mean-keygen | 1,767 s | 1,767 s | 1,767 s | median | 1 |
| <a id="cpu-party-set-t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>cpu-party-set | 259 s | 259 s | 259 s | median | 1 |
| <a id="in-bytes-keygen-t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>in-bytes-keygen | 21.6 MB | 21.6 MB | 21.6 MB | mean | 1 |
| <a id="rounds-keygen-t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="runs-keygen-t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>store | 24.4 MB | 24.4 MB | 24.4 MB | mean | 1 |
| <a id="store-entry-t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>store-entry | 23.8 MB | 23.8 MB | 23.8 MB | mean | 1 |
| <a id="wall-keygen-t17-n25-f16-row26-format87-sets-all-keys1-threads32"></a>wall-keygen | 68.1 s | 68.1 s | 68.1 s | median | 1 |
