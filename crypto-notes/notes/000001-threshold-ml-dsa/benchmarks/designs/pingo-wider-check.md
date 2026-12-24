# Measured costs: Pingo for helpers and larger groups

Keys are generated, and the signers make the coins. In a cell t of n, any t = f + 1 holders approve, in turns, while 2f + 1 take part. On teams and on pairs and a triangle, each pool has other active signers, and the rows hold all pools of a run. On teams the idle seats go to the holders with the fewest turns. A stock of two blocks is committed before each message, and a later commitment counts as online. A key generation run that ends at the key check counts toward the key that passes. See the [page](../../ideas/test-hidden/pingo-wider-check.md), [specification](../../specs/glaze-helped.md), [glaze-helped](../../code/glaze/helped).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *key*: a ramp (one piece for each holder if all are active), teams, or pairs and a triangle on Gaussian (triangle) or stock pieces (stock); *signers*: holders that take part in a pool; *active*: signers that draw nonces in a block; *approvers*: holders that approve a message; *block*: attempts of a block; *pool*: attempts of a pool; *stock*: blocks that wait committed before a message; *pools*: pools of a run; *ahead*: whether signers take their points of leaf masks before the message.

Costs of this design: *store-pool*: a ready pool in memory, with its stock; *store-stock*: the bytes that the stock adds; *rounds-pool*: rounds of a pool; *cpu-party-load*: the work to load a signer set from the store; *runs-keygen*: runs of key generation for a key that passes its check.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh glaze-helped 3-of-5` | measured, 8 | `baa1ada035e7` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh glaze-helped 3-of-5 key=triangle` | measured, 8 | `baa1ada035e7` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh glaze-helped 3-of-5 key=stock` | measured, 8 | `baa1ada035e7` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh glaze-helped 4-of-7` | measured, 8 | `baa1ada035e7` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh glaze-helped 5-of-9 key=stock` | measured, 8 | `baa1ada035e7` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh glaze-helped 5-of-9 key=triangle` | measured, 8 | `baa1ada035e7` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh glaze-helped 5-of-9` | measured, 8 | `baa1ada035e7` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh glaze-helped 5-of-9 block=5` | measured, 8 | `baa1ada035e7` |
| <a id="run-9"></a>9 | `taskset -c 0-7 bash code/bench.sh glaze-helped 6-of-11` | measured, 8 | `baa1ada035e7` |
| <a id="run-10"></a>10 | `taskset -c 0-15 bash code/bench.sh glaze-helped 7-of-13 form=online` | measured, 16 | `baa1ada035e7` |
| <a id="run-11"></a>11 | `taskset -c 0-7 bash code/bench.sh glaze-helped 7-of-13 key=stock runs=2` | measured, 8 | `baa1ada035e7` |
| <a id="run-12"></a>12 | `taskset -c 0-15 bash code/bench.sh glaze-helped 9-of-17 form=online` | measured, 16 | `baa1ada035e7` |
| <a id="run-13"></a>13 | `taskset -c 0-7 bash code/bench.sh glaze-helped 7-of-19` | measured, 8 | `baa1ada035e7` |
| <a id="run-14"></a>14 | `taskset -c 0-7 bash code/bench.sh glaze-helped 5-of-25` | measured, 8 | `baa1ada035e7` |
| <a id="run-15"></a>15 | `taskset -c 0-24 bash code/bench.sh glaze-helped 9-of-25` | measured, 25 | `baa1ada035e7` |

<a id="t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>

## t = 3, n = 5, f = 2, key = ramp, signers = 5, active = 3, approvers = 3, block = 3, pool = 1002, pools = 1, stock = 2, ahead = no

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>accept | 0.35 | 0.339 | 0.368 | mean | 4008 |
| <a id="attempts-used-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>attempts-used | 4.26 | 4.11 | 4.43 | mean | 941 |
| <a id="blocks-refused-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 941 |
| <a id="bytes-first-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>bytes-first | 58.6 kB | 58.6 kB | 58.6 kB | mean | 4 |
| <a id="bytes-keygen-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>bytes-keygen | 19.5 kB | 19.5 kB | 19.5 kB | mean | 4 |
| <a id="bytes-later-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>bytes-later | 9.63 kB | 9.39 kB | 9.95 kB | mean | 941 |
| <a id="bytes-later-mean-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>bytes-later-mean | 9.47 kB | 9.26 kB | 9.76 kB | mean | 941 |
| <a id="bytes-offline-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>bytes-offline | 4.76 kB | 4.63 kB | 4.91 kB | mean | 941 |
| <a id="bytes-online-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>bytes-online | 4.97 kB | 4.83 kB | 5.24 kB | mean | 941 |
| <a id="bytes-online-on-turn-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>bytes-online-on-turn | 7.76 kB | 7.63 kB | 8.11 kB | mean | 941 |
| <a id="bytes-pool-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>bytes-pool | 40 kB | 40 kB | 40 kB | mean | 4 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>coordinator-bytes-keygen | 354 kB | 354 kB | 354 kB | mean | 4 |
| <a id="coordinator-bytes-later-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>coordinator-bytes-later | 66.8 kB | 65.5 kB | 68.6 kB | mean | 941 |
| <a id="coordinator-bytes-offline-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>coordinator-bytes-offline | 1.87 kB | 1.81 kB | 1.95 kB | mean | 941 |
| <a id="coordinator-bytes-online-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>coordinator-bytes-online | 64.9 kB | 63.7 kB | 66.7 kB | mean | 941 |
| <a id="cpu-coordinator-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-coordinator | 1.15 ms | 1.14 ms | 1.16 ms | median | 941 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-coordinator-keygen | 221 µs | 187 µs | 261 µs | median | 4 |
| <a id="cpu-coordinator-offline-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-coordinator-offline | 76.2 µs | 75.1 µs | 76.8 µs | median | 941 |
| <a id="cpu-coordinator-online-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-coordinator-online | 1.07 ms | 1.07 ms | 1.08 ms | median | 941 |
| <a id="cpu-party-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-party | 18 ms | 17.8 ms | 18.2 ms | median | 941 |
| <a id="cpu-party-keygen-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-party-keygen | 24.5 ms | 24.3 ms | 24.8 ms | median | 4 |
| <a id="cpu-party-load-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-party-load | 5.59 ms | 5.57 ms | 5.68 ms | median | 4 |
| <a id="cpu-party-mean-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-party-mean | 17.9 ms | 17.7 ms | 18.1 ms | median | 941 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-party-mean-keygen | 23.7 ms | 23.5 ms | 23.9 ms | median | 4 |
| <a id="cpu-party-mean-offline-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-party-mean-offline | 6.26 ms | 6.18 ms | 6.34 ms | median | 941 |
| <a id="cpu-party-mean-online-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-party-mean-online | 11.6 ms | 11.6 ms | 11.7 ms | median | 941 |
| <a id="cpu-party-offline-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-party-offline | 6.33 ms | 6.24 ms | 6.42 ms | median | 941 |
| <a id="cpu-party-online-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-party-online | 11.7 ms | 11.7 ms | 11.9 ms | median | 941 |
| <a id="cpu-party-pool-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>cpu-party-pool | 213 ms | 213 ms | 214 ms | median | 4 |
| <a id="format-success-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>format-success | 0.978 | 0.962 | 0.987 | mean | 962 |
| <a id="in-bytes-keygen-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>in-bytes-keygen | 70.8 kB | 70.8 kB | 70.8 kB | mean | 4 |
| <a id="in-bytes-later-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>in-bytes-later | 13.4 kB | 13.1 kB | 13.8 kB | mean | 941 |
| <a id="in-bytes-later-mean-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>in-bytes-later-mean | 13.4 kB | 13.1 kB | 13.7 kB | mean | 941 |
| <a id="in-bytes-offline-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>in-bytes-offline | 375 B | 361 B | 390 B | mean | 941 |
| <a id="in-bytes-online-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>in-bytes-online | 13 kB | 12.8 kB | 13.4 kB | mean | 941 |
| <a id="in-bytes-pool-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>in-bytes-pool | 87.8 kB | 87.8 kB | 87.8 kB | mean | 4 |
| <a id="rounds-keygen-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 4 |
| <a id="rounds-online-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>rounds-online | 5.01 | 4.88 | 5.21 | mean | 941 |
| <a id="rounds-online-p90-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>rounds-online-p90 | 6 | 4 | 26 | p90 | 941 |
| <a id="rounds-pool-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>rounds-pool | 36 | 36 | 36 | mean | 4 |
| <a id="runs-keygen-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 4 |
| <a id="store-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>store | 52.7 kB | 52.7 kB | 52.7 kB | mean | 4 |
| <a id="store-pool-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>store-pool | 2.91 MB | 2.91 MB | 2.91 MB | mean | 4 |
| <a id="store-stock-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>store-stock | 94 kB | 94 kB | 94 kB | mean | 4 |
| <a id="verify-bytes-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>verify-bytes-first | 34.7 kB | 34.7 kB | 34.7 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>verify-time | 203 µs | 202 µs | 203 µs | median | 992 |
| <a id="verify-time-first-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>verify-time-first | 7.01 ms | 6.99 ms | 7.14 ms | median | 31 |
| <a id="wall-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>wall | 27 ms | 26.7 ms | 27.3 ms | median | 941 |
| <a id="wall-first-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>wall-first | 247 ms | 246 ms | 248 ms | median | 4 |
| <a id="wall-keygen-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>wall-keygen | 25.3 ms | 24.8 ms | 25.8 ms | median | 4 |
| <a id="wall-offline-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>wall-offline | 9.97 ms | 9.85 ms | 10.1 ms | median | 941 |
| <a id="wall-online-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>wall-online | 16.9 ms | 16.9 ms | 17.2 ms | median | 941 |
| <a id="wall-online-p90-t3-n5-f2-key-ramp-signers5-active3-approvers3-block3-pool1002-pools1-stock2-ahead-no"></a>wall-online-p90 | 18.3 ms | 15.1 ms | 83.7 ms | p90 | 941 |

<a id="t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>

## t = 3, n = 5, f = 2, key = triangle, signers = 5, active = 3, approvers = 3, block = 3, pool = 1002, pools = 6, stock = 2, ahead = no

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>accept | 0.366 | 0.361 | 0.371 | mean | 12024 |
| <a id="attempts-used-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>attempts-used | 4.12 | 4.12 | 4.12 | mean | 2919 |
| <a id="blocks-refused-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 2919 |
| <a id="bytes-first-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>bytes-first | 65 kB | 65 kB | 65 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>bytes-keygen | 19.5 kB | 19.5 kB | 19.5 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>bytes-later | 10.3 kB | 10.3 kB | 10.3 kB | mean | 2919 |
| <a id="bytes-later-mean-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>bytes-later-mean | 9.27 kB | 9.26 kB | 9.27 kB | mean | 2919 |
| <a id="bytes-offline-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>bytes-offline | 5.12 kB | 5.12 kB | 5.13 kB | mean | 2919 |
| <a id="bytes-online-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>bytes-online | 5.16 kB | 5.13 kB | 5.19 kB | mean | 2919 |
| <a id="bytes-online-on-turn-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>bytes-online-on-turn | 7.61 kB | 7.58 kB | 7.63 kB | mean | 2919 |
| <a id="bytes-pool-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>bytes-pool | 46.5 kB | 46.5 kB | 46.5 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>coordinator-bytes-keygen | 354 kB | 354 kB | 354 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>coordinator-bytes-later | 65.4 kB | 65.4 kB | 65.5 kB | mean | 2919 |
| <a id="coordinator-bytes-offline-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>coordinator-bytes-offline | 1.61 kB | 1.61 kB | 1.61 kB | mean | 2919 |
| <a id="coordinator-bytes-online-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>coordinator-bytes-online | 63.8 kB | 63.8 kB | 63.9 kB | mean | 2919 |
| <a id="cpu-coordinator-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-coordinator | 1.11 ms | 1.11 ms | 1.11 ms | median | 2919 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-coordinator-keygen | 219 µs | 192 µs | 246 µs | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-coordinator-offline | 72.7 µs | 72.7 µs | 72.7 µs | median | 2919 |
| <a id="cpu-coordinator-online-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-coordinator-online | 1.04 ms | 1.04 ms | 1.04 ms | median | 2919 |
| <a id="cpu-party-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-party | 18.3 ms | 18.3 ms | 18.3 ms | median | 2919 |
| <a id="cpu-party-keygen-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-party-keygen | 15.2 ms | 14.7 ms | 15.7 ms | median | 2 |
| <a id="cpu-party-load-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-party-load | 1.6 ms | 1.58 ms | 1.62 ms | median | 12 |
| <a id="cpu-party-mean-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-party-mean | 17.4 ms | 17.4 ms | 17.4 ms | median | 2919 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-party-mean-keygen | 14 ms | 13.7 ms | 14.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-party-mean-offline | 6.06 ms | 6.06 ms | 6.07 ms | median | 2919 |
| <a id="cpu-party-mean-online-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-party-mean-online | 11.3 ms | 11.3 ms | 11.3 ms | median | 2919 |
| <a id="cpu-party-offline-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-party-offline | 6.71 ms | 6.7 ms | 6.71 ms | median | 2919 |
| <a id="cpu-party-online-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-party-online | 11.6 ms | 11.5 ms | 11.6 ms | median | 2919 |
| <a id="cpu-party-pool-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>cpu-party-pool | 296 ms | 296 ms | 296 ms | median | 2 |
| <a id="format-success-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>format-success | 0.983 | 0.981 | 0.986 | mean | 2969 |
| <a id="in-bytes-keygen-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>in-bytes-keygen | 70.8 kB | 70.8 kB | 70.8 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>in-bytes-later | 13.4 kB | 13.4 kB | 13.4 kB | mean | 2919 |
| <a id="in-bytes-later-mean-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>in-bytes-later-mean | 13.1 kB | 13.1 kB | 13.1 kB | mean | 2919 |
| <a id="in-bytes-offline-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>in-bytes-offline | 331 B | 331 B | 331 B | mean | 2919 |
| <a id="in-bytes-online-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>in-bytes-online | 13.1 kB | 13.1 kB | 13.1 kB | mean | 2919 |
| <a id="in-bytes-pool-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>in-bytes-pool | 91.4 kB | 91.4 kB | 91.4 kB | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 2 |
| <a id="rounds-online-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>rounds-online | 4.88 | 4.88 | 4.88 | mean | 2919 |
| <a id="rounds-online-p90-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>rounds-online-p90 | 6 | 4 | 21 | p90 | 2919 |
| <a id="rounds-pool-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>rounds-pool | 36 | 36 | 36 | mean | 2 |
| <a id="runs-keygen-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="store-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>store | 52.8 kB | 52.8 kB | 52.8 kB | mean | 2 |
| <a id="store-pool-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>store-pool | 4.6 MB | 4.6 MB | 4.6 MB | mean | 2 |
| <a id="store-stock-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>store-stock | 94 kB | 94 kB | 94 kB | mean | 12 |
| <a id="verify-bytes-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>verify-bytes-first | 34.7 kB | 34.7 kB | 34.7 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>verify-time | 204 µs | 204 µs | 204 µs | median | 992 |
| <a id="verify-time-first-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>verify-time-first | 5.75 ms | 5.71 ms | 5.86 ms | median | 31 |
| <a id="wall-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>wall | 26.4 ms | 26.4 ms | 26.4 ms | median | 2919 |
| <a id="wall-first-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>wall-first | 329 ms | 329 ms | 329 ms | median | 2 |
| <a id="wall-keygen-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>wall-keygen | 16 ms | 15.4 ms | 16.6 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>wall-offline | 10 ms | 10 ms | 10 ms | median | 2919 |
| <a id="wall-online-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>wall-online | 16.4 ms | 16.4 ms | 16.4 ms | median | 2919 |
| <a id="wall-online-p90-t3-n5-f2-key-triangle-signers5-active3-approvers3-block3-pool1002-pools6-stock2-ahead-no"></a>wall-online-p90 | 17.1 ms | 14.8 ms | 62.4 ms | p90 | 2919 |

<a id="t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>

## t = 3, n = 5, f = 2, key = stock, signers = 5, active = 3, approvers = 3, block = 4, pool = 1000, pools = 6, stock = 2, ahead = no

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>accept | 0.269 | 0.268 | 0.269 | mean | 12000 |
| <a id="attempts-used-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>attempts-used | 5.74 | 5.73 | 5.75 | mean | 2092 |
| <a id="blocks-refused-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 2092 |
| <a id="bytes-first-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-first | 63.6 kB | 63.6 kB | 63.6 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-keygen | 16 kB | 16 kB | 16 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-later | 12.5 kB | 12.5 kB | 12.6 kB | mean | 2092 |
| <a id="bytes-later-mean-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-later-mean | 11.3 kB | 11.3 kB | 11.3 kB | mean | 2092 |
| <a id="bytes-offline-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-offline | 7.01 kB | 6.97 kB | 7.05 kB | mean | 2092 |
| <a id="bytes-online-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-online | 5.54 kB | 5.5 kB | 5.58 kB | mean | 2092 |
| <a id="bytes-online-on-turn-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-online-on-turn | 8.16 kB | 8.08 kB | 8.24 kB | mean | 2092 |
| <a id="bytes-pool-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-pool | 41.2 kB | 41.2 kB | 41.2 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>coordinator-bytes-keygen | 266 kB | 266 kB | 266 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>coordinator-bytes-later | 75.9 kB | 75.9 kB | 75.9 kB | mean | 2092 |
| <a id="coordinator-bytes-offline-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>coordinator-bytes-offline | 1.88 kB | 1.87 kB | 1.88 kB | mean | 2092 |
| <a id="coordinator-bytes-online-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>coordinator-bytes-online | 74 kB | 74 kB | 74.1 kB | mean | 2092 |
| <a id="cpu-coordinator-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-coordinator | 1.23 ms | 1.23 ms | 1.24 ms | median | 2092 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-coordinator-keygen | 185 µs | 176 µs | 195 µs | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-coordinator-offline | 95.2 µs | 94.8 µs | 95.6 µs | median | 2092 |
| <a id="cpu-coordinator-online-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-coordinator-online | 1.14 ms | 1.14 ms | 1.14 ms | median | 2092 |
| <a id="cpu-party-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party | 22 ms | 22 ms | 22 ms | median | 2092 |
| <a id="cpu-party-keygen-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-keygen | 8.83 ms | 8.74 ms | 8.93 ms | median | 2 |
| <a id="cpu-party-load-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-load | 1.22 ms | 1.21 ms | 1.23 ms | median | 12 |
| <a id="cpu-party-mean-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-mean | 20.7 ms | 20.7 ms | 20.7 ms | median | 2092 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-mean-keygen | 8.23 ms | 8.2 ms | 8.27 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-mean-offline | 8.3 ms | 8.27 ms | 8.32 ms | median | 2092 |
| <a id="cpu-party-mean-online-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-mean-online | 12.4 ms | 12.4 ms | 12.4 ms | median | 2092 |
| <a id="cpu-party-offline-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-offline | 9.23 ms | 9.2 ms | 9.25 ms | median | 2092 |
| <a id="cpu-party-online-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-online | 12.9 ms | 12.8 ms | 12.9 ms | median | 2092 |
| <a id="cpu-party-pool-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-pool | 290 ms | 290 ms | 291 ms | median | 2 |
| <a id="format-success-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>format-success | 0.963 | 0.961 | 0.966 | mean | 2172 |
| <a id="in-bytes-keygen-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>in-bytes-keygen | 53.2 kB | 53.2 kB | 53.2 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>in-bytes-later | 15.7 kB | 15.7 kB | 15.8 kB | mean | 2092 |
| <a id="in-bytes-later-mean-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>in-bytes-later-mean | 15.2 kB | 15.2 kB | 15.2 kB | mean | 2092 |
| <a id="in-bytes-offline-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>in-bytes-offline | 385 B | 384 B | 385 B | mean | 2092 |
| <a id="in-bytes-online-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>in-bytes-online | 15.4 kB | 15.4 kB | 15.4 kB | mean | 2092 |
| <a id="in-bytes-pool-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>in-bytes-pool | 75.3 kB | 75.3 kB | 75.3 kB | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 2 |
| <a id="rounds-online-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>rounds-online | 5.07 | 5.06 | 5.08 | mean | 2092 |
| <a id="rounds-online-p90-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>rounds-online-p90 | 8 | 4 | 23 | p90 | 2092 |
| <a id="rounds-pool-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>rounds-pool | 36 | 36 | 36 | mean | 2 |
| <a id="runs-keygen-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="store-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>store | 49.2 kB | 49.2 kB | 49.2 kB | mean | 2 |
| <a id="store-pool-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>store-pool | 3.5 MB | 3.5 MB | 3.5 MB | mean | 2 |
| <a id="store-stock-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>store-stock | 125 kB | 125 kB | 125 kB | mean | 12 |
| <a id="verify-bytes-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>verify-bytes-first | 31.1 kB | 31.1 kB | 31.1 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>verify-time | 203 µs | 203 µs | 203 µs | median | 992 |
| <a id="verify-time-first-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>verify-time-first | 3.16 ms | 3.12 ms | 3.17 ms | median | 62 |
| <a id="wall-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>wall | 31.9 ms | 31.9 ms | 31.9 ms | median | 2092 |
| <a id="wall-first-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>wall-first | 328 ms | 328 ms | 328 ms | median | 2 |
| <a id="wall-keygen-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>wall-keygen | 9.33 ms | 9.23 ms | 9.42 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>wall-offline | 13.7 ms | 13.6 ms | 13.7 ms | median | 2092 |
| <a id="wall-online-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>wall-online | 18.2 ms | 18.2 ms | 18.3 ms | median | 2092 |
| <a id="wall-online-p90-t3-n5-f2-key-stock-signers5-active3-approvers3-block4-pool1000-pools6-stock2-ahead-no"></a>wall-online-p90 | 29.9 ms | 15.5 ms | 90.5 ms | p90 | 2092 |

<a id="t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>

## t = 4, n = 7, f = 3, key = triangle, signers = 7, active = 4, approvers = 4, block = 4, pool = 1000, pools = 6, stock = 2, ahead = no

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>accept | 0.278 | 0.274 | 0.281 | mean | 12000 |
| <a id="attempts-used-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>attempts-used | 5.68 | 5.58 | 5.78 | mean | 2114 |
| <a id="blocks-refused-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 2114 |
| <a id="bytes-first-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-first | 65.3 kB | 65.3 kB | 65.3 kB | mean | 2 |
| <a id="bytes-keygen-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-keygen | 23.2 kB | 23.2 kB | 23.2 kB | mean | 2 |
| <a id="bytes-later-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-later | 12.5 kB | 12.3 kB | 12.6 kB | mean | 2114 |
| <a id="bytes-later-mean-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-later-mean | 10.7 kB | 10.6 kB | 10.9 kB | mean | 2114 |
| <a id="bytes-offline-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-offline | 6.87 kB | 6.82 kB | 6.91 kB | mean | 2114 |
| <a id="bytes-online-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-online | 5.63 kB | 5.54 kB | 5.72 kB | mean | 2114 |
| <a id="bytes-online-on-turn-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-online-on-turn | 8.25 kB | 8.11 kB | 8.39 kB | mean | 2114 |
| <a id="bytes-pool-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>bytes-pool | 42.8 kB | 42.8 kB | 42.8 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>coordinator-bytes-keygen | 700 kB | 700 kB | 700 kB | mean | 2 |
| <a id="coordinator-bytes-later-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>coordinator-bytes-later | 129 kB | 128 kB | 130 kB | mean | 2114 |
| <a id="coordinator-bytes-offline-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>coordinator-bytes-offline | 3.36 kB | 3.3 kB | 3.42 kB | mean | 2114 |
| <a id="coordinator-bytes-online-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>coordinator-bytes-online | 125 kB | 124 kB | 126 kB | mean | 2114 |
| <a id="cpu-coordinator-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-coordinator | 1.41 ms | 1.4 ms | 1.41 ms | median | 2114 |
| <a id="cpu-coordinator-keygen-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-coordinator-keygen | 436 µs | 419 µs | 453 µs | median | 2 |
| <a id="cpu-coordinator-offline-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-coordinator-offline | 121 µs | 121 µs | 122 µs | median | 2114 |
| <a id="cpu-coordinator-online-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-coordinator-online | 1.29 ms | 1.28 ms | 1.29 ms | median | 2114 |
| <a id="cpu-party-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party | 25.7 ms | 25.6 ms | 25.8 ms | median | 2114 |
| <a id="cpu-party-keygen-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-keygen | 16.1 ms | 15.7 ms | 16.5 ms | median | 2 |
| <a id="cpu-party-load-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-load | 1.62 ms | 1.61 ms | 1.64 ms | median | 12 |
| <a id="cpu-party-mean-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-mean | 24 ms | 23.9 ms | 24.1 ms | median | 2114 |
| <a id="cpu-party-mean-keygen-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-mean-keygen | 14.9 ms | 14.7 ms | 15.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-mean-offline | 8.43 ms | 8.39 ms | 8.47 ms | median | 2114 |
| <a id="cpu-party-mean-online-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-mean-online | 15.6 ms | 15.5 ms | 15.6 ms | median | 2114 |
| <a id="cpu-party-offline-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-offline | 9.71 ms | 9.67 ms | 9.74 ms | median | 2114 |
| <a id="cpu-party-online-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-online | 16.1 ms | 16 ms | 16.2 ms | median | 2114 |
| <a id="cpu-party-pool-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>cpu-party-pool | 411 ms | 410 ms | 413 ms | median | 2 |
| <a id="format-success-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>format-success | 0.969 | 0.967 | 0.971 | mean | 2181 |
| <a id="in-bytes-keygen-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>in-bytes-keygen | 100 kB | 100 kB | 100 kB | mean | 2 |
| <a id="in-bytes-later-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>in-bytes-later | 19.1 kB | 19 kB | 19.3 kB | mean | 2114 |
| <a id="in-bytes-later-mean-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>in-bytes-later-mean | 18.4 kB | 18.2 kB | 18.5 kB | mean | 2114 |
| <a id="in-bytes-offline-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>in-bytes-offline | 487 B | 479 B | 496 B | mean | 2114 |
| <a id="in-bytes-online-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>in-bytes-online | 18.7 kB | 18.5 kB | 18.8 kB | mean | 2114 |
| <a id="in-bytes-pool-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>in-bytes-pool | 94.1 kB | 94.1 kB | 94.1 kB | mean | 2 |
| <a id="rounds-keygen-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 2 |
| <a id="rounds-online-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>rounds-online | 5.04 | 4.97 | 5.11 | mean | 2114 |
| <a id="rounds-online-p90-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>rounds-online-p90 | 8 | 4 | 33 | p90 | 2114 |
| <a id="rounds-pool-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 2 |
| <a id="runs-keygen-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="store-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>store | 70.8 kB | 70.8 kB | 70.8 kB | mean | 2 |
| <a id="store-pool-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>store-pool | 3.54 MB | 3.54 MB | 3.54 MB | mean | 2 |
| <a id="store-stock-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>store-stock | 125 kB | 125 kB | 125 kB | mean | 12 |
| <a id="verify-bytes-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>verify-bytes-first | 43.9 kB | 43.9 kB | 43.9 kB | mean | 1 |
| <a id="verify-time-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>verify-time | 204 µs | 204 µs | 205 µs | median | 992 |
| <a id="verify-time-first-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>verify-time-first | 6.02 ms | 5.99 ms | 6.04 ms | median | 31 |
| <a id="wall-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>wall | 36.1 ms | 35.9 ms | 36.3 ms | median | 2114 |
| <a id="wall-first-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>wall-first | 459 ms | 456 ms | 462 ms | median | 2 |
| <a id="wall-keygen-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>wall-keygen | 17.9 ms | 17.1 ms | 18.7 ms | median | 2 |
| <a id="wall-offline-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>wall-offline | 14.2 ms | 14.1 ms | 14.3 ms | median | 2114 |
| <a id="wall-online-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>wall-online | 21.9 ms | 21.7 ms | 22 ms | median | 2114 |
| <a id="wall-online-p90-t4-n7-f3-key-triangle-signers7-active4-approvers4-block4-pool1000-pools6-stock2-ahead-no"></a>wall-online-p90 | 33.6 ms | 19 ms | 131 ms | p90 | 2114 |

<a id="t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>

## t = 5, n = 9, f = 4, key = stock, signers = 9, active = 5, approvers = 5, block = 12, pool = 1008, pools = 6, stock = 2, ahead = no

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>accept | 0.113 | 0.111 | 0.115 | mean | 12096 |
| <a id="attempts-used-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>attempts-used | 16.6 | 16.5 | 16.7 | mean | 729 |
| <a id="blocks-refused-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 729 |
| <a id="bytes-first-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>bytes-first | 87.4 kB | 87.4 kB | 87.4 kB | mean | 2 |
| <a id="bytes-keygen-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>bytes-keygen | 25 kB | 25 kB | 25 kB | mean | 2 |
| <a id="bytes-later-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>bytes-later | 27.2 kB | 27.1 kB | 27.3 kB | mean | 729 |
| <a id="bytes-later-mean-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>bytes-later-mean | 22.8 kB | 22.7 kB | 22.8 kB | mean | 729 |
| <a id="bytes-offline-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>bytes-offline | 20.2 kB | 19.9 kB | 20.5 kB | mean | 729 |
| <a id="bytes-online-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>bytes-online | 7.4 kB | 7.38 kB | 7.42 kB | mean | 729 |
| <a id="bytes-online-on-turn-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>bytes-online-on-turn | 10.6 kB | 10.4 kB | 10.7 kB | mean | 729 |
| <a id="bytes-pool-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>bytes-pool | 34 kB | 34 kB | 34 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>coordinator-bytes-keygen | 887 kB | 887 kB | 887 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>coordinator-bytes-later | 316 kB | 316 kB | 316 kB | mean | 729 |
| <a id="coordinator-bytes-offline-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>coordinator-bytes-offline | 8.36 kB | 8.3 kB | 8.42 kB | mean | 729 |
| <a id="coordinator-bytes-online-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>coordinator-bytes-online | 308 kB | 308 kB | 308 kB | mean | 729 |
| <a id="cpu-coordinator-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-coordinator | 2.78 ms | 2.78 ms | 2.78 ms | median | 729 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-coordinator-keygen | 552 µs | 506 µs | 599 µs | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-coordinator-offline | 418 µs | 417 µs | 419 µs | median | 729 |
| <a id="cpu-coordinator-online-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-coordinator-online | 2.36 ms | 2.36 ms | 2.36 ms | median | 729 |
| <a id="cpu-party-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-party | 55.3 ms | 55.3 ms | 55.4 ms | median | 729 |
| <a id="cpu-party-keygen-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-party-keygen | 11.9 ms | 11.9 ms | 11.9 ms | median | 2 |
| <a id="cpu-party-load-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-party-load | 1.41 ms | 1.39 ms | 1.44 ms | median | 12 |
| <a id="cpu-party-mean-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-party-mean | 49.5 ms | 49.5 ms | 49.6 ms | median | 729 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-party-mean-keygen | 10.9 ms | 10.9 ms | 10.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-party-mean-offline | 24.2 ms | 24.2 ms | 24.3 ms | median | 729 |
| <a id="cpu-party-mean-online-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-party-mean-online | 25.3 ms | 25.2 ms | 25.4 ms | median | 729 |
| <a id="cpu-party-offline-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-party-offline | 28.8 ms | 28.6 ms | 28.9 ms | median | 729 |
| <a id="cpu-party-online-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-party-online | 27.2 ms | 27.1 ms | 27.3 ms | median | 729 |
| <a id="cpu-party-pool-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>cpu-party-pool | 421 ms | 421 ms | 421 ms | median | 2 |
| <a id="format-success-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>format-success | 0.926 | 0.917 | 0.935 | mean | 787 |
| <a id="in-bytes-keygen-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>in-bytes-keygen | 98.7 kB | 98.7 kB | 98.7 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>in-bytes-later | 38.3 kB | 38.3 kB | 38.3 kB | mean | 729 |
| <a id="in-bytes-later-mean-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>in-bytes-later-mean | 35.1 kB | 35.1 kB | 35.1 kB | mean | 729 |
| <a id="in-bytes-offline-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>in-bytes-offline | 934 B | 928 B | 941 B | mean | 729 |
| <a id="in-bytes-online-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>in-bytes-online | 37.4 kB | 37.4 kB | 37.4 kB | mean | 729 |
| <a id="in-bytes-pool-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>in-bytes-pool | 59.9 kB | 59.9 kB | 59.9 kB | mean | 2 |
| <a id="rounds-keygen-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 2 |
| <a id="rounds-online-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>rounds-online | 5.05 | 5.04 | 5.05 | mean | 729 |
| <a id="rounds-online-p90-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>rounds-online-p90 | 8 | 4 | 27 | p90 | 729 |
| <a id="rounds-pool-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 2 |
| <a id="runs-keygen-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="store-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>store | 86.4 kB | 86.4 kB | 86.4 kB | mean | 2 |
| <a id="store-pool-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>store-pool | 1.68 MB | 1.68 MB | 1.68 MB | mean | 2 |
| <a id="store-stock-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>store-stock | 374 kB | 374 kB | 374 kB | mean | 12 |
| <a id="verify-bytes-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>verify-bytes-first | 49.7 kB | 49.7 kB | 49.7 kB | mean | 1 |
| <a id="verify-time-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>verify-time | 204 µs | 203 µs | 204 µs | median | 992 |
| <a id="verify-time-first-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>verify-time-first | 4.18 ms | 4.15 ms | 4.19 ms | median | 62 |
| <a id="wall-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>wall | 79 ms | 79 ms | 79 ms | median | 729 |
| <a id="wall-first-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>wall-first | 521 ms | 520 ms | 522 ms | median | 2 |
| <a id="wall-keygen-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>wall-keygen | 13 ms | 13 ms | 13.1 ms | median | 2 |
| <a id="wall-offline-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>wall-offline | 41.9 ms | 41.8 ms | 42.1 ms | median | 729 |
| <a id="wall-online-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>wall-online | 37.1 ms | 37 ms | 37.3 ms | median | 729 |
| <a id="wall-online-p90-t5-n9-f4-key-stock-signers9-active5-approvers5-block12-pool1008-pools6-stock2-ahead-no"></a>wall-online-p90 | 57.5 ms | 29 ms | 279 ms | p90 | 729 |

<a id="t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>

## t = 5, n = 9, f = 4, key = triangle, signers = 9, active = 5, approvers = 5, block = 6, pool = 1002, pools = 6, stock = 2, ahead = no

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>accept | 0.202 | 0.2 | 0.204 | mean | 12024 |
| <a id="attempts-used-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>attempts-used | 8.45 | 8.4 | 8.5 | mean | 1423 |
| <a id="blocks-refused-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 1423 |
| <a id="bytes-first-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>bytes-first | 69.3 kB | 69.3 kB | 69.3 kB | mean | 2 |
| <a id="bytes-keygen-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>bytes-keygen | 28.6 kB | 28.6 kB | 28.6 kB | mean | 2 |
| <a id="bytes-later-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>bytes-later | 16.3 kB | 16.2 kB | 16.4 kB | mean | 1423 |
| <a id="bytes-later-mean-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>bytes-later-mean | 13.6 kB | 13.6 kB | 13.7 kB | mean | 1423 |
| <a id="bytes-offline-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>bytes-offline | 10.4 kB | 10.3 kB | 10.4 kB | mean | 1423 |
| <a id="bytes-online-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>bytes-online | 6 kB | 5.84 kB | 6.15 kB | mean | 1423 |
| <a id="bytes-online-on-turn-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>bytes-online-on-turn | 8.73 kB | 8.55 kB | 8.92 kB | mean | 1423 |
| <a id="bytes-pool-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>bytes-pool | 39 kB | 39 kB | 39 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>coordinator-bytes-keygen | 1.17 MB | 1.17 MB | 1.17 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>coordinator-bytes-later | 228 kB | 227 kB | 228 kB | mean | 1423 |
| <a id="coordinator-bytes-offline-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>coordinator-bytes-offline | 6.06 kB | 6.02 kB | 6.1 kB | mean | 1423 |
| <a id="coordinator-bytes-online-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>coordinator-bytes-online | 222 kB | 221 kB | 222 kB | mean | 1423 |
| <a id="cpu-coordinator-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-coordinator | 1.88 ms | 1.88 ms | 1.88 ms | median | 1423 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-coordinator-keygen | 584 µs | 531 µs | 637 µs | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-coordinator-offline | 215 µs | 215 µs | 216 µs | median | 1423 |
| <a id="cpu-coordinator-online-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-coordinator-online | 1.66 ms | 1.66 ms | 1.66 ms | median | 1423 |
| <a id="cpu-party-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-party | 36.2 ms | 36.2 ms | 36.3 ms | median | 1423 |
| <a id="cpu-party-keygen-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-party-keygen | 16.6 ms | 16.6 ms | 16.7 ms | median | 2 |
| <a id="cpu-party-load-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-party-load | 1.75 ms | 1.72 ms | 1.79 ms | median | 12 |
| <a id="cpu-party-mean-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-party-mean | 33.2 ms | 33.2 ms | 33.3 ms | median | 1423 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-party-mean-keygen | 15.5 ms | 15.5 ms | 15.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-party-mean-offline | 12.5 ms | 12.5 ms | 12.5 ms | median | 1423 |
| <a id="cpu-party-mean-online-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-party-mean-online | 20.7 ms | 20.6 ms | 20.8 ms | median | 1423 |
| <a id="cpu-party-offline-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-party-offline | 14.8 ms | 14.8 ms | 14.8 ms | median | 1423 |
| <a id="cpu-party-online-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-party-online | 21.6 ms | 21.5 ms | 21.7 ms | median | 1423 |
| <a id="cpu-party-pool-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>cpu-party-pool | 451 ms | 449 ms | 452 ms | median | 2 |
| <a id="format-success-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>format-success | 0.961 | 0.961 | 0.962 | mean | 1480 |
| <a id="in-bytes-keygen-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>in-bytes-keygen | 130 kB | 130 kB | 130 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>in-bytes-later | 26.8 kB | 26.7 kB | 26.9 kB | mean | 1423 |
| <a id="in-bytes-later-mean-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>in-bytes-later-mean | 25.3 kB | 25.3 kB | 25.4 kB | mean | 1423 |
| <a id="in-bytes-offline-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>in-bytes-offline | 679 B | 674 B | 683 B | mean | 1423 |
| <a id="in-bytes-online-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>in-bytes-online | 26.1 kB | 26.1 kB | 26.2 kB | mean | 1423 |
| <a id="in-bytes-pool-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>in-bytes-pool | 86.2 kB | 86.2 kB | 86.2 kB | mean | 2 |
| <a id="rounds-keygen-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 2 |
| <a id="rounds-online-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>rounds-online | 5.01 | 4.98 | 5.04 | mean | 1423 |
| <a id="rounds-online-p90-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>rounds-online-p90 | 6 | 4 | 29 | p90 | 1423 |
| <a id="rounds-pool-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 2 |
| <a id="runs-keygen-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="store-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>store | 90 kB | 90 kB | 90 kB | mean | 2 |
| <a id="store-pool-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>store-pool | 2.58 MB | 2.58 MB | 2.58 MB | mean | 2 |
| <a id="store-stock-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>store-stock | 187 kB | 187 kB | 187 kB | mean | 12 |
| <a id="verify-bytes-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>verify-bytes-first | 53.2 kB | 53.2 kB | 53.2 kB | mean | 1 |
| <a id="verify-time-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>verify-time | 204 µs | 203 µs | 204 µs | median | 992 |
| <a id="verify-time-first-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>verify-time-first | 6.11 ms | 6.01 ms | 6.15 ms | median | 31 |
| <a id="wall-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>wall | 50.3 ms | 50.2 ms | 50.4 ms | median | 1423 |
| <a id="wall-first-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>wall-first | 512 ms | 511 ms | 513 ms | median | 2 |
| <a id="wall-keygen-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>wall-keygen | 17.9 ms | 17.8 ms | 18 ms | median | 2 |
| <a id="wall-offline-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>wall-offline | 21.7 ms | 21.6 ms | 21.7 ms | median | 1423 |
| <a id="wall-online-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>wall-online | 28.6 ms | 28.5 ms | 28.7 ms | median | 1423 |
| <a id="wall-online-p90-t5-n9-f4-key-triangle-signers9-active5-approvers5-block6-pool1002-pools6-stock2-ahead-no"></a>wall-online-p90 | 29.4 ms | 24.6 ms | 176 ms | p90 | 1423 |

<a id="t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>

## t = 5, n = 9, f = 4, key = ramp, signers = 9, active = 7, approvers = 5, block = 4, pool = 1000, pools = 1, stock = 2, ahead = no

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>accept | 0.252 | 0.239 | 0.263 | mean | 8000 |
| <a id="attempts-used-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>attempts-used | 5.95 | 5.59 | 6.25 | mean | 1344 |
| <a id="blocks-refused-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 1344 |
| <a id="bytes-first-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>bytes-first | 74.4 kB | 72.4 kB | 80.3 kB | mean | 8 |
| <a id="bytes-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>bytes-keygen | 31.5 kB | 28.6 kB | 52.4 kB | mean | 8 |
| <a id="bytes-later-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>bytes-later | 15.2 kB | 14.7 kB | 15.7 kB | mean | 1344 |
| <a id="bytes-later-mean-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>bytes-later-mean | 15 kB | 14.4 kB | 15.5 kB | mean | 1344 |
| <a id="bytes-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>bytes-offline | 8.44 kB | 8.15 kB | 8.86 kB | mean | 1344 |
| <a id="bytes-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>bytes-online | 6.9 kB | 6.51 kB | 7.56 kB | mean | 1344 |
| <a id="bytes-online-on-turn-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>bytes-online-on-turn | 8.51 kB | 8.03 kB | 9.34 kB | mean | 1344 |
| <a id="bytes-pool-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>bytes-pool | 49.9 kB | 49.9 kB | 49.9 kB | mean | 8 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>coordinator-bytes-keygen | 1.19 MB | 1.17 MB | 1.32 MB | mean | 8 |
| <a id="coordinator-bytes-later-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>coordinator-bytes-later | 282 kB | 275 kB | 289 kB | mean | 1344 |
| <a id="coordinator-bytes-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>coordinator-bytes-offline | 10.1 kB | 9.51 kB | 10.6 kB | mean | 1344 |
| <a id="coordinator-bytes-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>coordinator-bytes-online | 272 kB | 265 kB | 278 kB | mean | 1344 |
| <a id="cpu-coordinator-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-coordinator | 1.9 ms | 1.85 ms | 1.93 ms | median | 1344 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-coordinator-keygen | 595 µs | 574 µs | 647 µs | median | 8 |
| <a id="cpu-coordinator-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-coordinator-offline | 207 µs | 204 µs | 216 µs | median | 1344 |
| <a id="cpu-coordinator-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-coordinator-online | 1.69 ms | 1.65 ms | 1.72 ms | median | 1344 |
| <a id="cpu-party-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-party | 39.7 ms | 39 ms | 40.2 ms | median | 1344 |
| <a id="cpu-party-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-party-keygen | 61.8 ms | 61.3 ms | 63.2 ms | median | 8 |
| <a id="cpu-party-load-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-party-load | 16.5 ms | 16.3 ms | 16.6 ms | median | 8 |
| <a id="cpu-party-mean-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-party-mean | 39.5 ms | 38.8 ms | 40.1 ms | median | 1344 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-party-mean-keygen | 60.4 ms | 60 ms | 60.7 ms | median | 8 |
| <a id="cpu-party-mean-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-party-mean-offline | 11.8 ms | 11.7 ms | 12.3 ms | median | 1344 |
| <a id="cpu-party-mean-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-party-mean-online | 27.4 ms | 27.2 ms | 27.8 ms | median | 1344 |
| <a id="cpu-party-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-party-offline | 11.9 ms | 11.8 ms | 12.5 ms | median | 1344 |
| <a id="cpu-party-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-party-online | 27.6 ms | 27.3 ms | 28 ms | median | 1344 |
| <a id="cpu-party-pool-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>cpu-party-pool | 432 ms | 431 ms | 434 ms | median | 8 |
| <a id="format-success-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>format-success | 0.975 | 0.964 | 0.982 | mean | 1379 |
| <a id="in-bytes-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>in-bytes-keygen | 132 kB | 130 kB | 146 kB | mean | 8 |
| <a id="in-bytes-later-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>in-bytes-later | 31.4 kB | 30.6 kB | 32.2 kB | mean | 1344 |
| <a id="in-bytes-later-mean-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>in-bytes-later-mean | 31.3 kB | 30.6 kB | 32.1 kB | mean | 1344 |
| <a id="in-bytes-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>in-bytes-offline | 1.13 kB | 1.06 kB | 1.18 kB | mean | 1344 |
| <a id="in-bytes-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>in-bytes-online | 30.3 kB | 29.5 kB | 31 kB | mean | 1344 |
| <a id="in-bytes-pool-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>in-bytes-pool | 189 kB | 189 kB | 189 kB | mean | 8 |
| <a id="rounds-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>rounds-keygen | 5.38 | 5 | 8 | mean | 8 |
| <a id="rounds-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>rounds-online | 5.19 | 4.94 | 5.41 | mean | 1344 |
| <a id="rounds-online-p90-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>rounds-online-p90 | 9 | 4 | 23 | p90 | 1344 |
| <a id="rounds-pool-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 8 |
| <a id="runs-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>runs-keygen | 1.12 | 1 | 2 | mean | 8 |
| <a id="store-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>store | 89.9 kB | 89.9 kB | 89.9 kB | mean | 8 |
| <a id="store-pool-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>store-pool | 3.11 MB | 3.11 MB | 3.11 MB | mean | 8 |
| <a id="store-stock-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>store-stock | 125 kB | 125 kB | 125 kB | mean | 8 |
| <a id="verify-bytes-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>verify-bytes-first | 53.2 kB | 53.2 kB | 53.2 kB | mean | 1 |
| <a id="verify-time-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>verify-time | 202 µs | 202 µs | 203 µs | median | 992 |
| <a id="verify-time-first-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>verify-time-first | 8.89 ms | 8.78 ms | 8.91 ms | median | 31 |
| <a id="wall-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>wall | 48.5 ms | 47.5 ms | 49.2 ms | median | 1344 |
| <a id="wall-first-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>wall-first | 492 ms | 489 ms | 502 ms | median | 8 |
| <a id="wall-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>wall-keygen | 63.3 ms | 63.2 ms | 64.5 ms | median | 8 |
| <a id="wall-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>wall-offline | 14.8 ms | 14.7 ms | 15.5 ms | median | 1344 |
| <a id="wall-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>wall-online | 33.2 ms | 32.9 ms | 33.7 ms | median | 1344 |
| <a id="wall-online-p90-t5-n9-f4-key-ramp-signers9-active7-approvers5-block4-pool1000-pools1-stock2-ahead-no"></a>wall-online-p90 | 45.1 ms | 29.8 ms | 124 ms | p90 | 1344 |

<a id="t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>

## t = 5, n = 9, f = 4, key = ramp, signers = 9, active = 7, approvers = 5, block = 5, pool = 1000, pools = 1, stock = 2, ahead = no

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>accept | 0.24 | 0.224 | 0.254 | mean | 8000 |
| <a id="attempts-used-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>attempts-used | 6.9 | 6.67 | 7.19 | mean | 1159 |
| <a id="blocks-refused-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 1159 |
| <a id="bytes-first-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-first | 80.1 kB | 73.8 kB | 107 kB | mean | 8 |
| <a id="bytes-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-keygen | 31.5 kB | 28.6 kB | 52.4 kB | mean | 8 |
| <a id="bytes-later-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-later | 16.7 kB | 16.2 kB | 17.2 kB | mean | 1159 |
| <a id="bytes-later-mean-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-later-mean | 16.5 kB | 16 kB | 16.9 kB | mean | 1159 |
| <a id="bytes-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-offline | 10.1 kB | 9.85 kB | 10.3 kB | mean | 1159 |
| <a id="bytes-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-online | 6.79 kB | 6.34 kB | 7.26 kB | mean | 1159 |
| <a id="bytes-online-on-turn-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-online-on-turn | 8.3 kB | 7.79 kB | 8.9 kB | mean | 1159 |
| <a id="bytes-pool-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-pool | 47.4 kB | 47.4 kB | 47.4 kB | mean | 8 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>coordinator-bytes-keygen | 1.19 MB | 1.17 MB | 1.32 MB | mean | 8 |
| <a id="coordinator-bytes-later-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>coordinator-bytes-later | 298 kB | 291 kB | 304 kB | mean | 1159 |
| <a id="coordinator-bytes-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>coordinator-bytes-offline | 10.5 kB | 10.2 kB | 11 kB | mean | 1159 |
| <a id="coordinator-bytes-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>coordinator-bytes-online | 287 kB | 280 kB | 293 kB | mean | 1159 |
| <a id="cpu-coordinator-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-coordinator | 2.02 ms | 2 ms | 2.05 ms | median | 1159 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-coordinator-keygen | 389 µs | 379 µs | 560 µs | median | 8 |
| <a id="cpu-coordinator-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-coordinator-offline | 247 µs | 245 µs | 250 µs | median | 1159 |
| <a id="cpu-coordinator-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-coordinator-online | 1.78 ms | 1.76 ms | 1.8 ms | median | 1159 |
| <a id="cpu-party-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party | 41.9 ms | 41.5 ms | 42.3 ms | median | 1159 |
| <a id="cpu-party-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-keygen | 60.6 ms | 59.9 ms | 62.1 ms | median | 8 |
| <a id="cpu-party-load-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-load | 16.5 ms | 16.4 ms | 16.6 ms | median | 8 |
| <a id="cpu-party-mean-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-mean | 41.8 ms | 41.4 ms | 42.2 ms | median | 1159 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-mean-keygen | 59.7 ms | 59.3 ms | 60.8 ms | median | 8 |
| <a id="cpu-party-mean-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-mean-offline | 14.1 ms | 14 ms | 14.3 ms | median | 1159 |
| <a id="cpu-party-mean-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-mean-online | 27.7 ms | 27.3 ms | 28.2 ms | median | 1159 |
| <a id="cpu-party-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-offline | 14.4 ms | 14.3 ms | 14.5 ms | median | 1159 |
| <a id="cpu-party-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-online | 27.9 ms | 27.5 ms | 28.4 ms | median | 1159 |
| <a id="cpu-party-pool-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-pool | 417 ms | 416 ms | 419 ms | median | 8 |
| <a id="format-success-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>format-success | 0.976 | 0.955 | 0.993 | mean | 1187 |
| <a id="in-bytes-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>in-bytes-keygen | 132 kB | 130 kB | 146 kB | mean | 8 |
| <a id="in-bytes-later-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>in-bytes-later | 33.2 kB | 32.4 kB | 33.8 kB | mean | 1159 |
| <a id="in-bytes-later-mean-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>in-bytes-later-mean | 33.1 kB | 32.3 kB | 33.7 kB | mean | 1159 |
| <a id="in-bytes-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>in-bytes-offline | 1.17 kB | 1.13 kB | 1.22 kB | mean | 1159 |
| <a id="in-bytes-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>in-bytes-online | 32 kB | 31.3 kB | 32.6 kB | mean | 1159 |
| <a id="in-bytes-pool-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>in-bytes-pool | 169 kB | 169 kB | 169 kB | mean | 8 |
| <a id="rounds-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>rounds-keygen | 5.38 | 5 | 8 | mean | 8 |
| <a id="rounds-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>rounds-online | 4.91 | 4.74 | 5.09 | mean | 1159 |
| <a id="rounds-online-p90-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>rounds-online-p90 | 6 | 4 | 24 | p90 | 1159 |
| <a id="rounds-pool-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 8 |
| <a id="runs-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>runs-keygen | 1.12 | 1 | 2 | mean | 8 |
| <a id="store-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>store | 89.9 kB | 89.9 kB | 89.9 kB | mean | 8 |
| <a id="store-pool-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>store-pool | 2.66 MB | 2.66 MB | 2.66 MB | mean | 8 |
| <a id="store-stock-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>store-stock | 156 kB | 156 kB | 156 kB | mean | 8 |
| <a id="verify-bytes-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>verify-bytes-first | 53.2 kB | 53.2 kB | 53.2 kB | mean | 1 |
| <a id="verify-time-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>verify-time | 203 µs | 202 µs | 203 µs | median | 992 |
| <a id="verify-time-first-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>verify-time-first | 8.83 ms | 8.7 ms | 8.88 ms | median | 31 |
| <a id="wall-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>wall | 51.4 ms | 51 ms | 52 ms | median | 1159 |
| <a id="wall-first-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>wall-first | 479 ms | 478 ms | 505 ms | median | 8 |
| <a id="wall-keygen-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>wall-keygen | 61.7 ms | 60.9 ms | 63.5 ms | median | 8 |
| <a id="wall-offline-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>wall-offline | 17.8 ms | 17.6 ms | 17.9 ms | median | 1159 |
| <a id="wall-online-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>wall-online | 33.7 ms | 33.3 ms | 34.2 ms | median | 1159 |
| <a id="wall-online-p90-t5-n9-f4-key-ramp-signers9-active7-approvers5-block5-pool1000-pools1-stock2-ahead-no"></a>wall-online-p90 | 34.6 ms | 30.5 ms | 127 ms | p90 | 1159 |

<a id="t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>

## t = 6, n = 11, f = 5, key = ramp, signers = 11, active = 9, approvers = 6, block = 5, pool = 1000, pools = 1, stock = 2, ahead = no

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>accept | 0.204 | 0.189 | 0.216 | mean | 4000 |
| <a id="attempts-used-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>attempts-used | 7.63 | 7.19 | 8 | mean | 524 |
| <a id="blocks-refused-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 524 |
| <a id="bytes-first-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-first | 86.8 kB | 79.4 kB | 109 kB | mean | 4 |
| <a id="bytes-keygen-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-keygen | 37 kB | 37 kB | 37 kB | mean | 4 |
| <a id="bytes-later-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-later | 18.9 kB | 18.1 kB | 19.5 kB | mean | 524 |
| <a id="bytes-later-mean-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-later-mean | 18.7 kB | 18 kB | 19.3 kB | mean | 524 |
| <a id="bytes-offline-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-offline | 11.3 kB | 10.9 kB | 11.7 kB | mean | 524 |
| <a id="bytes-online-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-online | 7.87 kB | 7.2 kB | 8.46 kB | mean | 524 |
| <a id="bytes-online-on-turn-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-online-on-turn | 9.26 kB | 8.6 kB | 9.89 kB | mean | 524 |
| <a id="bytes-pool-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>bytes-pool | 52.9 kB | 52.9 kB | 52.9 kB | mean | 4 |
| <a id="coordinator-bytes-keygen-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>coordinator-bytes-keygen | 1.8 MB | 1.8 MB | 1.8 MB | mean | 4 |
| <a id="coordinator-bytes-later-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>coordinator-bytes-later | 471 kB | 463 kB | 481 kB | mean | 524 |
| <a id="coordinator-bytes-offline-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>coordinator-bytes-offline | 19.7 kB | 18.6 kB | 20.6 kB | mean | 524 |
| <a id="coordinator-bytes-online-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>coordinator-bytes-online | 452 kB | 444 kB | 461 kB | mean | 524 |
| <a id="cpu-coordinator-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-coordinator | 2.55 ms | 2.5 ms | 2.62 ms | median | 524 |
| <a id="cpu-coordinator-keygen-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-coordinator-keygen | 923 µs | 878 µs | 1.02 ms | median | 4 |
| <a id="cpu-coordinator-offline-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-coordinator-offline | 341 µs | 331 µs | 348 µs | median | 524 |
| <a id="cpu-coordinator-online-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-coordinator-online | 2.21 ms | 2.16 ms | 2.27 ms | median | 524 |
| <a id="cpu-party-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party | 60.5 ms | 59.6 ms | 61.5 ms | median | 524 |
| <a id="cpu-party-keygen-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-keygen | 90.2 ms | 89.2 ms | 91.3 ms | median | 4 |
| <a id="cpu-party-load-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-load | 24.7 ms | 24.5 ms | 25.2 ms | median | 4 |
| <a id="cpu-party-mean-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-mean | 60.3 ms | 59.4 ms | 61.3 ms | median | 524 |
| <a id="cpu-party-mean-keygen-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-mean-keygen | 88.7 ms | 87.8 ms | 90.1 ms | median | 4 |
| <a id="cpu-party-mean-offline-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-mean-offline | 17.8 ms | 17.2 ms | 18.2 ms | median | 524 |
| <a id="cpu-party-mean-online-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-mean-online | 42.6 ms | 42.2 ms | 43.1 ms | median | 524 |
| <a id="cpu-party-offline-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-offline | 17.9 ms | 17.4 ms | 18.5 ms | median | 524 |
| <a id="cpu-party-online-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-online | 42.8 ms | 42.4 ms | 43.4 ms | median | 524 |
| <a id="cpu-party-pool-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>cpu-party-pool | 649 ms | 644 ms | 655 ms | median | 4 |
| <a id="format-success-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>format-success | 0.967 | 0.959 | 0.978 | mean | 542 |
| <a id="in-bytes-keygen-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>in-bytes-keygen | 164 kB | 164 kB | 164 kB | mean | 4 |
| <a id="in-bytes-later-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>in-bytes-later | 42.9 kB | 42.2 kB | 43.9 kB | mean | 524 |
| <a id="in-bytes-later-mean-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>in-bytes-later-mean | 42.9 kB | 42.1 kB | 43.7 kB | mean | 524 |
| <a id="in-bytes-offline-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>in-bytes-offline | 1.79 kB | 1.69 kB | 1.88 kB | mean | 524 |
| <a id="in-bytes-online-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>in-bytes-online | 41.1 kB | 40.4 kB | 42 kB | mean | 524 |
| <a id="in-bytes-pool-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>in-bytes-pool | 234 kB | 234 kB | 234 kB | mean | 4 |
| <a id="rounds-keygen-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 4 |
| <a id="rounds-online-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>rounds-online | 5.3 | 5.07 | 5.51 | mean | 524 |
| <a id="rounds-online-p90-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>rounds-online-p90 | 9 | 4 | 33 | p90 | 524 |
| <a id="rounds-pool-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 4 |
| <a id="runs-keygen-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 4 |
| <a id="store-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>store | 113 kB | 113 kB | 113 kB | mean | 4 |
| <a id="store-pool-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>store-pool | 2.95 MB | 2.95 MB | 2.95 MB | mean | 4 |
| <a id="store-stock-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>store-stock | 156 kB | 156 kB | 156 kB | mean | 4 |
| <a id="verify-bytes-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>verify-bytes-first | 62.4 kB | 62.4 kB | 62.4 kB | mean | 1 |
| <a id="verify-time-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>verify-time | 203 µs | 203 µs | 204 µs | median | 992 |
| <a id="verify-time-first-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>verify-time-first | 9.36 ms | 9.33 ms | 9.4 ms | median | 31 |
| <a id="wall-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>wall | 71.4 ms | 70.3 ms | 72.6 ms | median | 524 |
| <a id="wall-first-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>wall-first | 745 ms | 729 ms | 763 ms | median | 4 |
| <a id="wall-keygen-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>wall-keygen | 91.5 ms | 90.7 ms | 92.8 ms | median | 4 |
| <a id="wall-offline-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>wall-offline | 21.5 ms | 20.7 ms | 22 ms | median | 524 |
| <a id="wall-online-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>wall-online | 49.9 ms | 49.5 ms | 50.6 ms | median | 524 |
| <a id="wall-online-p90-t6-n11-f5-key-ramp-signers11-active9-approvers6-block5-pool1000-pools1-stock2-ahead-no"></a>wall-online-p90 | 63.6 ms | 45.1 ms | 191 ms | p90 | 524 |

<a id="t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>

## t = 7, n = 13, f = 6, key = ramp, signers = 13, active = 13, approvers = 7, block = 5, pool = 1000, pools = 2, stock = 2, ahead = no

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>accept | 0.218 | 0.216 | 0.219 | mean | 4000 |
| <a id="attempts-used-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>attempts-used | 7.25 | 7.17 | 7.33 | mean | 552 |
| <a id="blocks-refused-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 552 |
| <a id="bytes-first-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>bytes-first | 78.8 kB | 78.8 kB | 78.8 kB | mean | 2 |
| <a id="bytes-keygen-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>bytes-keygen | 63.5 kB | 63.5 kB | 63.5 kB | mean | 2 |
| <a id="bytes-later-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>bytes-later | 21.9 kB | 21.7 kB | 22.2 kB | mean | 552 |
| <a id="bytes-later-mean-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>bytes-later-mean | 21.9 kB | 21.7 kB | 22.2 kB | mean | 552 |
| <a id="bytes-offline-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>bytes-offline | 13.1 kB | 13 kB | 13.2 kB | mean | 552 |
| <a id="bytes-online-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>bytes-online | 8.84 kB | 8.68 kB | 9 kB | mean | 552 |
| <a id="bytes-pool-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>bytes-pool | 52.2 kB | 52.2 kB | 52.2 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>coordinator-bytes-keygen | 2.75 MB | 2.75 MB | 2.75 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>coordinator-bytes-later | 760 kB | 751 kB | 770 kB | mean | 552 |
| <a id="coordinator-bytes-offline-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>coordinator-bytes-offline | 19.4 kB | 19.2 kB | 19.6 kB | mean | 552 |
| <a id="coordinator-bytes-online-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>coordinator-bytes-online | 741 kB | 732 kB | 750 kB | mean | 552 |
| <a id="cpu-coordinator-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-coordinator | 3.15 ms | 3.14 ms | 3.15 ms | median | 552 |
| <a id="cpu-coordinator-keygen-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-coordinator-keygen | 1.38 ms | 1.21 ms | 1.55 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-coordinator-offline | 451 µs | 446 µs | 457 µs | median | 552 |
| <a id="cpu-coordinator-online-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-coordinator-online | 2.69 ms | 2.69 ms | 2.7 ms | median | 552 |
| <a id="cpu-party-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-party | 119 ms | 118 ms | 119 ms | median | 552 |
| <a id="cpu-party-keygen-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-party-keygen | 22.9 ms | 22.9 ms | 22.9 ms | median | 2 |
| <a id="cpu-party-load-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-party-load | 3.59 ms | 3.53 ms | 3.65 ms | median | 4 |
| <a id="cpu-party-mean-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-party-mean | 118 ms | 118 ms | 118 ms | median | 552 |
| <a id="cpu-party-mean-keygen-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-party-mean-keygen | 22.3 ms | 22.3 ms | 22.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-party-mean-offline | 26.3 ms | 26.1 ms | 26.4 ms | median | 552 |
| <a id="cpu-party-mean-online-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-party-mean-online | 92 ms | 91.9 ms | 92 ms | median | 552 |
| <a id="cpu-party-offline-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-party-offline | 26.4 ms | 26.2 ms | 26.6 ms | median | 552 |
| <a id="cpu-party-online-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-party-online | 92.4 ms | 92.3 ms | 92.5 ms | median | 552 |
| <a id="cpu-party-pool-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>cpu-party-pool | 1.51 s | 1.49 s | 1.53 s | median | 2 |
| <a id="format-success-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>format-success | 0.967 | 0.955 | 0.979 | mean | 571 |
| <a id="in-bytes-keygen-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>in-bytes-keygen | 213 kB | 213 kB | 213 kB | mean | 2 |
| <a id="in-bytes-later-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>in-bytes-later | 58.5 kB | 57.8 kB | 59.2 kB | mean | 552 |
| <a id="in-bytes-later-mean-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>in-bytes-later-mean | 58.5 kB | 57.8 kB | 59.2 kB | mean | 552 |
| <a id="in-bytes-offline-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>in-bytes-offline | 1.49 kB | 1.47 kB | 1.51 kB | mean | 552 |
| <a id="in-bytes-online-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>in-bytes-online | 57 kB | 56.3 kB | 57.7 kB | mean | 552 |
| <a id="in-bytes-pool-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>in-bytes-pool | 205 kB | 205 kB | 205 kB | mean | 2 |
| <a id="rounds-keygen-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 2 |
| <a id="rounds-online-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>rounds-online | 5.1 | 5.04 | 5.17 | mean | 552 |
| <a id="rounds-online-p90-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>rounds-online-p90 | 9 | 4 | 15 | p90 | 552 |
| <a id="rounds-pool-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 2 |
| <a id="runs-keygen-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="store-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>store | 152 kB | 152 kB | 152 kB | mean | 2 |
| <a id="store-pool-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>store-pool | 3.11 MB | 3.11 MB | 3.11 MB | mean | 2 |
| <a id="store-stock-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>store-stock | 156 kB | 156 kB | 156 kB | mean | 4 |
| <a id="verify-bytes-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>verify-bytes-first | 71.7 kB | 71.7 kB | 71.7 kB | mean | 1 |
| <a id="verify-time-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>verify-time | 203 µs | 203 µs | 204 µs | median | 992 |
| <a id="verify-time-first-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>verify-time-first | 7.88 ms | 7.75 ms | 7.9 ms | median | 31 |
| <a id="wall-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>wall | 123 ms | 123 ms | 124 ms | median | 552 |
| <a id="wall-first-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>wall-first | 1.64 s | 1.62 s | 1.67 s | median | 2 |
| <a id="wall-keygen-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>wall-keygen | 24.9 ms | 24.7 ms | 25.2 ms | median | 2 |
| <a id="wall-offline-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>wall-offline | 27.2 ms | 27 ms | 27.5 ms | median | 552 |
| <a id="wall-online-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>wall-online | 96.2 ms | 95.8 ms | 96.7 ms | median | 552 |
| <a id="wall-online-p90-t7-n13-f6-key-ramp-signers13-active13-approvers7-block5-pool1000-pools2-stock2-ahead-no"></a>wall-online-p90 | 109 ms | 91.1 ms | 209 ms | p90 | 552 |

<a id="t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>

## t = 7, n = 13, f = 6, key = stock, signers = 13, active = 7, approvers = 7, block = 30, pool = 1020, pools = 6, stock = 2, ahead = no

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>accept | 0.052 | 0.0513 | 0.0526 | mean | 12240 |
| <a id="attempts-used-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>attempts-used | 42.5 | 42.2 | 42.8 | mean | 288 |
| <a id="blocks-refused-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 288 |
| <a id="bytes-first-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>bytes-first | 309 kB | 157 kB | 461 kB | mean | 2 |
| <a id="bytes-keygen-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>bytes-keygen | 60 kB | 60 kB | 60 kB | mean | 2 |
| <a id="bytes-later-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>bytes-later | 61.9 kB | 61.7 kB | 62.2 kB | mean | 288 |
| <a id="bytes-later-mean-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>bytes-later-mean | 50.2 kB | 50 kB | 50.5 kB | mean | 288 |
| <a id="bytes-offline-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>bytes-offline | 52.8 kB | 51.9 kB | 53.8 kB | mean | 288 |
| <a id="bytes-online-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>bytes-online | 10.8 kB | 10.2 kB | 11.4 kB | mean | 288 |
| <a id="bytes-online-on-turn-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>bytes-online-on-turn | 14.5 kB | 13.7 kB | 15.4 kB | mean | 288 |
| <a id="bytes-pool-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>bytes-pool | 34.4 kB | 34.4 kB | 34.4 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>coordinator-bytes-keygen | 2.16 MB | 2.16 MB | 2.16 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>coordinator-bytes-later | 943 kB | 942 kB | 945 kB | mean | 288 |
| <a id="coordinator-bytes-offline-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>coordinator-bytes-offline | 28.5 kB | 28.3 kB | 28.7 kB | mean | 288 |
| <a id="coordinator-bytes-online-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>coordinator-bytes-online | 915 kB | 914 kB | 916 kB | mean | 288 |
| <a id="cpu-coordinator-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-coordinator | 7.15 ms | 7.14 ms | 7.16 ms | median | 288 |
| <a id="cpu-coordinator-keygen-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-coordinator-keygen | 1.21 ms | 1.04 ms | 1.38 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-coordinator-offline | 1.42 ms | 1.41 ms | 1.42 ms | median | 288 |
| <a id="cpu-coordinator-online-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-coordinator-online | 5.73 ms | 5.73 ms | 5.74 ms | median | 288 |
| <a id="cpu-party-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-party | 155 ms | 155 ms | 156 ms | median | 288 |
| <a id="cpu-party-keygen-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-party-keygen | 17.2 ms | 17.1 ms | 17.3 ms | median | 2 |
| <a id="cpu-party-load-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-party-load | 3.31 ms | 3.28 ms | 3.56 ms | median | 12 |
| <a id="cpu-party-mean-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-party-mean | 137 ms | 137 ms | 137 ms | median | 288 |
| <a id="cpu-party-mean-keygen-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-party-mean-keygen | 16 ms | 16 ms | 16 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-party-mean-offline | 67.6 ms | 67.1 ms | 68.1 ms | median | 288 |
| <a id="cpu-party-mean-online-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-party-mean-online | 69.6 ms | 69.2 ms | 70 ms | median | 288 |
| <a id="cpu-party-offline-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-party-offline | 82.1 ms | 81.4 ms | 82.8 ms | median | 288 |
| <a id="cpu-party-online-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-party-online | 75.2 ms | 74.7 ms | 75.8 ms | median | 288 |
| <a id="cpu-party-pool-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>cpu-party-pool | 620 ms | 620 ms | 621 ms | median | 2 |
| <a id="format-success-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>format-success | 0.87 | 0.863 | 0.877 | mean | 331 |
| <a id="in-bytes-keygen-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>in-bytes-keygen | 167 kB | 167 kB | 167 kB | mean | 2 |
| <a id="in-bytes-later-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>in-bytes-later | 82.6 kB | 82.4 kB | 82.8 kB | mean | 288 |
| <a id="in-bytes-later-mean-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>in-bytes-later-mean | 72.6 kB | 72.4 kB | 72.7 kB | mean | 288 |
| <a id="in-bytes-offline-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>in-bytes-offline | 2.19 kB | 2.18 kB | 2.21 kB | mean | 288 |
| <a id="in-bytes-online-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>in-bytes-online | 80.5 kB | 80.3 kB | 80.6 kB | mean | 288 |
| <a id="in-bytes-pool-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>in-bytes-pool | 54.3 kB | 54.3 kB | 54.3 kB | mean | 2 |
| <a id="rounds-keygen-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 2 |
| <a id="rounds-online-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>rounds-online | 5.24 | 5.22 | 5.25 | mean | 288 |
| <a id="rounds-online-p90-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>rounds-online-p90 | 8 | 4 | 25 | p90 | 288 |
| <a id="rounds-pool-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 2 |
| <a id="runs-keygen-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="store-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>store | 149 kB | 149 kB | 149 kB | mean | 2 |
| <a id="store-pool-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>store-pool | 1.56 MB | 1.56 MB | 1.56 MB | mean | 2 |
| <a id="store-stock-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>store-stock | 934 kB | 934 kB | 934 kB | mean | 12 |
| <a id="verify-bytes-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>verify-bytes-first | 68.2 kB | 68.2 kB | 68.2 kB | mean | 1 |
| <a id="verify-time-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>verify-time | 203 µs | 203 µs | 204 µs | median | 992 |
| <a id="verify-time-first-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>verify-time-first | 5.31 ms | 5.29 ms | 5.33 ms | median | 31 |
| <a id="wall-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>wall | 221 ms | 221 ms | 221 ms | median | 288 |
| <a id="wall-first-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>wall-first | 1.14 s | 996 ms | 1.29 s | median | 2 |
| <a id="wall-keygen-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>wall-keygen | 19.8 ms | 19.7 ms | 19.8 ms | median | 2 |
| <a id="wall-offline-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>wall-offline | 121 ms | 120 ms | 122 ms | median | 288 |
| <a id="wall-online-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>wall-online | 100 ms | 99.1 ms | 101 ms | median | 288 |
| <a id="wall-online-p90-t7-n13-f6-key-stock-signers13-active7-approvers7-block30-pool1020-pools6-stock2-ahead-no"></a>wall-online-p90 | 153 ms | 74.3 ms | 664 ms | p90 | 288 |

<a id="t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>

## t = 9, n = 17, f = 8, key = ramp, signers = 17, active = 17, approvers = 9, block = 7, pool = 1001, pools = 1, stock = 2, ahead = no

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>accept | 0.161 | 0.153 | 0.17 | mean | 2002 |
| <a id="attempts-used-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>attempts-used | 10.1 | 9.91 | 10.3 | mean | 198 |
| <a id="blocks-refused-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 198 |
| <a id="bytes-first-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>bytes-first | 88.7 kB | 88.7 kB | 88.7 kB | mean | 2 |
| <a id="bytes-keygen-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>bytes-keygen | 424 kB | 424 kB | 424 kB | mean | 2 |
| <a id="bytes-later-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>bytes-later | 27.7 kB | 27.4 kB | 28 kB | mean | 198 |
| <a id="bytes-later-mean-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>bytes-later-mean | 27.7 kB | 27.4 kB | 28 kB | mean | 198 |
| <a id="bytes-offline-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>bytes-offline | 18.3 kB | 18.3 kB | 18.4 kB | mean | 198 |
| <a id="bytes-online-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>bytes-online | 9.35 kB | 9.12 kB | 9.59 kB | mean | 198 |
| <a id="bytes-pool-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>bytes-pool | 54.3 kB | 54.3 kB | 54.3 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>coordinator-bytes-keygen | 10.4 MB | 10.4 MB | 10.4 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>coordinator-bytes-later | 1.36 MB | 1.35 MB | 1.37 MB | mean | 198 |
| <a id="coordinator-bytes-offline-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>coordinator-bytes-offline | 35.9 kB | 35.2 kB | 36.6 kB | mean | 198 |
| <a id="coordinator-bytes-online-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>coordinator-bytes-online | 1.32 MB | 1.31 MB | 1.33 MB | mean | 198 |
| <a id="cpu-coordinator-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-coordinator | 4.62 ms | 4.59 ms | 4.64 ms | median | 198 |
| <a id="cpu-coordinator-keygen-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-coordinator-keygen | 11.4 ms | 11.3 ms | 11.4 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-coordinator-offline | 774 µs | 774 µs | 774 µs | median | 198 |
| <a id="cpu-coordinator-online-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-coordinator-online | 3.84 ms | 3.82 ms | 3.87 ms | median | 198 |
| <a id="cpu-party-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-party | 1.02 s | 1.01 s | 1.03 s | median | 198 |
| <a id="cpu-party-keygen-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-party-keygen | 64.5 ms | 64.1 ms | 64.8 ms | median | 2 |
| <a id="cpu-party-load-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-party-load | 31.8 ms | 31.6 ms | 32 ms | median | 2 |
| <a id="cpu-party-mean-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-party-mean | 1.01 s | 1 s | 1.02 s | median | 198 |
| <a id="cpu-party-mean-keygen-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-party-mean-keygen | 63.8 ms | 63.5 ms | 64.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-party-mean-offline | 146 ms | 145 ms | 147 ms | median | 198 |
| <a id="cpu-party-mean-online-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-party-mean-online | 863 ms | 856 ms | 870 ms | median | 198 |
| <a id="cpu-party-offline-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-party-offline | 153 ms | 152 ms | 155 ms | median | 198 |
| <a id="cpu-party-online-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-party-online | 874 ms | 866 ms | 881 ms | median | 198 |
| <a id="cpu-party-pool-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>cpu-party-pool | 12.5 s | 12.5 s | 12.5 s | median | 2 |
| <a id="format-success-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>format-success | 0.971 | 0.953 | 0.99 | mean | 204 |
| <a id="in-bytes-keygen-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>in-bytes-keygen | 612 kB | 612 kB | 612 kB | mean | 2 |
| <a id="in-bytes-later-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>in-bytes-later | 79.9 kB | 79.4 kB | 80.5 kB | mean | 198 |
| <a id="in-bytes-later-mean-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>in-bytes-later-mean | 79.9 kB | 79.4 kB | 80.5 kB | mean | 198 |
| <a id="in-bytes-offline-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>in-bytes-offline | 2.11 kB | 2.07 kB | 2.15 kB | mean | 198 |
| <a id="in-bytes-online-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>in-bytes-online | 77.8 kB | 77.2 kB | 78.4 kB | mean | 198 |
| <a id="in-bytes-pool-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>in-bytes-pool | 209 kB | 209 kB | 209 kB | mean | 2 |
| <a id="rounds-keygen-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 2 |
| <a id="rounds-online-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>rounds-online | 5.08 | 5.03 | 5.12 | mean | 198 |
| <a id="rounds-online-p90-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>rounds-online-p90 | 6 | 4 | 15 | p90 | 198 |
| <a id="rounds-pool-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 2 |
| <a id="runs-keygen-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="store-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>store | 570 kB | 570 kB | 570 kB | mean | 2 |
| <a id="store-pool-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>store-pool | 2.4 MB | 2.4 MB | 2.4 MB | mean | 2 |
| <a id="store-stock-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>store-stock | 218 kB | 218 kB | 218 kB | mean | 2 |
| <a id="verify-bytes-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>verify-bytes-first | 90.2 kB | 90.2 kB | 90.2 kB | mean | 1 |
| <a id="verify-time-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>verify-time | 203 µs | 203 µs | 203 µs | median | 992 |
| <a id="verify-time-first-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>verify-time-first | 8.05 ms | 8.02 ms | 8.09 ms | median | 31 |
| <a id="wall-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>wall | 1.04 s | 1.03 s | 1.04 s | median | 198 |
| <a id="wall-first-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>wall-first | 13.5 s | 13.5 s | 13.5 s | median | 2 |
| <a id="wall-keygen-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>wall-keygen | 77.2 ms | 76.9 ms | 77.4 ms | median | 2 |
| <a id="wall-offline-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>wall-offline | 155 ms | 154 ms | 157 ms | median | 198 |
| <a id="wall-online-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>wall-online | 882 ms | 875 ms | 890 ms | median | 198 |
| <a id="wall-online-p90-t9-n17-f8-key-ramp-signers17-active17-approvers9-block7-pool1001-pools1-stock2-ahead-no"></a>wall-online-p90 | 876 ms | 853 ms | 1.76 s | p90 | 198 |

<a id="t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>

## t = 7, n = 19, f = 6, key = teams, signers = 13, active = 9, approvers = 7, block = 5, pool = 1000, pools = 16, stock = 2, ahead = no

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>accept | 0.213 | 0.213 | 0.213 | mean | 16000 |
| <a id="attempts-used-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>attempts-used | 7.51 | 7.51 | 7.51 | mean | 2130 |
| <a id="blocks-refused-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 2130 |
| <a id="bytes-first-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>bytes-first | 73.4 kB | 73.4 kB | 73.4 kB | mean | 1 |
| <a id="bytes-keygen-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>bytes-keygen | 612 kB | 612 kB | 612 kB | mean | 1 |
| <a id="bytes-later-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>bytes-later | 11.4 kB | 11.4 kB | 11.4 kB | mean | 2130 |
| <a id="bytes-later-mean-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>bytes-later-mean | 10.8 kB | 10.8 kB | 10.8 kB | mean | 2130 |
| <a id="bytes-offline-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>bytes-offline | 6.74 kB | 6.74 kB | 6.74 kB | mean | 2130 |
| <a id="bytes-online-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>bytes-online | 4.79 kB | 4.79 kB | 4.79 kB | mean | 2130 |
| <a id="bytes-online-on-turn-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>bytes-online-on-turn | 9.18 kB | 9.18 kB | 9.18 kB | mean | 2130 |
| <a id="bytes-pool-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>bytes-pool | 46.7 kB | 46.7 kB | 46.7 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>coordinator-bytes-keygen | 14.9 MB | 14.9 MB | 14.9 MB | mean | 1 |
| <a id="coordinator-bytes-later-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>coordinator-bytes-later | 534 kB | 534 kB | 534 kB | mean | 2130 |
| <a id="coordinator-bytes-offline-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>coordinator-bytes-offline | 14.5 kB | 14.5 kB | 14.5 kB | mean | 2130 |
| <a id="coordinator-bytes-online-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>coordinator-bytes-online | 519 kB | 519 kB | 519 kB | mean | 2130 |
| <a id="cpu-coordinator-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-coordinator | 2.62 ms | 2.62 ms | 2.62 ms | median | 2130 |
| <a id="cpu-coordinator-keygen-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-coordinator-keygen | 20 ms | 20 ms | 20 ms | median | 1 |
| <a id="cpu-coordinator-offline-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-coordinator-offline | 322 µs | 322 µs | 322 µs | median | 2130 |
| <a id="cpu-coordinator-online-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-coordinator-online | 2.3 ms | 2.3 ms | 2.3 ms | median | 2130 |
| <a id="cpu-party-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-party | 58.3 ms | 58.3 ms | 58.3 ms | median | 2130 |
| <a id="cpu-party-keygen-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-party-keygen | 74.8 ms | 74.8 ms | 74.8 ms | median | 1 |
| <a id="cpu-party-load-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-party-load | 4.24 ms | 4.16 ms | 4.35 ms | median | 16 |
| <a id="cpu-party-mean-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-party-mean | 56.8 ms | 56.8 ms | 56.8 ms | median | 2130 |
| <a id="cpu-party-mean-keygen-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-party-mean-keygen | 73 ms | 73 ms | 73 ms | median | 1 |
| <a id="cpu-party-mean-offline-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-party-mean-offline | 13 ms | 13 ms | 13 ms | median | 2130 |
| <a id="cpu-party-mean-online-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-party-mean-online | 43.9 ms | 43.9 ms | 43.9 ms | median | 2130 |
| <a id="cpu-party-offline-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-party-offline | 13.7 ms | 13.7 ms | 13.7 ms | median | 2130 |
| <a id="cpu-party-online-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-party-online | 44.6 ms | 44.6 ms | 44.6 ms | median | 2130 |
| <a id="cpu-party-pool-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>cpu-party-pool | 1.46 s | 1.46 s | 1.46 s | median | 1 |
| <a id="format-success-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>format-success | 0.96 | 0.96 | 0.96 | mean | 2218 |
| <a id="in-bytes-keygen-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>in-bytes-keygen | 800 kB | 800 kB | 800 kB | mean | 1 |
| <a id="in-bytes-later-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>in-bytes-later | 28.6 kB | 28.6 kB | 28.6 kB | mean | 2130 |
| <a id="in-bytes-later-mean-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>in-bytes-later-mean | 28.1 kB | 28.1 kB | 28.1 kB | mean | 2130 |
| <a id="in-bytes-offline-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>in-bytes-offline | 785 B | 785 B | 785 B | mean | 2130 |
| <a id="in-bytes-online-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>in-bytes-online | 27.8 kB | 27.8 kB | 27.8 kB | mean | 2130 |
| <a id="in-bytes-pool-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>in-bytes-pool | 158 kB | 158 kB | 158 kB | mean | 1 |
| <a id="rounds-keygen-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="rounds-online-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>rounds-online | 5.25 | 5.25 | 5.25 | mean | 2130 |
| <a id="rounds-online-p90-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>rounds-online-p90 | 9 | 4 | 21 | p90 | 2130 |
| <a id="rounds-pool-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 1 |
| <a id="runs-keygen-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>store | 770 kB | 770 kB | 770 kB | mean | 1 |
| <a id="store-pool-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>store-pool | 3.09 MB | 3.09 MB | 3.09 MB | mean | 1 |
| <a id="store-stock-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>store-stock | 156 kB | 156 kB | 156 kB | mean | 16 |
| <a id="verify-bytes-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>verify-bytes-first | 99.4 kB | 99.4 kB | 99.4 kB | mean | 1 |
| <a id="verify-time-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>verify-time | 203 µs | 203 µs | 203 µs | median | 992 |
| <a id="verify-time-first-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>verify-time-first | 8.2 ms | 8.17 ms | 8.26 ms | median | 31 |
| <a id="wall-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>wall | 106 ms | 106 ms | 106 ms | median | 2130 |
| <a id="wall-first-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>wall-first | 1.57 s | 1.57 s | 1.57 s | median | 1 |
| <a id="wall-keygen-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>wall-keygen | 95.4 ms | 95.4 ms | 95.4 ms | median | 1 |
| <a id="wall-offline-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>wall-offline | 28.3 ms | 28.3 ms | 28.3 ms | median | 2130 |
| <a id="wall-online-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>wall-online | 77.6 ms | 77.6 ms | 77.6 ms | median | 2130 |
| <a id="wall-online-p90-t7-n19-f6-key-teams-signers13-active9-approvers7-block5-pool1000-pools16-stock2-ahead-no"></a>wall-online-p90 | 92.8 ms | 69.4 ms | 266 ms | p90 | 2130 |

<a id="t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>

## t = 5, n = 25, f = 4, key = teams, signers = 9, active = 6, approvers = 5, block = 4, pool = 1000, pools = 36, stock = 2, ahead = no

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>accept | 0.285 | 0.285 | 0.285 | mean | 36000 |
| <a id="attempts-used-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>attempts-used | 5.55 | 5.55 | 5.55 | mean | 6481 |
| <a id="blocks-refused-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 6481 |
| <a id="bytes-first-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>bytes-first | 68.2 kB | 68.2 kB | 68.2 kB | mean | 1 |
| <a id="bytes-keygen-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>bytes-keygen | 404 kB | 404 kB | 404 kB | mean | 1 |
| <a id="bytes-later-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>bytes-later | 4.66 kB | 4.66 kB | 4.66 kB | mean | 6481 |
| <a id="bytes-later-mean-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>bytes-later-mean | 4.47 kB | 4.47 kB | 4.47 kB | mean | 6481 |
| <a id="bytes-offline-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>bytes-offline | 2.58 kB | 2.58 kB | 2.58 kB | mean | 6481 |
| <a id="bytes-online-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>bytes-online | 2.1 kB | 2.1 kB | 2.1 kB | mean | 6481 |
| <a id="bytes-online-on-turn-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>bytes-online-on-turn | 8.1 kB | 8.1 kB | 8.1 kB | mean | 6481 |
| <a id="bytes-pool-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>bytes-pool | 45.7 kB | 45.7 kB | 45.7 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>coordinator-bytes-keygen | 15.8 MB | 15.8 MB | 15.8 MB | mean | 1 |
| <a id="coordinator-bytes-later-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>coordinator-bytes-later | 234 kB | 234 kB | 234 kB | mean | 6481 |
| <a id="coordinator-bytes-offline-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>coordinator-bytes-offline | 6 kB | 6 kB | 6 kB | mean | 6481 |
| <a id="coordinator-bytes-online-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>coordinator-bytes-online | 228 kB | 228 kB | 228 kB | mean | 6481 |
| <a id="cpu-coordinator-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-coordinator | 1.74 ms | 1.74 ms | 1.74 ms | median | 6481 |
| <a id="cpu-coordinator-keygen-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-coordinator-keygen | 16.2 ms | 16.2 ms | 16.2 ms | median | 1 |
| <a id="cpu-coordinator-offline-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-coordinator-offline | 175 µs | 175 µs | 175 µs | median | 6481 |
| <a id="cpu-coordinator-online-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-coordinator-online | 1.56 ms | 1.56 ms | 1.56 ms | median | 6481 |
| <a id="cpu-party-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-party | 12.2 ms | 12.2 ms | 12.2 ms | median | 6481 |
| <a id="cpu-party-keygen-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-party-keygen | 52.9 ms | 52.9 ms | 52.9 ms | median | 1 |
| <a id="cpu-party-load-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-party-load | 1.71 ms | 1.7 ms | 1.74 ms | median | 36 |
| <a id="cpu-party-mean-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-party-mean | 11.9 ms | 11.9 ms | 11.9 ms | median | 6481 |
| <a id="cpu-party-mean-keygen-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-party-mean-keygen | 51.7 ms | 51.7 ms | 51.7 ms | median | 1 |
| <a id="cpu-party-mean-offline-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-party-mean-offline | 3.56 ms | 3.56 ms | 3.56 ms | median | 6481 |
| <a id="cpu-party-mean-online-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-party-mean-online | 8.36 ms | 8.36 ms | 8.36 ms | median | 6481 |
| <a id="cpu-party-offline-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-party-offline | 3.74 ms | 3.74 ms | 3.74 ms | median | 6481 |
| <a id="cpu-party-online-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-party-online | 8.52 ms | 8.52 ms | 8.52 ms | median | 6481 |
| <a id="cpu-party-pool-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>cpu-party-pool | 486 ms | 486 ms | 486 ms | median | 1 |
| <a id="format-success-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>format-success | 0.972 | 0.972 | 0.972 | mean | 6666 |
| <a id="in-bytes-keygen-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>in-bytes-keygen | 656 kB | 656 kB | 656 kB | mean | 1 |
| <a id="in-bytes-later-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>in-bytes-later | 9.54 kB | 9.54 kB | 9.54 kB | mean | 6481 |
| <a id="in-bytes-later-mean-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>in-bytes-later-mean | 9.37 kB | 9.37 kB | 9.37 kB | mean | 6481 |
| <a id="in-bytes-offline-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>in-bytes-offline | 245 B | 245 B | 245 B | mean | 6481 |
| <a id="in-bytes-online-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>in-bytes-online | 9.3 kB | 9.3 kB | 9.3 kB | mean | 6481 |
| <a id="in-bytes-pool-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>in-bytes-pool | 131 kB | 131 kB | 131 kB | mean | 1 |
| <a id="rounds-keygen-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="rounds-online-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>rounds-online | 4.94 | 4.94 | 4.94 | mean | 6481 |
| <a id="rounds-online-p90-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>rounds-online-p90 | 6 | 4 | 30 | p90 | 6481 |
| <a id="rounds-pool-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 1 |
| <a id="runs-keygen-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>store | 568 kB | 568 kB | 568 kB | mean | 1 |
| <a id="store-pool-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>store-pool | 3.58 MB | 3.58 MB | 3.58 MB | mean | 1 |
| <a id="store-stock-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>store-stock | 125 kB | 125 kB | 125 kB | mean | 36 |
| <a id="verify-bytes-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>verify-bytes-first | 127 kB | 127 kB | 127 kB | mean | 1 |
| <a id="verify-time-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>verify-time | 204 µs | 203 µs | 204 µs | median | 992 |
| <a id="verify-time-first-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>verify-time-first | 9.37 ms | 9.28 ms | 9.4 ms | median | 31 |
| <a id="wall-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>wall | 44.2 ms | 44.2 ms | 44.2 ms | median | 6481 |
| <a id="wall-first-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>wall-first | 547 ms | 547 ms | 547 ms | median | 1 |
| <a id="wall-keygen-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>wall-keygen | 71.2 ms | 71.2 ms | 71.2 ms | median | 1 |
| <a id="wall-offline-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>wall-offline | 14.7 ms | 14.7 ms | 14.7 ms | median | 6481 |
| <a id="wall-online-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>wall-online | 29.5 ms | 29.5 ms | 29.5 ms | median | 6481 |
| <a id="wall-online-p90-t5-n25-f4-key-teams-signers9-active6-approvers5-block4-pool1000-pools36-stock2-ahead-no"></a>wall-online-p90 | 32.8 ms | 26.6 ms | 138 ms | p90 | 6481 |

<a id="t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>

## t = 9, n = 25, f = 8, key = teams, signers = 17, active = 12, approvers = 9, block = 7, pool = 1001, pools = 10, stock = 2, ahead = no

[Run 15](#run-15)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>accept | 0.162 | 0.162 | 0.162 | mean | 10010 |
| <a id="attempts-used-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>attempts-used | 10 | 10 | 10 | mean | 998 |
| <a id="blocks-refused-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 998 |
| <a id="bytes-first-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>bytes-first | 82.1 kB | 82.1 kB | 82.1 kB | mean | 1 |
| <a id="bytes-keygen-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>bytes-keygen | 21.6 MB | 21.6 MB | 21.6 MB | mean | 1 |
| <a id="bytes-later-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>bytes-later | 14.1 kB | 14.1 kB | 14.1 kB | mean | 998 |
| <a id="bytes-later-mean-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>bytes-later-mean | 13.5 kB | 13.5 kB | 13.5 kB | mean | 998 |
| <a id="bytes-offline-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>bytes-offline | 9.19 kB | 9.19 kB | 9.19 kB | mean | 998 |
| <a id="bytes-online-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>bytes-online | 4.94 kB | 4.94 kB | 4.94 kB | mean | 998 |
| <a id="bytes-online-on-turn-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>bytes-online-on-turn | 9.45 kB | 9.45 kB | 9.45 kB | mean | 998 |
| <a id="bytes-pool-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>bytes-pool | 47.7 kB | 47.7 kB | 47.7 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>coordinator-bytes-keygen | 532 MB | 532 MB | 532 MB | mean | 1 |
| <a id="coordinator-bytes-later-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>coordinator-bytes-later | 962 kB | 962 kB | 962 kB | mean | 998 |
| <a id="coordinator-bytes-offline-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>coordinator-bytes-offline | 26.2 kB | 26.2 kB | 26.2 kB | mean | 998 |
| <a id="coordinator-bytes-online-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>coordinator-bytes-online | 936 kB | 936 kB | 936 kB | mean | 998 |
| <a id="cpu-coordinator-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-coordinator | 3.68 ms | 3.68 ms | 3.68 ms | median | 998 |
| <a id="cpu-coordinator-keygen-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-coordinator-keygen | 1.43 s | 1.43 s | 1.43 s | median | 1 |
| <a id="cpu-coordinator-offline-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-coordinator-offline | 548 µs | 548 µs | 548 µs | median | 998 |
| <a id="cpu-coordinator-online-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-coordinator-online | 3.14 ms | 3.14 ms | 3.14 ms | median | 998 |
| <a id="cpu-party-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-party | 517 ms | 517 ms | 517 ms | median | 998 |
| <a id="cpu-party-keygen-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-party-keygen | 2.75 s | 2.75 s | 2.75 s | median | 1 |
| <a id="cpu-party-load-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-party-load | 67.5 ms | 65.2 ms | 68.8 ms | median | 10 |
| <a id="cpu-party-mean-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-party-mean | 495 ms | 495 ms | 495 ms | median | 998 |
| <a id="cpu-party-mean-keygen-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-party-mean-keygen | 2.72 s | 2.72 s | 2.72 s | median | 1 |
| <a id="cpu-party-mean-offline-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-party-mean-offline | 72 ms | 72 ms | 72 ms | median | 998 |
| <a id="cpu-party-mean-online-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-party-mean-online | 423 ms | 423 ms | 423 ms | median | 998 |
| <a id="cpu-party-offline-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-party-offline | 78.3 ms | 78.3 ms | 78.3 ms | median | 998 |
| <a id="cpu-party-online-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-party-online | 441 ms | 441 ms | 441 ms | median | 998 |
| <a id="cpu-party-pool-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>cpu-party-pool | 12.5 s | 12.5 s | 12.5 s | median | 1 |
| <a id="format-success-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>format-success | 0.961 | 0.961 | 0.961 | mean | 1039 |
| <a id="in-bytes-keygen-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>in-bytes-keygen | 21.3 MB | 21.3 MB | 21.3 MB | mean | 1 |
| <a id="in-bytes-later-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>in-bytes-later | 39.9 kB | 39.9 kB | 39.9 kB | mean | 998 |
| <a id="in-bytes-later-mean-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>in-bytes-later-mean | 38.5 kB | 38.5 kB | 38.5 kB | mean | 998 |
| <a id="in-bytes-offline-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>in-bytes-offline | 1.08 kB | 1.08 kB | 1.08 kB | mean | 998 |
| <a id="in-bytes-online-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>in-bytes-online | 38.8 kB | 38.8 kB | 38.8 kB | mean | 998 |
| <a id="in-bytes-pool-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>in-bytes-pool | 161 kB | 161 kB | 161 kB | mean | 1 |
| <a id="rounds-keygen-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="rounds-online-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>rounds-online | 5.08 | 5.08 | 5.08 | mean | 998 |
| <a id="rounds-online-p90-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>rounds-online-p90 | 8 | 4 | 20 | p90 | 998 |
| <a id="rounds-pool-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 1 |
| <a id="runs-keygen-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>store | 23.8 MB | 23.8 MB | 23.8 MB | mean | 1 |
| <a id="store-pool-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>store-pool | 2.38 MB | 2.38 MB | 2.38 MB | mean | 1 |
| <a id="store-stock-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>store-stock | 218 kB | 218 kB | 218 kB | mean | 10 |
| <a id="verify-bytes-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>verify-bytes-first | 127 kB | 127 kB | 127 kB | mean | 1 |
| <a id="verify-time-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>verify-time | 203 µs | 203 µs | 203 µs | median | 992 |
| <a id="verify-time-first-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>verify-time-first | 9.36 ms | 9.34 ms | 9.38 ms | median | 31 |
| <a id="wall-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>wall | 837 ms | 837 ms | 837 ms | median | 998 |
| <a id="wall-first-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>wall-first | 13.3 s | 13.3 s | 13.3 s | median | 1 |
| <a id="wall-keygen-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>wall-keygen | 4.21 s | 4.21 s | 4.21 s | median | 1 |
| <a id="wall-offline-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>wall-offline | 152 ms | 152 ms | 152 ms | median | 998 |
| <a id="wall-online-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>wall-online | 685 ms | 685 ms | 685 ms | median | 998 |
| <a id="wall-online-p90-t9-n25-f8-key-teams-signers17-active12-approvers9-block7-pool1001-pools10-stock2-ahead-no"></a>wall-online-p90 | 682 ms | 649 ms | 2 s | p90 | 998 |
