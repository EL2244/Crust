# Measured costs: Pingo for helpers, with dealt masks

Keys are generated, and the signers make the coins. Any 13 holders approve, in turns, while all 25 take part. A stock of two blocks is committed before each message, and a later commitment counts as online. A key generation run that ends at the key check counts toward the key that passes. See the [page](../../ideas/test-hidden/pingo-wider-check.md), [specification](../../specs/glaze-helped-dealt.md), [glaze-helped](../../code/glaze/helped).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *receivers*: receivers that share a key with a dealer; *cell*: bits of a cell of a commitment; *block*: attempts of a block; *pool*: attempts of a pool; *stock*: blocks that wait committed before a message; *coins*: whether the engine or a dealer makes the coins; *ahead*: whether signers form their drafts of masks before the message.

Costs of this design: *store-pool*: a ready pool in memory, with its stock; *store-stock*: the bytes that the stock adds; *rounds-pool*: rounds of a pool; *cpu-party-load*: the work to load a signer set from the store; *runs-keygen*: runs of key generation for a key that passes its check.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh glaze-helped bench=dealt 13-of-25 a=1 cell=11 runs=1` | measured, 8 | `baa1ada035e7` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh glaze-helped bench=dealt 13-of-25 a=2 cell=11 runs=1` | measured, 8 | `baa1ada035e7` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh glaze-helped bench=dealt 13-of-25 a=4 cell=11 block=10 runs=3` | measured, 8 | `baa1ada035e7` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh glaze-helped bench=dealt 13-of-25 a=6 cell=11 block=10 runs=1` | measured, 8 | `baa1ada035e7` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh glaze-helped bench=dealt 13-of-25 a=4 cell=10 block=13 runs=1` | measured, 8 | `baa1ada035e7` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh glaze-helped bench=dealt 13-of-25 a=4 cell=11 block=10 ahead=yes runs=1` | measured, 8 | `baa1ada035e7` |

<a id="t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>

## t = 13, n = 25, f = 12, receivers = 1, cell = 11, block = 10, pool = 1000, stock = 2, coins = engine, ahead = no

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>accept | 0.135 | 0.135 | 0.135 | mean | 1000 |
| <a id="attempts-used-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>attempts-used | 13.2 | 13.2 | 13.2 | mean | 76 |
| <a id="blocks-refused-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 76 |
| <a id="bytes-first-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-first | 972 kB | 972 kB | 972 kB | mean | 1 |
| <a id="bytes-keygen-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-keygen | 52.4 kB | 52.4 kB | 52.4 kB | mean | 1 |
| <a id="bytes-later-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-later | 102 kB | 102 kB | 102 kB | mean | 76 |
| <a id="bytes-later-mean-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-later-mean | 102 kB | 102 kB | 102 kB | mean | 76 |
| <a id="bytes-offline-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-offline | 38.2 kB | 38.2 kB | 38.2 kB | mean | 76 |
| <a id="bytes-online-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-online | 64.1 kB | 64.1 kB | 64.1 kB | mean | 76 |
| <a id="bytes-pool-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-pool | 868 kB | 868 kB | 868 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-keygen | 9 MB | 9 MB | 9 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-later | 6.09 MB | 6.09 MB | 6.09 MB | mean | 76 |
| <a id="coordinator-bytes-offline-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-offline | 623 kB | 623 kB | 623 kB | mean | 76 |
| <a id="coordinator-bytes-online-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-online | 5.46 MB | 5.46 MB | 5.46 MB | mean | 76 |
| <a id="cpu-coordinator-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator | 17.9 ms | 17.9 ms | 17.9 ms | median | 76 |
| <a id="cpu-coordinator-keygen-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator-keygen | 4.83 ms | 4.83 ms | 4.83 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator-offline | 3.55 ms | 3.55 ms | 3.55 ms | median | 76 |
| <a id="cpu-coordinator-online-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator-online | 14.3 ms | 14.3 ms | 14.3 ms | median | 76 |
| <a id="cpu-party-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party | 215 ms | 215 ms | 215 ms | median | 76 |
| <a id="cpu-party-keygen-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-keygen | 27.9 ms | 27.9 ms | 27.9 ms | median | 1 |
| <a id="cpu-party-load-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-load | 1.51 ms | 1.51 ms | 1.51 ms | median | 1 |
| <a id="cpu-party-mean-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean | 212 ms | 212 ms | 212 ms | median | 76 |
| <a id="cpu-party-mean-keygen-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean-keygen | 27 ms | 27 ms | 27 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean-offline | 37.6 ms | 37.6 ms | 37.6 ms | median | 76 |
| <a id="cpu-party-mean-online-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean-online | 175 ms | 175 ms | 175 ms | median | 76 |
| <a id="cpu-party-offline-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-offline | 39.4 ms | 39.4 ms | 39.4 ms | median | 76 |
| <a id="cpu-party-online-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-online | 177 ms | 177 ms | 177 ms | median | 76 |
| <a id="cpu-party-pool-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-pool | 675 ms | 675 ms | 675 ms | median | 1 |
| <a id="format-success-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>format-success | 0.974 | 0.974 | 0.974 | mean | 78 |
| <a id="in-bytes-keygen-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-keygen | 360 kB | 360 kB | 360 kB | mean | 1 |
| <a id="in-bytes-later-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-later | 244 kB | 244 kB | 244 kB | mean | 76 |
| <a id="in-bytes-later-mean-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-later-mean | 243 kB | 243 kB | 243 kB | mean | 76 |
| <a id="in-bytes-offline-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-offline | 24.9 kB | 24.9 kB | 24.9 kB | mean | 76 |
| <a id="in-bytes-online-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-online | 219 kB | 219 kB | 219 kB | mean | 76 |
| <a id="in-bytes-pool-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-pool | 1.89 MB | 1.89 MB | 1.89 MB | mean | 1 |
| <a id="rounds-keygen-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="rounds-online-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-online | 4.74 | 4.74 | 4.74 | mean | 76 |
| <a id="rounds-online-p90-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-online-p90 | 6 | 4 | 14 | p90 | 76 |
| <a id="rounds-pool-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-pool | 39 | 39 | 39 | mean | 1 |
| <a id="runs-keygen-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>store | 229 kB | 229 kB | 229 kB | mean | 1 |
| <a id="store-pool-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>store-pool | 8.76 MB | 8.76 MB | 8.76 MB | mean | 1 |
| <a id="store-stock-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>store-stock | 312 kB | 312 kB | 312 kB | mean | 1 |
| <a id="verify-bytes-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-bytes-first | 127 kB | 127 kB | 127 kB | mean | 1 |
| <a id="verify-time-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-time | 203 µs | 203 µs | 203 µs | median | 992 |
| <a id="verify-time-first-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-time-first | 9.02 ms | 8.99 ms | 9.13 ms | median | 31 |
| <a id="wall-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall | 248 ms | 248 ms | 248 ms | median | 76 |
| <a id="wall-first-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-first | 1.09 s | 1.09 s | 1.09 s | median | 1 |
| <a id="wall-keygen-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-keygen | 33.5 ms | 33.5 ms | 33.5 ms | median | 1 |
| <a id="wall-offline-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-offline | 48.6 ms | 48.6 ms | 48.6 ms | median | 76 |
| <a id="wall-online-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-online | 199 ms | 199 ms | 199 ms | median | 76 |
| <a id="wall-online-p90-t13-n25-f12-receivers1-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-online-p90 | 225 ms | 181 ms | 506 ms | p90 | 76 |

<a id="t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>

## t = 13, n = 25, f = 12, receivers = 2, cell = 11, block = 10, pool = 1000, stock = 2, coins = engine, ahead = no

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>accept | 0.142 | 0.142 | 0.142 | mean | 1000 |
| <a id="attempts-used-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>attempts-used | 13.5 | 13.5 | 13.5 | mean | 74 |
| <a id="blocks-refused-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 74 |
| <a id="bytes-first-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-first | 540 kB | 540 kB | 540 kB | mean | 1 |
| <a id="bytes-keygen-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-keygen | 58.3 kB | 58.3 kB | 58.3 kB | mean | 1 |
| <a id="bytes-later-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-later | 69.3 kB | 69.3 kB | 69.3 kB | mean | 74 |
| <a id="bytes-later-mean-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-later-mean | 69.1 kB | 69.1 kB | 69.1 kB | mean | 74 |
| <a id="bytes-offline-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-offline | 33.2 kB | 33.2 kB | 33.2 kB | mean | 74 |
| <a id="bytes-online-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-online | 36.1 kB | 36.1 kB | 36.1 kB | mean | 74 |
| <a id="bytes-pool-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-pool | 464 kB | 464 kB | 464 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-keygen | 9.14 MB | 9.14 MB | 9.14 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-later | 6 MB | 6 MB | 6 MB | mean | 74 |
| <a id="coordinator-bytes-offline-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-offline | 627 kB | 627 kB | 627 kB | mean | 74 |
| <a id="coordinator-bytes-online-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-online | 5.37 MB | 5.37 MB | 5.37 MB | mean | 74 |
| <a id="cpu-coordinator-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator | 17.5 ms | 17.5 ms | 17.5 ms | median | 74 |
| <a id="cpu-coordinator-keygen-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator-keygen | 5.98 ms | 5.98 ms | 5.98 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator-offline | 3.44 ms | 3.44 ms | 3.44 ms | median | 74 |
| <a id="cpu-coordinator-online-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator-online | 14.1 ms | 14.1 ms | 14.1 ms | median | 74 |
| <a id="cpu-party-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party | 217 ms | 217 ms | 217 ms | median | 74 |
| <a id="cpu-party-keygen-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-keygen | 28 ms | 28 ms | 28 ms | median | 1 |
| <a id="cpu-party-load-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-load | 2.12 ms | 2.12 ms | 2.12 ms | median | 1 |
| <a id="cpu-party-mean-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean | 214 ms | 214 ms | 214 ms | median | 74 |
| <a id="cpu-party-mean-keygen-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean-keygen | 27.3 ms | 27.3 ms | 27.3 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean-offline | 37.3 ms | 37.3 ms | 37.3 ms | median | 74 |
| <a id="cpu-party-mean-online-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean-online | 177 ms | 177 ms | 177 ms | median | 74 |
| <a id="cpu-party-offline-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-offline | 39.1 ms | 39.1 ms | 39.1 ms | median | 74 |
| <a id="cpu-party-online-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-online | 180 ms | 180 ms | 180 ms | median | 74 |
| <a id="cpu-party-pool-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-pool | 617 ms | 617 ms | 617 ms | median | 1 |
| <a id="format-success-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>format-success | 0.974 | 0.974 | 0.974 | mean | 76 |
| <a id="in-bytes-keygen-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-keygen | 366 kB | 366 kB | 366 kB | mean | 1 |
| <a id="in-bytes-later-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-later | 240 kB | 240 kB | 240 kB | mean | 74 |
| <a id="in-bytes-later-mean-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-later-mean | 240 kB | 240 kB | 240 kB | mean | 74 |
| <a id="in-bytes-offline-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-offline | 25.1 kB | 25.1 kB | 25.1 kB | mean | 74 |
| <a id="in-bytes-online-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-online | 215 kB | 215 kB | 215 kB | mean | 74 |
| <a id="in-bytes-pool-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-pool | 1.86 MB | 1.86 MB | 1.86 MB | mean | 1 |
| <a id="rounds-keygen-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="rounds-online-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-online | 4.84 | 4.84 | 4.84 | mean | 74 |
| <a id="rounds-online-p90-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-online-p90 | 6 | 4 | 11 | p90 | 74 |
| <a id="rounds-pool-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-pool | 39 | 39 | 39 | mean | 1 |
| <a id="runs-keygen-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>store | 237 kB | 237 kB | 237 kB | mean | 1 |
| <a id="store-pool-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>store-pool | 5.98 MB | 5.98 MB | 5.98 MB | mean | 1 |
| <a id="store-stock-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>store-stock | 312 kB | 312 kB | 312 kB | mean | 1 |
| <a id="verify-bytes-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-bytes-first | 127 kB | 127 kB | 127 kB | mean | 1 |
| <a id="verify-time-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-time | 203 µs | 203 µs | 204 µs | median | 992 |
| <a id="verify-time-first-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-time-first | 9.03 ms | 9.02 ms | 9.04 ms | median | 31 |
| <a id="wall-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall | 249 ms | 249 ms | 249 ms | median | 74 |
| <a id="wall-first-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-first | 1.06 s | 1.06 s | 1.06 s | median | 1 |
| <a id="wall-keygen-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-keygen | 35.1 ms | 35.1 ms | 35.1 ms | median | 1 |
| <a id="wall-offline-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-offline | 48.8 ms | 48.8 ms | 48.8 ms | median | 74 |
| <a id="wall-online-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-online | 201 ms | 201 ms | 201 ms | median | 74 |
| <a id="wall-online-p90-t13-n25-f12-receivers2-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-online-p90 | 223 ms | 180 ms | 444 ms | p90 | 74 |

<a id="t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>

## t = 13, n = 25, f = 12, receivers = 4, cell = 11, block = 10, pool = 1000, stock = 2, coins = engine, ahead = no

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>accept | 0.12 | 0.111 | 0.131 | mean | 3000 |
| <a id="attempts-used-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>attempts-used | 15.1 | 14.1 | 15.6 | mean | 199 |
| <a id="blocks-refused-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 199 |
| <a id="bytes-first-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-first | 326 kB | 326 kB | 326 kB | mean | 3 |
| <a id="bytes-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-keygen | 537 kB | 404 kB | 804 kB | mean | 3 |
| <a id="bytes-later-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-later | 56.8 kB | 54.3 kB | 58.4 kB | mean | 199 |
| <a id="bytes-later-mean-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-later-mean | 56.8 kB | 54.3 kB | 58.3 kB | mean | 199 |
| <a id="bytes-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-offline | 32.3 kB | 31.5 kB | 32.9 kB | mean | 199 |
| <a id="bytes-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-online | 24.5 kB | 22.8 kB | 25.5 kB | mean | 199 |
| <a id="bytes-pool-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-pool | 264 kB | 264 kB | 264 kB | mean | 3 |
| <a id="coordinator-bytes-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-keygen | 18.4 MB | 15.8 MB | 23.7 MB | mean | 3 |
| <a id="coordinator-bytes-later-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-later | 5.99 MB | 5.85 MB | 6.1 MB | mean | 199 |
| <a id="coordinator-bytes-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-offline | 671 kB | 627 kB | 696 kB | mean | 199 |
| <a id="coordinator-bytes-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-online | 5.32 MB | 5.23 MB | 5.4 MB | mean | 199 |
| <a id="cpu-coordinator-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator | 18 ms | 17.8 ms | 18.3 ms | median | 199 |
| <a id="cpu-coordinator-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator-keygen | 16.6 ms | 13.1 ms | 18.8 ms | median | 3 |
| <a id="cpu-coordinator-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator-offline | 4.11 ms | 4.1 ms | 4.32 ms | median | 199 |
| <a id="cpu-coordinator-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator-online | 13.9 ms | 13.7 ms | 14 ms | median | 199 |
| <a id="cpu-party-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party | 261 ms | 254 ms | 262 ms | median | 199 |
| <a id="cpu-party-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-keygen | 53.7 ms | 53.4 ms | 70.4 ms | median | 3 |
| <a id="cpu-party-load-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-load | 45.5 ms | 45.2 ms | 45.7 ms | median | 3 |
| <a id="cpu-party-mean-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean | 258 ms | 252 ms | 259 ms | median | 199 |
| <a id="cpu-party-mean-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean-keygen | 52.2 ms | 51.9 ms | 68.7 ms | median | 3 |
| <a id="cpu-party-mean-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean-offline | 49.5 ms | 48.2 ms | 49.7 ms | median | 199 |
| <a id="cpu-party-mean-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean-online | 208 ms | 204 ms | 210 ms | median | 199 |
| <a id="cpu-party-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-offline | 51.7 ms | 50.2 ms | 51.9 ms | median | 199 |
| <a id="cpu-party-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-online | 210 ms | 205 ms | 211 ms | median | 199 |
| <a id="cpu-party-pool-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-pool | 1.23 s | 1.22 s | 1.23 s | median | 3 |
| <a id="format-success-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>format-success | 0.952 | 0.941 | 0.959 | mean | 209 |
| <a id="in-bytes-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-keygen | 768 kB | 656 kB | 994 kB | mean | 3 |
| <a id="in-bytes-later-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-later | 240 kB | 234 kB | 244 kB | mean | 199 |
| <a id="in-bytes-later-mean-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-later-mean | 240 kB | 234 kB | 244 kB | mean | 199 |
| <a id="in-bytes-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-offline | 26.9 kB | 25.1 kB | 27.8 kB | mean | 199 |
| <a id="in-bytes-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-online | 213 kB | 209 kB | 216 kB | mean | 199 |
| <a id="in-bytes-pool-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-pool | 1.78 MB | 1.78 MB | 1.78 MB | mean | 3 |
| <a id="rounds-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-keygen | 6 | 5 | 8 | mean | 3 |
| <a id="rounds-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-online | 5.29 | 5 | 5.45 | mean | 199 |
| <a id="rounds-online-p90-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-online-p90 | 9 | 4 | 15 | p90 | 199 |
| <a id="rounds-pool-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-pool | 39 | 39 | 39 | mean | 3 |
| <a id="runs-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>runs-keygen | 1.33 | 1 | 2 | mean | 3 |
| <a id="store-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>store | 568 kB | 568 kB | 568 kB | mean | 3 |
| <a id="store-pool-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>store-pool | 4.62 MB | 4.62 MB | 4.62 MB | mean | 3 |
| <a id="store-stock-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>store-stock | 312 kB | 312 kB | 312 kB | mean | 3 |
| <a id="verify-bytes-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-bytes-first | 127 kB | 127 kB | 127 kB | mean | 1 |
| <a id="verify-time-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-time | 204 µs | 203 µs | 204 µs | median | 992 |
| <a id="verify-time-first-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-time-first | 9.05 ms | 9.03 ms | 9.16 ms | median | 31 |
| <a id="wall-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall | 295 ms | 288 ms | 296 ms | median | 199 |
| <a id="wall-first-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-first | 1.7 s | 1.7 s | 1.71 s | median | 3 |
| <a id="wall-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-keygen | 71.2 ms | 67.4 ms | 90.8 ms | median | 3 |
| <a id="wall-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-offline | 62.7 ms | 61.6 ms | 63.2 ms | median | 199 |
| <a id="wall-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-online | 231 ms | 226 ms | 232 ms | median | 199 |
| <a id="wall-online-p90-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-online-p90 | 306 ms | 196 ms | 534 ms | p90 | 199 |

<a id="t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>

## t = 13, n = 25, f = 12, receivers = 6, cell = 11, block = 10, pool = 1000, stock = 2, coins = engine, ahead = no

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>accept | 0.137 | 0.137 | 0.137 | mean | 1000 |
| <a id="attempts-used-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>attempts-used | 15.4 | 15.4 | 15.4 | mean | 65 |
| <a id="blocks-refused-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 65 |
| <a id="bytes-first-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-first | 256 kB | 256 kB | 256 kB | mean | 1 |
| <a id="bytes-keygen-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-keygen | 4.18 MB | 4.18 MB | 4.18 MB | mean | 1 |
| <a id="bytes-later-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-later | 51.3 kB | 51.3 kB | 51.3 kB | mean | 65 |
| <a id="bytes-later-mean-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-later-mean | 51.1 kB | 51.1 kB | 51.1 kB | mean | 65 |
| <a id="bytes-offline-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-offline | 31.4 kB | 31.4 kB | 31.4 kB | mean | 65 |
| <a id="bytes-online-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-online | 19.9 kB | 19.9 kB | 19.9 kB | mean | 65 |
| <a id="bytes-pool-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>bytes-pool | 199 kB | 199 kB | 199 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-keygen | 101 MB | 101 MB | 101 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-later | 5.74 MB | 5.74 MB | 5.74 MB | mean | 65 |
| <a id="coordinator-bytes-offline-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-offline | 656 kB | 656 kB | 656 kB | mean | 65 |
| <a id="coordinator-bytes-online-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>coordinator-bytes-online | 5.08 MB | 5.08 MB | 5.08 MB | mean | 65 |
| <a id="cpu-coordinator-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator | 27.6 ms | 27.6 ms | 27.6 ms | median | 65 |
| <a id="cpu-coordinator-keygen-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator-keygen | 277 ms | 277 ms | 277 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator-offline | 5.24 ms | 5.24 ms | 5.24 ms | median | 65 |
| <a id="cpu-coordinator-online-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-coordinator-online | 22.3 ms | 22.3 ms | 22.3 ms | median | 65 |
| <a id="cpu-party-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party | 664 ms | 664 ms | 664 ms | median | 65 |
| <a id="cpu-party-keygen-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-keygen | 424 ms | 424 ms | 424 ms | median | 1 |
| <a id="cpu-party-load-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-load | 1.97 s | 1.97 s | 1.97 s | median | 1 |
| <a id="cpu-party-mean-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean | 660 ms | 660 ms | 660 ms | median | 65 |
| <a id="cpu-party-mean-keygen-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean-keygen | 417 ms | 417 ms | 417 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean-offline | 182 ms | 182 ms | 182 ms | median | 65 |
| <a id="cpu-party-mean-online-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-mean-online | 478 ms | 478 ms | 478 ms | median | 65 |
| <a id="cpu-party-offline-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-offline | 184 ms | 184 ms | 184 ms | median | 65 |
| <a id="cpu-party-online-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-online | 481 ms | 481 ms | 481 ms | median | 65 |
| <a id="cpu-party-pool-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>cpu-party-pool | 10 s | 10 s | 10 s | median | 1 |
| <a id="format-success-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>format-success | 0.956 | 0.956 | 0.956 | mean | 68 |
| <a id="in-bytes-keygen-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-keygen | 4.13 MB | 4.13 MB | 4.13 MB | mean | 1 |
| <a id="in-bytes-later-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-later | 230 kB | 230 kB | 230 kB | mean | 65 |
| <a id="in-bytes-later-mean-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-later-mean | 229 kB | 229 kB | 229 kB | mean | 65 |
| <a id="in-bytes-offline-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-offline | 26.3 kB | 26.3 kB | 26.3 kB | mean | 65 |
| <a id="in-bytes-online-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-online | 204 kB | 204 kB | 204 kB | mean | 65 |
| <a id="in-bytes-pool-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>in-bytes-pool | 1.71 MB | 1.71 MB | 1.71 MB | mean | 1 |
| <a id="rounds-keygen-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="rounds-online-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-online | 5.37 | 5.37 | 5.37 | mean | 65 |
| <a id="rounds-online-p90-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-online-p90 | 7.2 | 4 | 25 | p90 | 65 |
| <a id="rounds-pool-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>rounds-pool | 39 | 39 | 39 | mean | 1 |
| <a id="runs-keygen-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>store | 4.54 MB | 4.54 MB | 4.54 MB | mean | 1 |
| <a id="store-pool-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>store-pool | 4.12 MB | 4.12 MB | 4.12 MB | mean | 1 |
| <a id="store-stock-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>store-stock | 312 kB | 312 kB | 312 kB | mean | 1 |
| <a id="verify-bytes-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-bytes-first | 127 kB | 127 kB | 127 kB | mean | 1 |
| <a id="verify-time-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-time | 203 µs | 203 µs | 203 µs | median | 992 |
| <a id="verify-time-first-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>verify-time-first | 9.15 ms | 9.06 ms | 9.18 ms | median | 31 |
| <a id="wall-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall | 713 ms | 713 ms | 713 ms | median | 65 |
| <a id="wall-first-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-first | 11 s | 11 s | 11 s | median | 1 |
| <a id="wall-keygen-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-keygen | 712 ms | 712 ms | 712 ms | median | 1 |
| <a id="wall-offline-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-offline | 198 ms | 198 ms | 198 ms | median | 65 |
| <a id="wall-online-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-online | 515 ms | 515 ms | 515 ms | median | 65 |
| <a id="wall-online-p90-t13-n25-f12-receivers6-cell11-block10-pool1000-stock2-coins-engine-ahead-no"></a>wall-online-p90 | 547 ms | 470 ms | 1.69 s | p90 | 65 |

<a id="t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>

## t = 13, n = 25, f = 12, receivers = 4, cell = 10, block = 13, pool = 1001, stock = 2, coins = engine, ahead = no

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>accept | 0.118 | 0.118 | 0.118 | mean | 1001 |
| <a id="attempts-used-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>attempts-used | 17.3 | 17.3 | 17.3 | mean | 58 |
| <a id="blocks-refused-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 58 |
| <a id="bytes-first-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>bytes-first | 337 kB | 337 kB | 337 kB | mean | 1 |
| <a id="bytes-keygen-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>bytes-keygen | 404 kB | 404 kB | 404 kB | mean | 1 |
| <a id="bytes-later-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>bytes-later | 59.8 kB | 59.8 kB | 59.8 kB | mean | 58 |
| <a id="bytes-later-mean-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>bytes-later-mean | 59.7 kB | 59.7 kB | 59.7 kB | mean | 58 |
| <a id="bytes-offline-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>bytes-offline | 36.6 kB | 36.6 kB | 36.6 kB | mean | 58 |
| <a id="bytes-online-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>bytes-online | 23.2 kB | 23.2 kB | 23.2 kB | mean | 58 |
| <a id="bytes-pool-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>bytes-pool | 247 kB | 247 kB | 247 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>coordinator-bytes-keygen | 15.8 MB | 15.8 MB | 15.8 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>coordinator-bytes-later | 6.32 MB | 6.32 MB | 6.32 MB | mean | 58 |
| <a id="coordinator-bytes-offline-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>coordinator-bytes-offline | 688 kB | 688 kB | 688 kB | mean | 58 |
| <a id="coordinator-bytes-online-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>coordinator-bytes-online | 5.64 MB | 5.64 MB | 5.64 MB | mean | 58 |
| <a id="cpu-coordinator-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-coordinator | 19.8 ms | 19.8 ms | 19.8 ms | median | 58 |
| <a id="cpu-coordinator-keygen-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-coordinator-keygen | 15.8 ms | 15.8 ms | 15.8 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-coordinator-offline | 5.07 ms | 5.07 ms | 5.07 ms | median | 58 |
| <a id="cpu-coordinator-online-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-coordinator-online | 14.7 ms | 14.7 ms | 14.7 ms | median | 58 |
| <a id="cpu-party-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-party | 281 ms | 281 ms | 281 ms | median | 58 |
| <a id="cpu-party-keygen-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-party-keygen | 53 ms | 53 ms | 53 ms | median | 1 |
| <a id="cpu-party-load-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-party-load | 45.8 ms | 45.8 ms | 45.8 ms | median | 1 |
| <a id="cpu-party-mean-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-party-mean | 279 ms | 279 ms | 279 ms | median | 58 |
| <a id="cpu-party-mean-keygen-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-party-mean-keygen | 52.1 ms | 52.1 ms | 52.1 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-party-mean-offline | 56.8 ms | 56.8 ms | 56.8 ms | median | 58 |
| <a id="cpu-party-mean-online-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-party-mean-online | 222 ms | 222 ms | 222 ms | median | 58 |
| <a id="cpu-party-offline-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-party-offline | 59.1 ms | 59.1 ms | 59.1 ms | median | 58 |
| <a id="cpu-party-online-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-party-online | 224 ms | 224 ms | 224 ms | median | 58 |
| <a id="cpu-party-pool-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>cpu-party-pool | 1.09 s | 1.09 s | 1.09 s | median | 1 |
| <a id="format-success-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>format-success | 0.892 | 0.892 | 0.892 | mean | 65 |
| <a id="in-bytes-keygen-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>in-bytes-keygen | 656 kB | 656 kB | 656 kB | mean | 1 |
| <a id="in-bytes-later-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>in-bytes-later | 253 kB | 253 kB | 253 kB | mean | 58 |
| <a id="in-bytes-later-mean-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>in-bytes-later-mean | 253 kB | 253 kB | 253 kB | mean | 58 |
| <a id="in-bytes-offline-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>in-bytes-offline | 27.5 kB | 27.5 kB | 27.5 kB | mean | 58 |
| <a id="in-bytes-online-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>in-bytes-online | 226 kB | 226 kB | 226 kB | mean | 58 |
| <a id="in-bytes-pool-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>in-bytes-pool | 1.6 MB | 1.6 MB | 1.6 MB | mean | 1 |
| <a id="rounds-keygen-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="rounds-online-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>rounds-online | 4.93 | 4.93 | 4.93 | mean | 58 |
| <a id="rounds-online-p90-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>rounds-online-p90 | 8 | 4 | 11 | p90 | 58 |
| <a id="rounds-pool-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>rounds-pool | 39 | 39 | 39 | mean | 1 |
| <a id="runs-keygen-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>store | 568 kB | 568 kB | 568 kB | mean | 1 |
| <a id="store-pool-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>store-pool | 3.84 MB | 3.84 MB | 3.84 MB | mean | 1 |
| <a id="store-stock-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>store-stock | 405 kB | 405 kB | 405 kB | mean | 1 |
| <a id="verify-bytes-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>verify-bytes-first | 127 kB | 127 kB | 127 kB | mean | 1 |
| <a id="verify-time-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>verify-time | 203 µs | 203 µs | 204 µs | median | 992 |
| <a id="verify-time-first-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>verify-time-first | 9.19 ms | 9.16 ms | 9.28 ms | median | 31 |
| <a id="wall-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>wall | 315 ms | 315 ms | 315 ms | median | 58 |
| <a id="wall-first-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>wall-first | 1.76 s | 1.76 s | 1.76 s | median | 1 |
| <a id="wall-keygen-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>wall-keygen | 70.5 ms | 70.5 ms | 70.5 ms | median | 1 |
| <a id="wall-offline-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>wall-offline | 70 ms | 70 ms | 70 ms | median | 58 |
| <a id="wall-online-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>wall-online | 245 ms | 245 ms | 245 ms | median | 58 |
| <a id="wall-online-p90-t13-n25-f12-receivers4-cell10-block13-pool1001-stock2-coins-engine-ahead-no"></a>wall-online-p90 | 411 ms | 208 ms | 521 ms | p90 | 58 |

<a id="t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>

## t = 13, n = 25, f = 12, receivers = 4, cell = 11, block = 10, pool = 1000, stock = 2, coins = engine, ahead = yes

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>accept | 0.111 | 0.111 | 0.111 | mean | 1000 |
| <a id="attempts-used-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>attempts-used | 15.6 | 15.6 | 15.6 | mean | 64 |
| <a id="blocks-refused-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>blocks-refused | 0 | 0 | 0 | mean | 64 |
| <a id="bytes-first-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>bytes-first | 326 kB | 326 kB | 326 kB | mean | 1 |
| <a id="bytes-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>bytes-keygen | 404 kB | 404 kB | 404 kB | mean | 1 |
| <a id="bytes-later-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>bytes-later | 58.4 kB | 58.4 kB | 58.4 kB | mean | 64 |
| <a id="bytes-later-mean-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>bytes-later-mean | 58.3 kB | 58.3 kB | 58.3 kB | mean | 64 |
| <a id="bytes-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>bytes-offline | 32.9 kB | 32.9 kB | 32.9 kB | mean | 64 |
| <a id="bytes-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>bytes-online | 25.5 kB | 25.5 kB | 25.5 kB | mean | 64 |
| <a id="bytes-pool-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>bytes-pool | 264 kB | 264 kB | 264 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>coordinator-bytes-keygen | 15.8 MB | 15.8 MB | 15.8 MB | mean | 1 |
| <a id="coordinator-bytes-later-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>coordinator-bytes-later | 6.1 MB | 6.1 MB | 6.1 MB | mean | 64 |
| <a id="coordinator-bytes-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>coordinator-bytes-offline | 696 kB | 696 kB | 696 kB | mean | 64 |
| <a id="coordinator-bytes-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>coordinator-bytes-online | 5.4 MB | 5.4 MB | 5.4 MB | mean | 64 |
| <a id="cpu-coordinator-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-coordinator | 18.6 ms | 18.6 ms | 18.6 ms | median | 64 |
| <a id="cpu-coordinator-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-coordinator-keygen | 16.3 ms | 16.3 ms | 16.3 ms | median | 1 |
| <a id="cpu-coordinator-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-coordinator-offline | 4.5 ms | 4.5 ms | 4.5 ms | median | 64 |
| <a id="cpu-coordinator-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-coordinator-online | 14.1 ms | 14.1 ms | 14.1 ms | median | 64 |
| <a id="cpu-party-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-party | 268 ms | 268 ms | 268 ms | median | 64 |
| <a id="cpu-party-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-party-keygen | 53.5 ms | 53.5 ms | 53.5 ms | median | 1 |
| <a id="cpu-party-load-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-party-load | 46.1 ms | 46.1 ms | 46.1 ms | median | 1 |
| <a id="cpu-party-mean-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-party-mean | 265 ms | 265 ms | 265 ms | median | 64 |
| <a id="cpu-party-mean-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-party-mean-keygen | 52.3 ms | 52.3 ms | 52.3 ms | median | 1 |
| <a id="cpu-party-mean-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-party-mean-offline | 71.8 ms | 71.8 ms | 71.8 ms | median | 64 |
| <a id="cpu-party-mean-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-party-mean-online | 193 ms | 193 ms | 193 ms | median | 64 |
| <a id="cpu-party-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-party-offline | 74.6 ms | 74.6 ms | 74.6 ms | median | 64 |
| <a id="cpu-party-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-party-online | 195 ms | 195 ms | 195 ms | median | 64 |
| <a id="cpu-party-pool-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>cpu-party-pool | 1.23 s | 1.23 s | 1.23 s | median | 1 |
| <a id="format-success-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>format-success | 0.941 | 0.941 | 0.941 | mean | 68 |
| <a id="in-bytes-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>in-bytes-keygen | 656 kB | 656 kB | 656 kB | mean | 1 |
| <a id="in-bytes-later-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>in-bytes-later | 244 kB | 244 kB | 244 kB | mean | 64 |
| <a id="in-bytes-later-mean-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>in-bytes-later-mean | 244 kB | 244 kB | 244 kB | mean | 64 |
| <a id="in-bytes-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>in-bytes-offline | 27.8 kB | 27.8 kB | 27.8 kB | mean | 64 |
| <a id="in-bytes-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>in-bytes-online | 216 kB | 216 kB | 216 kB | mean | 64 |
| <a id="in-bytes-pool-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>in-bytes-pool | 1.78 MB | 1.78 MB | 1.78 MB | mean | 1 |
| <a id="rounds-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="rounds-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>rounds-online | 5.45 | 5.45 | 5.45 | mean | 64 |
| <a id="rounds-online-p90-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>rounds-online-p90 | 9 | 4 | 15 | p90 | 64 |
| <a id="rounds-pool-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>rounds-pool | 39 | 39 | 39 | mean | 1 |
| <a id="runs-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>store | 568 kB | 568 kB | 568 kB | mean | 1 |
| <a id="store-pool-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>store-pool | 4.98 MB | 4.98 MB | 4.98 MB | mean | 1 |
| <a id="store-stock-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>store-stock | 673 kB | 673 kB | 673 kB | mean | 1 |
| <a id="verify-bytes-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>verify-bytes-first | 127 kB | 127 kB | 127 kB | mean | 1 |
| <a id="verify-time-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>verify-time | 203 µs | 203 µs | 204 µs | median | 992 |
| <a id="verify-time-first-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>verify-time-first | 9.05 ms | 9.01 ms | 9.15 ms | median | 31 |
| <a id="wall-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>wall | 302 ms | 302 ms | 302 ms | median | 64 |
| <a id="wall-first-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>wall-first | 1.74 s | 1.74 s | 1.74 s | median | 1 |
| <a id="wall-keygen-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>wall-keygen | 71.4 ms | 71.4 ms | 71.4 ms | median | 1 |
| <a id="wall-offline-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>wall-offline | 86.1 ms | 86.1 ms | 86.1 ms | median | 64 |
| <a id="wall-online-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>wall-online | 216 ms | 216 ms | 216 ms | median | 64 |
| <a id="wall-online-p90-t13-n25-f12-receivers4-cell11-block10-pool1000-stock2-coins-engine-ahead-yes"></a>wall-online-p90 | 313 ms | 177 ms | 526 ms | p90 | 64 |
