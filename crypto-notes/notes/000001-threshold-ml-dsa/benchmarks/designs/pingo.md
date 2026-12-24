# Measured costs: Pingo

The signers make the coins. A stock of two blocks is committed before each message, and a later commitment counts as online. A key generation run that ends at the key check counts toward the key that passes. See the [page](../../ideas/test-hidden/pingo.md), [specification](../../specs/pingo.md), [pingo](../../code/glaze/shared).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *active*: signers that draw nonces in a block; *block*: attempts of a block; *pool*: attempts of a pool; *stock*: blocks that wait committed before a message; *form*: the form of section 13 of the specification, where it is not the plain one.

Costs of this design: *store-pool*: a ready pool in memory, with its stock; *store-stock*: the bytes that the stock adds; *rounds-pool*: rounds of a pool; *cpu-party-load*: the work to load a signer set from the store; *runs-keygen*: runs of key generation for a key that passes its check.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh pingo 5-of-7 7-of-10 9-of-13 form=bound` | measured, 8 | `13fc9e7abcbf` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh pingo 5-of-7 7-of-10 9-of-13 form=late` | measured, 8 | `13fc9e7abcbf` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh pingo 5-of-7 7-of-10 9-of-13` | measured, 8 | `13fc9e7abcbf` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh pingo 13-of-19 form=bound` | measured, 8 | `13fc9e7abcbf` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh pingo 13-of-19 form=late` | measured, 8 | `13fc9e7abcbf` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh pingo 13-of-19` | measured, 8 | `13fc9e7abcbf` |
| <a id="run-7"></a>7 | `taskset -c 0-12 bash code/bench.sh pingo 17-of-25 keygen=run form=bound` | measured, 13 | `13fc9e7abcbf` |
| <a id="run-8"></a>8 | `taskset -c 0-12 bash code/bench.sh pingo 17-of-25 keygen=run form=late` | measured, 13 | `13fc9e7abcbf` |
| <a id="run-9"></a>9 | `taskset -c 0-12 bash code/bench.sh pingo 17-of-25 keygen=run` | measured, 13 | `13fc9e7abcbf` |

<a id="t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>

## t = 5, n = 7, f = 2, active = 3, block = 3, pool = 1002, stock = 2, coins = engine, keygen = run, ahead = no, form = bound

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>accept | 0.31 | 0.29 | 0.326 | mean | 4008 |
| <a id="attempts-used-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>attempts-used | 4.61 | 4.53 | 4.77 | mean | 869 |
| <a id="blocks-refused-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>blocks-refused | 0 | 0 | 0 | mean | 869 |
| <a id="bytes-first-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-first | 58.7 kB | 58.7 kB | 58.8 kB | mean | 4 |
| <a id="bytes-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-keygen | 23.3 kB | 23.3 kB | 23.3 kB | mean | 4 |
| <a id="bytes-later-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-later | 10.2 kB | 10 kB | 10.4 kB | mean | 869 |
| <a id="bytes-later-mean-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-later-mean | 10.1 kB | 9.96 kB | 10.3 kB | mean | 869 |
| <a id="bytes-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-offline | 4.95 kB | 4.87 kB | 5.1 kB | mean | 869 |
| <a id="bytes-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-online | 5.33 kB | 5.22 kB | 5.43 kB | mean | 869 |
| <a id="bytes-online-on-turn-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-online-on-turn | 8.34 kB | 8.27 kB | 8.37 kB | mean | 869 |
| <a id="bytes-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-pool | 40 kB | 40 kB | 40 kB | mean | 4 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-keygen | 700 kB | 700 kB | 700 kB | mean | 4 |
| <a id="coordinator-bytes-later-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-later | 69.4 kB | 68.8 kB | 70.5 kB | mean | 869 |
| <a id="coordinator-bytes-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-offline | 2.03 kB | 2 kB | 2.1 kB | mean | 869 |
| <a id="coordinator-bytes-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-online | 67.3 kB | 66.8 kB | 68.4 kB | mean | 869 |
| <a id="cpu-coordinator-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator | 1.12 ms | 1.12 ms | 1.12 ms | median | 869 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-keygen | 49.5 ms | 48.4 ms | 49.6 ms | median | 4 |
| <a id="cpu-coordinator-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-offline | 75.6 µs | 75.3 µs | 76 µs | median | 869 |
| <a id="cpu-coordinator-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-online | 1.05 ms | 1.04 ms | 1.05 ms | median | 869 |
| <a id="cpu-party-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party | 18.6 ms | 18.5 ms | 18.7 ms | median | 869 |
| <a id="cpu-party-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-keygen | 134 ms | 130 ms | 136 ms | median | 4 |
| <a id="cpu-party-mean-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean | 18.5 ms | 18.5 ms | 18.6 ms | median | 869 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-keygen | 130 ms | 129 ms | 131 ms | median | 4 |
| <a id="cpu-party-mean-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-offline | 6.43 ms | 6.41 ms | 6.51 ms | median | 869 |
| <a id="cpu-party-mean-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-online | 12.1 ms | 12 ms | 12.2 ms | median | 869 |
| <a id="cpu-party-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-offline | 6.51 ms | 6.49 ms | 6.58 ms | median | 869 |
| <a id="cpu-party-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-online | 12.2 ms | 12.2 ms | 12.2 ms | median | 869 |
| <a id="cpu-party-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-pool | 212 ms | 212 ms | 213 ms | median | 4 |
| <a id="format-success-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>format-success | 0.973 | 0.972 | 0.974 | mean | 893 |
| <a id="in-bytes-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-keygen | 100 kB | 100 kB | 100 kB | mean | 4 |
| <a id="in-bytes-later-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-later | 13.9 kB | 13.8 kB | 14.1 kB | mean | 869 |
| <a id="in-bytes-later-mean-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-later-mean | 13.9 kB | 13.8 kB | 14.1 kB | mean | 869 |
| <a id="in-bytes-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-offline | 406 B | 399 B | 420 B | mean | 869 |
| <a id="in-bytes-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-online | 13.5 kB | 13.4 kB | 13.7 kB | mean | 869 |
| <a id="in-bytes-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-pool | 87.9 kB | 87.9 kB | 87.9 kB | mean | 4 |
| <a id="rounds-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-keygen | 5 | 5 | 5 | mean | 4 |
| <a id="rounds-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-online | 5.33 | 5.25 | 5.44 | mean | 869 |
| <a id="rounds-online-p90-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-online-p90 | 9 | 4 | 23 | p90 | 869 |
| <a id="rounds-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-pool | 36 | 36 | 36 | mean | 4 |
| <a id="runs-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>runs-keygen | 1 | 1 | 1 | mean | 4 |
| <a id="store-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store | 70.4 kB | 70.4 kB | 70.4 kB | mean | 4 |
| <a id="store-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store-pool | 2.92 MB | 2.92 MB | 2.92 MB | mean | 4 |
| <a id="store-stock-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store-stock | 94 kB | 94 kB | 94 kB | mean | 4 |
| <a id="verify-bytes-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall | 28.1 ms | 28.1 ms | 28.3 ms | median | 869 |
| <a id="wall-first-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-first | 245 ms | 244 ms | 245 ms | median | 4 |
| <a id="wall-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-keygen | 185 ms | 181 ms | 186 ms | median | 4 |
| <a id="wall-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-offline | 10.5 ms | 10.4 ms | 10.6 ms | median | 869 |
| <a id="wall-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-online | 17.7 ms | 17.6 ms | 17.8 ms | median | 869 |
| <a id="wall-online-p90-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-online-p90 | 26.1 ms | 15 ms | 75.3 ms | p90 | 869 |

<a id="t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>

## t = 5, n = 7, f = 2, active = 3, block = 3, pool = 1002, stock = 2, coins = engine, keygen = run, ahead = no, form = late

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>accept | 0.32 | 0.297 | 0.342 | mean | 4008 |
| <a id="attempts-used-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>attempts-used | 4.52 | 4.41 | 4.84 | mean | 887 |
| <a id="blocks-refused-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>blocks-refused | 0 | 0 | 0 | mean | 887 |
| <a id="bytes-first-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-first | 60.5 kB | 59 kB | 65 kB | mean | 4 |
| <a id="bytes-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-keygen | 23.3 kB | 23.3 kB | 23.3 kB | mean | 4 |
| <a id="bytes-later-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-later | 10.3 kB | 10.1 kB | 10.7 kB | mean | 887 |
| <a id="bytes-later-mean-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-later-mean | 10 kB | 9.89 kB | 10.4 kB | mean | 887 |
| <a id="bytes-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-offline | 4.91 kB | 4.79 kB | 5.06 kB | mean | 887 |
| <a id="bytes-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-online | 5.49 kB | 5.32 kB | 5.65 kB | mean | 887 |
| <a id="bytes-online-on-turn-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-online-on-turn | 8.39 kB | 8.13 kB | 8.71 kB | mean | 887 |
| <a id="bytes-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-pool | 40.2 kB | 40.2 kB | 40.2 kB | mean | 4 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-keygen | 700 kB | 700 kB | 700 kB | mean | 4 |
| <a id="coordinator-bytes-later-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-later | 70.3 kB | 69.5 kB | 72.4 kB | mean | 887 |
| <a id="coordinator-bytes-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-offline | 1.99 kB | 1.94 kB | 2.13 kB | mean | 887 |
| <a id="coordinator-bytes-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-online | 68.3 kB | 67.5 kB | 70.3 kB | mean | 887 |
| <a id="cpu-coordinator-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator | 1.11 ms | 1.11 ms | 1.12 ms | median | 887 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-keygen | 49.4 ms | 48.4 ms | 49.5 ms | median | 4 |
| <a id="cpu-coordinator-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-offline | 73.7 µs | 73.1 µs | 74.6 µs | median | 887 |
| <a id="cpu-coordinator-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-online | 1.04 ms | 1.04 ms | 1.05 ms | median | 887 |
| <a id="cpu-party-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party | 18.5 ms | 18.5 ms | 18.7 ms | median | 887 |
| <a id="cpu-party-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-keygen | 144 ms | 140 ms | 147 ms | median | 4 |
| <a id="cpu-party-mean-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean | 18.5 ms | 18.4 ms | 18.7 ms | median | 887 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-keygen | 131 ms | 130 ms | 132 ms | median | 4 |
| <a id="cpu-party-mean-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-offline | 6.53 ms | 6.46 ms | 6.63 ms | median | 887 |
| <a id="cpu-party-mean-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-online | 12 ms | 11.9 ms | 12.1 ms | median | 887 |
| <a id="cpu-party-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-offline | 6.66 ms | 6.57 ms | 6.76 ms | median | 887 |
| <a id="cpu-party-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-online | 12.1 ms | 12 ms | 12.3 ms | median | 887 |
| <a id="cpu-party-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-pool | 228 ms | 228 ms | 228 ms | median | 4 |
| <a id="format-success-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>format-success | 0.97 | 0.962 | 0.974 | mean | 914 |
| <a id="in-bytes-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-keygen | 100 kB | 100 kB | 100 kB | mean | 4 |
| <a id="in-bytes-later-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-later | 14.2 kB | 14 kB | 14.6 kB | mean | 887 |
| <a id="in-bytes-later-mean-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-later-mean | 14.1 kB | 13.9 kB | 14.5 kB | mean | 887 |
| <a id="in-bytes-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-offline | 398 B | 389 B | 426 B | mean | 887 |
| <a id="in-bytes-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-online | 13.8 kB | 13.6 kB | 14.1 kB | mean | 887 |
| <a id="in-bytes-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-pool | 87.9 kB | 87.9 kB | 87.9 kB | mean | 4 |
| <a id="rounds-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-keygen | 5 | 5 | 5 | mean | 4 |
| <a id="rounds-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-online | 5.25 | 5.13 | 5.53 | mean | 887 |
| <a id="rounds-online-p90-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-online-p90 | 9 | 4 | 21 | p90 | 887 |
| <a id="rounds-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-pool | 37 | 37 | 37 | mean | 4 |
| <a id="runs-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>runs-keygen | 1 | 1 | 1 | mean | 4 |
| <a id="store-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store | 70.4 kB | 70.4 kB | 70.4 kB | mean | 4 |
| <a id="store-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store-pool | 3.08 MB | 3.08 MB | 3.08 MB | mean | 4 |
| <a id="store-stock-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store-stock | 94.7 kB | 94.7 kB | 94.7 kB | mean | 4 |
| <a id="verify-bytes-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall | 27.9 ms | 27.9 ms | 28.3 ms | median | 887 |
| <a id="wall-first-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-first | 262 ms | 261 ms | 264 ms | median | 4 |
| <a id="wall-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-keygen | 194 ms | 189 ms | 197 ms | median | 4 |
| <a id="wall-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-offline | 10.6 ms | 10.4 ms | 10.7 ms | median | 887 |
| <a id="wall-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-online | 17.5 ms | 17.4 ms | 17.8 ms | median | 887 |
| <a id="wall-online-p90-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-online-p90 | 26.2 ms | 15 ms | 63.2 ms | p90 | 887 |

<a id="t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>

## t = 5, n = 7, f = 2, active = 3, block = 3, pool = 1002, stock = 2, coins = engine, keygen = run, ahead = no

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>accept | 0.311 | 0.298 | 0.323 | mean | 4008 |
| <a id="attempts-used-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>attempts-used | 4.62 | 4.41 | 4.82 | mean | 867 |
| <a id="blocks-refused-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 867 |
| <a id="bytes-first-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-first | 58.6 kB | 58.6 kB | 58.6 kB | mean | 4 |
| <a id="bytes-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-keygen | 23.1 kB | 23.1 kB | 23.1 kB | mean | 4 |
| <a id="bytes-later-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-later | 10.1 kB | 9.79 kB | 10.4 kB | mean | 867 |
| <a id="bytes-later-mean-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-later-mean | 9.92 kB | 9.71 kB | 10.1 kB | mean | 867 |
| <a id="bytes-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-offline | 5.06 kB | 4.74 kB | 5.29 kB | mean | 867 |
| <a id="bytes-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-online | 5.27 kB | 5.07 kB | 5.45 kB | mean | 867 |
| <a id="bytes-online-on-turn-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-online-on-turn | 8.12 kB | 8 kB | 8.25 kB | mean | 867 |
| <a id="bytes-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-pool | 40 kB | 40 kB | 40 kB | mean | 4 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-keygen | 699 kB | 699 kB | 699 kB | mean | 4 |
| <a id="coordinator-bytes-later-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-later | 69.1 kB | 68.1 kB | 70 kB | mean | 867 |
| <a id="coordinator-bytes-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-offline | 2.03 kB | 1.94 kB | 2.12 kB | mean | 867 |
| <a id="coordinator-bytes-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-online | 67 kB | 66.1 kB | 67.9 kB | mean | 867 |
| <a id="cpu-coordinator-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator | 1.04 ms | 1.04 ms | 1.05 ms | median | 867 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-keygen | 49.1 ms | 48 ms | 49.1 ms | median | 4 |
| <a id="cpu-coordinator-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-offline | 78.9 µs | 77.5 µs | 80.2 µs | median | 867 |
| <a id="cpu-coordinator-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-online | 964 µs | 960 µs | 966 µs | median | 867 |
| <a id="cpu-party-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party | 18.7 ms | 18.5 ms | 18.7 ms | median | 867 |
| <a id="cpu-party-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-keygen | 135 ms | 134 ms | 137 ms | median | 4 |
| <a id="cpu-party-load-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-load | 9.23 ms | 9.03 ms | 9.45 ms | median | 4 |
| <a id="cpu-party-mean-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean | 18.6 ms | 18.5 ms | 18.7 ms | median | 867 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-keygen | 134 ms | 134 ms | 134 ms | median | 4 |
| <a id="cpu-party-mean-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-offline | 6.62 ms | 6.49 ms | 6.72 ms | median | 867 |
| <a id="cpu-party-mean-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-online | 12 ms | 11.9 ms | 12 ms | median | 867 |
| <a id="cpu-party-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-offline | 6.83 ms | 6.63 ms | 6.96 ms | median | 867 |
| <a id="cpu-party-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-online | 12.2 ms | 12.1 ms | 12.3 ms | median | 867 |
| <a id="cpu-party-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-pool | 208 ms | 207 ms | 208 ms | median | 4 |
| <a id="format-success-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>format-success | 0.976 | 0.966 | 0.986 | mean | 888 |
| <a id="in-bytes-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-keygen | 100 kB | 100 kB | 100 kB | mean | 4 |
| <a id="in-bytes-later-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-later | 13.9 kB | 13.7 kB | 14.1 kB | mean | 867 |
| <a id="in-bytes-later-mean-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-later-mean | 13.8 kB | 13.6 kB | 14 kB | mean | 867 |
| <a id="in-bytes-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-offline | 407 B | 388 B | 424 B | mean | 867 |
| <a id="in-bytes-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-online | 13.5 kB | 13.3 kB | 13.7 kB | mean | 867 |
| <a id="in-bytes-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-pool | 87.8 kB | 87.8 kB | 87.8 kB | mean | 4 |
| <a id="rounds-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 4 |
| <a id="rounds-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-online | 5.32 | 5.18 | 5.46 | mean | 867 |
| <a id="rounds-online-p90-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-online-p90 | 9 | 4 | 27 | p90 | 867 |
| <a id="rounds-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-pool | 36 | 36 | 36 | mean | 4 |
| <a id="runs-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 4 |
| <a id="store-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>store | 70.4 kB | 70.4 kB | 70.4 kB | mean | 4 |
| <a id="store-pool-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>store-pool | 2.91 MB | 2.91 MB | 2.91 MB | mean | 4 |
| <a id="store-stock-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>store-stock | 94 kB | 94 kB | 94 kB | mean | 4 |
| <a id="verify-bytes-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>verify-bytes-first | 43.9 kB | 43.9 kB | 43.9 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>verify-time | 202 µs | 201 µs | 202 µs | median | 992 |
| <a id="verify-time-first-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>verify-time-first | 57 ms | 56.9 ms | 57.1 ms | median | 31 |
| <a id="wall-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall | 28.1 ms | 27.9 ms | 28.3 ms | median | 867 |
| <a id="wall-first-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-first | 240 ms | 240 ms | 241 ms | median | 4 |
| <a id="wall-keygen-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-keygen | 186 ms | 183 ms | 188 ms | median | 4 |
| <a id="wall-offline-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-offline | 10.6 ms | 10.4 ms | 10.8 ms | median | 867 |
| <a id="wall-online-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-online | 17.5 ms | 17.4 ms | 17.6 ms | median | 867 |
| <a id="wall-online-p90-t5-n7-f2-active3-block3-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-online-p90 | 25.8 ms | 14.9 ms | 90.4 ms | p90 | 867 |

<a id="t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>

## t = 7, n = 10, f = 3, active = 4, block = 6, pool = 1002, stock = 2, coins = engine, keygen = run, ahead = no, form = bound

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>accept | 0.2 | 0.162 | 0.225 | mean | 8016 |
| <a id="attempts-used-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>attempts-used | 8.49 | 7.95 | 9.45 | mean | 944 |
| <a id="blocks-refused-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>blocks-refused | 0 | 0 | 0 | mean | 944 |
| <a id="bytes-first-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-first | 70.6 kB | 66.7 kB | 85.6 kB | mean | 8 |
| <a id="bytes-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-keygen | 31.3 kB | 31.3 kB | 31.3 kB | mean | 8 |
| <a id="bytes-later-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-later | 14.5 kB | 13.7 kB | 15.8 kB | mean | 944 |
| <a id="bytes-later-mean-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-later-mean | 14.2 kB | 13.6 kB | 15.4 kB | mean | 944 |
| <a id="bytes-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-offline | 9.25 kB | 8.75 kB | 10.1 kB | mean | 944 |
| <a id="bytes-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-online | 5.61 kB | 5.11 kB | 6.41 kB | mean | 944 |
| <a id="bytes-online-on-turn-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-online-on-turn | 8.87 kB | 8.29 kB | 9.86 kB | mean | 944 |
| <a id="bytes-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-pool | 36.3 kB | 36.3 kB | 36.3 kB | mean | 8 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-keygen | 1.45 MB | 1.45 MB | 1.45 MB | mean | 8 |
| <a id="coordinator-bytes-later-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-later | 155 kB | 149 kB | 165 kB | mean | 944 |
| <a id="coordinator-bytes-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-offline | 5.22 kB | 4.89 kB | 5.81 kB | mean | 944 |
| <a id="coordinator-bytes-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-online | 149 kB | 145 kB | 159 kB | mean | 944 |
| <a id="cpu-coordinator-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator | 1.51 ms | 1.49 ms | 1.57 ms | median | 944 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-keygen | 50.2 ms | 50.2 ms | 50.3 ms | median | 8 |
| <a id="cpu-coordinator-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-offline | 178 µs | 173 µs | 183 µs | median | 944 |
| <a id="cpu-coordinator-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-online | 1.34 ms | 1.32 ms | 1.39 ms | median | 944 |
| <a id="cpu-party-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party | 29.2 ms | 28.7 ms | 30.7 ms | median | 944 |
| <a id="cpu-party-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-keygen | 214 ms | 211 ms | 218 ms | median | 8 |
| <a id="cpu-party-mean-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean | 29.1 ms | 28.6 ms | 30.5 ms | median | 944 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-keygen | 205 ms | 205 ms | 206 ms | median | 8 |
| <a id="cpu-party-mean-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-offline | 12.6 ms | 12.3 ms | 13 ms | median | 944 |
| <a id="cpu-party-mean-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-online | 16.6 ms | 16.3 ms | 17.5 ms | median | 944 |
| <a id="cpu-party-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-offline | 12.9 ms | 12.6 ms | 13.5 ms | median | 944 |
| <a id="cpu-party-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-online | 16.9 ms | 16.5 ms | 18 ms | median | 944 |
| <a id="cpu-party-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-pool | 316 ms | 315 ms | 317 ms | median | 8 |
| <a id="format-success-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>format-success | 0.957 | 0.935 | 0.991 | mean | 986 |
| <a id="in-bytes-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-keygen | 145 kB | 145 kB | 145 kB | mean | 8 |
| <a id="in-bytes-later-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-later | 22.2 kB | 21.5 kB | 23.6 kB | mean | 944 |
| <a id="in-bytes-later-mean-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-later-mean | 22.1 kB | 21.4 kB | 23.5 kB | mean | 944 |
| <a id="in-bytes-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-offline | 745 B | 698 B | 830 B | mean | 944 |
| <a id="in-bytes-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-online | 21.5 kB | 20.7 kB | 22.8 kB | mean | 944 |
| <a id="in-bytes-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-pool | 87.8 kB | 87.8 kB | 87.8 kB | mean | 8 |
| <a id="rounds-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-keygen | 5 | 5 | 5 | mean | 8 |
| <a id="rounds-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-online | 5.03 | 4.81 | 5.46 | mean | 944 |
| <a id="rounds-online-p90-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-online-p90 | 8 | 4 | 16 | p90 | 944 |
| <a id="rounds-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-pool | 37 | 37 | 37 | mean | 8 |
| <a id="runs-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>runs-keygen | 1 | 1 | 1 | mean | 8 |
| <a id="store-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store | 99 kB | 99 kB | 99 kB | mean | 8 |
| <a id="store-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store-pool | 1.7 MB | 1.7 MB | 1.7 MB | mean | 8 |
| <a id="store-stock-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store-stock | 187 kB | 187 kB | 187 kB | mean | 8 |
| <a id="verify-bytes-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall | 44.5 ms | 43.7 ms | 46.8 ms | median | 944 |
| <a id="wall-first-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-first | 370 ms | 369 ms | 376 ms | median | 8 |
| <a id="wall-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-keygen | 269 ms | 265 ms | 271 ms | median | 8 |
| <a id="wall-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-offline | 20.9 ms | 20.5 ms | 21.7 ms | median | 944 |
| <a id="wall-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-online | 23.8 ms | 23.1 ms | 25.1 ms | median | 944 |
| <a id="wall-online-p90-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-online-p90 | 40.1 ms | 20.3 ms | 92.9 ms | p90 | 944 |

<a id="t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>

## t = 7, n = 10, f = 3, active = 4, block = 6, pool = 1002, stock = 2, coins = engine, keygen = run, ahead = no, form = late

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>accept | 0.199 | 0.183 | 0.226 | mean | 8016 |
| <a id="attempts-used-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>attempts-used | 8.42 | 8.02 | 8.95 | mean | 952 |
| <a id="blocks-refused-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>blocks-refused | 0 | 0 | 0 | mean | 952 |
| <a id="bytes-first-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-first | 67.9 kB | 67 kB | 74.3 kB | mean | 8 |
| <a id="bytes-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-keygen | 31.3 kB | 31.3 kB | 31.3 kB | mean | 8 |
| <a id="bytes-later-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-later | 14.4 kB | 14 kB | 15.1 kB | mean | 952 |
| <a id="bytes-later-mean-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-later-mean | 14.2 kB | 13.7 kB | 14.8 kB | mean | 952 |
| <a id="bytes-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-offline | 9.09 kB | 8.8 kB | 9.67 kB | mean | 952 |
| <a id="bytes-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-online | 5.71 kB | 5.36 kB | 6.5 kB | mean | 952 |
| <a id="bytes-online-on-turn-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-online-on-turn | 9.05 kB | 8.61 kB | 10.1 kB | mean | 952 |
| <a id="bytes-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-pool | 36.5 kB | 36.5 kB | 36.5 kB | mean | 8 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-keygen | 1.45 MB | 1.45 MB | 1.45 MB | mean | 8 |
| <a id="coordinator-bytes-later-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-later | 157 kB | 153 kB | 162 kB | mean | 952 |
| <a id="coordinator-bytes-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-offline | 5.17 kB | 4.93 kB | 5.5 kB | mean | 952 |
| <a id="coordinator-bytes-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-online | 151 kB | 148 kB | 156 kB | mean | 952 |
| <a id="cpu-coordinator-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator | 1.51 ms | 1.51 ms | 1.53 ms | median | 952 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-keygen | 50.1 ms | 50 ms | 50.2 ms | median | 8 |
| <a id="cpu-coordinator-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-offline | 174 µs | 172 µs | 176 µs | median | 952 |
| <a id="cpu-coordinator-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-online | 1.34 ms | 1.33 ms | 1.35 ms | median | 952 |
| <a id="cpu-party-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party | 29.9 ms | 29.6 ms | 30.1 ms | median | 952 |
| <a id="cpu-party-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-keygen | 218 ms | 214 ms | 221 ms | median | 8 |
| <a id="cpu-party-mean-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean | 29.7 ms | 29.3 ms | 29.9 ms | median | 952 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-keygen | 205 ms | 205 ms | 206 ms | median | 8 |
| <a id="cpu-party-mean-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-offline | 12.8 ms | 12.6 ms | 13 ms | median | 952 |
| <a id="cpu-party-mean-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-online | 16.8 ms | 16.7 ms | 17 ms | median | 952 |
| <a id="cpu-party-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-offline | 13.1 ms | 12.9 ms | 13.5 ms | median | 952 |
| <a id="cpu-party-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-online | 17.2 ms | 17 ms | 17.2 ms | median | 952 |
| <a id="cpu-party-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-pool | 332 ms | 332 ms | 333 ms | median | 8 |
| <a id="format-success-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>format-success | 0.964 | 0.945 | 0.983 | mean | 988 |
| <a id="in-bytes-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-keygen | 145 kB | 145 kB | 145 kB | mean | 8 |
| <a id="in-bytes-later-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-later | 22.5 kB | 21.9 kB | 23.3 kB | mean | 952 |
| <a id="in-bytes-later-mean-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-later-mean | 22.4 kB | 21.8 kB | 23.1 kB | mean | 952 |
| <a id="in-bytes-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-offline | 739 B | 704 B | 786 B | mean | 952 |
| <a id="in-bytes-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-online | 21.7 kB | 21.1 kB | 22.5 kB | mean | 952 |
| <a id="in-bytes-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-pool | 87.8 kB | 87.8 kB | 87.8 kB | mean | 8 |
| <a id="rounds-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-keygen | 5 | 5 | 5 | mean | 8 |
| <a id="rounds-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-online | 5 | 4.83 | 5.28 | mean | 952 |
| <a id="rounds-online-p90-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-online-p90 | 8 | 4 | 22 | p90 | 952 |
| <a id="rounds-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-pool | 38 | 38 | 38 | mean | 8 |
| <a id="runs-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>runs-keygen | 1 | 1 | 1 | mean | 8 |
| <a id="store-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store | 99 kB | 99 kB | 99 kB | mean | 8 |
| <a id="store-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store-pool | 1.77 MB | 1.77 MB | 1.77 MB | mean | 8 |
| <a id="store-stock-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store-stock | 189 kB | 189 kB | 189 kB | mean | 8 |
| <a id="verify-bytes-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall | 45.3 ms | 44.8 ms | 45.8 ms | median | 952 |
| <a id="wall-first-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-first | 386 ms | 385 ms | 388 ms | median | 8 |
| <a id="wall-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-keygen | 271 ms | 267 ms | 279 ms | median | 8 |
| <a id="wall-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-offline | 21.1 ms | 20.9 ms | 21.4 ms | median | 952 |
| <a id="wall-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-online | 24 ms | 23.9 ms | 24.4 ms | median | 952 |
| <a id="wall-online-p90-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-online-p90 | 40.1 ms | 20.3 ms | 129 ms | p90 | 952 |

<a id="t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>

## t = 7, n = 10, f = 3, active = 4, block = 6, pool = 1002, stock = 2, coins = engine, keygen = run, ahead = no

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>accept | 0.2 | 0.191 | 0.209 | mean | 8016 |
| <a id="attempts-used-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>attempts-used | 8.53 | 8.35 | 8.87 | mean | 940 |
| <a id="blocks-refused-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 940 |
| <a id="bytes-first-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-first | 66.5 kB | 66.5 kB | 66.5 kB | mean | 8 |
| <a id="bytes-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-keygen | 31 kB | 31 kB | 31 kB | mean | 8 |
| <a id="bytes-later-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-later | 14.3 kB | 14 kB | 14.6 kB | mean | 940 |
| <a id="bytes-later-mean-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-later-mean | 14 kB | 13.8 kB | 14.3 kB | mean | 940 |
| <a id="bytes-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-offline | 9.07 kB | 8.85 kB | 9.34 kB | mean | 940 |
| <a id="bytes-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-online | 5.58 kB | 5.28 kB | 6.02 kB | mean | 940 |
| <a id="bytes-online-on-turn-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-online-on-turn | 8.86 kB | 8.5 kB | 9.37 kB | mean | 940 |
| <a id="bytes-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-pool | 36.3 kB | 36.3 kB | 36.3 kB | mean | 8 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-keygen | 1.45 MB | 1.45 MB | 1.45 MB | mean | 8 |
| <a id="coordinator-bytes-later-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-later | 154 kB | 152 kB | 156 kB | mean | 940 |
| <a id="coordinator-bytes-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-offline | 5.24 kB | 5.13 kB | 5.44 kB | mean | 940 |
| <a id="coordinator-bytes-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-online | 148 kB | 147 kB | 150 kB | mean | 940 |
| <a id="cpu-coordinator-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator | 1.41 ms | 1.4 ms | 1.43 ms | median | 940 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-keygen | 49.4 ms | 49.3 ms | 49.4 ms | median | 8 |
| <a id="cpu-coordinator-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-offline | 181 µs | 179 µs | 183 µs | median | 940 |
| <a id="cpu-coordinator-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-online | 1.23 ms | 1.22 ms | 1.25 ms | median | 940 |
| <a id="cpu-party-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party | 29.7 ms | 29.6 ms | 29.9 ms | median | 940 |
| <a id="cpu-party-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-keygen | 219 ms | 216 ms | 225 ms | median | 8 |
| <a id="cpu-party-load-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-load | 35.7 ms | 35.6 ms | 35.8 ms | median | 8 |
| <a id="cpu-party-mean-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean | 29.6 ms | 29.4 ms | 29.7 ms | median | 940 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-keygen | 209 ms | 208 ms | 212 ms | median | 8 |
| <a id="cpu-party-mean-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-offline | 12.7 ms | 12.5 ms | 12.9 ms | median | 940 |
| <a id="cpu-party-mean-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-online | 16.9 ms | 16.8 ms | 17 ms | median | 940 |
| <a id="cpu-party-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-offline | 13 ms | 12.9 ms | 13.1 ms | median | 940 |
| <a id="cpu-party-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-online | 17.2 ms | 17.1 ms | 17.3 ms | median | 940 |
| <a id="cpu-party-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-pool | 303 ms | 302 ms | 304 ms | median | 8 |
| <a id="format-success-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>format-success | 0.969 | 0.952 | 0.983 | mean | 970 |
| <a id="in-bytes-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-keygen | 145 kB | 145 kB | 145 kB | mean | 8 |
| <a id="in-bytes-later-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-later | 22.1 kB | 21.9 kB | 22.4 kB | mean | 940 |
| <a id="in-bytes-later-mean-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-later-mean | 22 kB | 21.7 kB | 22.2 kB | mean | 940 |
| <a id="in-bytes-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-offline | 748 B | 733 B | 778 B | mean | 940 |
| <a id="in-bytes-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-online | 21.3 kB | 21.2 kB | 21.6 kB | mean | 940 |
| <a id="in-bytes-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-pool | 87.8 kB | 87.8 kB | 87.8 kB | mean | 8 |
| <a id="rounds-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 8 |
| <a id="rounds-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-online | 5.04 | 4.98 | 5.18 | mean | 940 |
| <a id="rounds-online-p90-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-online-p90 | 9 | 4 | 20 | p90 | 940 |
| <a id="rounds-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 8 |
| <a id="runs-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 8 |
| <a id="store-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>store | 99 kB | 99 kB | 99 kB | mean | 8 |
| <a id="store-pool-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>store-pool | 1.69 MB | 1.69 MB | 1.69 MB | mean | 8 |
| <a id="store-stock-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>store-stock | 187 kB | 187 kB | 187 kB | mean | 8 |
| <a id="verify-bytes-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>verify-bytes-first | 57.8 kB | 57.8 kB | 57.8 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="verify-time-first-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>verify-time-first | 58.1 ms | 58.1 ms | 58.2 ms | median | 31 |
| <a id="wall-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall | 44.9 ms | 44.6 ms | 45.1 ms | median | 940 |
| <a id="wall-first-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-first | 355 ms | 354 ms | 356 ms | median | 8 |
| <a id="wall-keygen-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-keygen | 270 ms | 267 ms | 276 ms | median | 8 |
| <a id="wall-offline-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-offline | 20.8 ms | 20.5 ms | 21 ms | median | 940 |
| <a id="wall-online-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-online | 24.2 ms | 23.9 ms | 24.3 ms | median | 940 |
| <a id="wall-online-p90-t7-n10-f3-active4-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-online-p90 | 41.3 ms | 20.2 ms | 112 ms | p90 | 940 |

<a id="t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>

## t = 9, n = 13, f = 4, active = 7, block = 6, pool = 1002, stock = 2, coins = engine, keygen = run, ahead = no, form = bound

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>accept | 0.207 | 0.191 | 0.219 | mean | 4008 |
| <a id="attempts-used-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>attempts-used | 8.13 | 7.65 | 8.71 | mean | 493 |
| <a id="blocks-refused-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>blocks-refused | 0 | 0 | 0 | mean | 493 |
| <a id="bytes-first-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-first | 76.5 kB | 76.5 kB | 76.7 kB | mean | 4 |
| <a id="bytes-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-keygen | 63.9 kB | 63.9 kB | 63.9 kB | mean | 4 |
| <a id="bytes-later-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-later | 19.1 kB | 18.3 kB | 19.9 kB | mean | 493 |
| <a id="bytes-later-mean-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-later-mean | 18.8 kB | 18 kB | 19.8 kB | mean | 493 |
| <a id="bytes-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-offline | 12.2 kB | 11.7 kB | 13 kB | mean | 493 |
| <a id="bytes-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-online | 7.12 kB | 6.8 kB | 7.31 kB | mean | 493 |
| <a id="bytes-online-on-turn-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-online-on-turn | 8.66 kB | 8.23 kB | 8.96 kB | mean | 493 |
| <a id="bytes-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-pool | 45.8 kB | 45.8 kB | 45.8 kB | mean | 4 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-keygen | 2.75 MB | 2.75 MB | 2.75 MB | mean | 4 |
| <a id="coordinator-bytes-later-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-later | 316 kB | 308 kB | 326 kB | mean | 493 |
| <a id="coordinator-bytes-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-offline | 11.4 kB | 10.7 kB | 12.2 kB | mean | 493 |
| <a id="coordinator-bytes-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-online | 305 kB | 298 kB | 314 kB | mean | 493 |
| <a id="cpu-coordinator-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator | 2.01 ms | 1.98 ms | 2.04 ms | median | 493 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-keygen | 51.3 ms | 51.2 ms | 51.3 ms | median | 4 |
| <a id="cpu-coordinator-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-offline | 283 µs | 280 µs | 289 µs | median | 493 |
| <a id="cpu-coordinator-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-online | 1.73 ms | 1.7 ms | 1.75 ms | median | 493 |
| <a id="cpu-party-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party | 45.3 ms | 44.8 ms | 45.7 ms | median | 493 |
| <a id="cpu-party-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-keygen | 867 ms | 865 ms | 869 ms | median | 4 |
| <a id="cpu-party-mean-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean | 45 ms | 44.6 ms | 45.5 ms | median | 493 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-keygen | 853 ms | 852 ms | 854 ms | median | 4 |
| <a id="cpu-party-mean-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-offline | 16.6 ms | 16.4 ms | 16.9 ms | median | 493 |
| <a id="cpu-party-mean-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-online | 28.4 ms | 28.2 ms | 28.6 ms | median | 493 |
| <a id="cpu-party-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-offline | 17 ms | 16.7 ms | 17.4 ms | median | 493 |
| <a id="cpu-party-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-online | 28.6 ms | 28.3 ms | 28.9 ms | median | 493 |
| <a id="cpu-party-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-pool | 402 ms | 401 ms | 403 ms | median | 4 |
| <a id="format-success-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>format-success | 0.969 | 0.954 | 0.984 | mean | 509 |
| <a id="in-bytes-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-keygen | 213 kB | 213 kB | 213 kB | mean | 4 |
| <a id="in-bytes-later-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-later | 35.3 kB | 34.3 kB | 36.4 kB | mean | 493 |
| <a id="in-bytes-later-mean-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-later-mean | 35.2 kB | 34.3 kB | 36.2 kB | mean | 493 |
| <a id="in-bytes-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-offline | 1.27 kB | 1.19 kB | 1.36 kB | mean | 493 |
| <a id="in-bytes-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-online | 34 kB | 33.1 kB | 35 kB | mean | 493 |
| <a id="in-bytes-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-pool | 156 kB | 156 kB | 156 kB | mean | 4 |
| <a id="rounds-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-keygen | 5 | 5 | 5 | mean | 4 |
| <a id="rounds-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-online | 4.85 | 4.65 | 5.07 | mean | 493 |
| <a id="rounds-online-p90-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-online-p90 | 6 | 4 | 17 | p90 | 493 |
| <a id="rounds-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-pool | 37 | 37 | 37 | mean | 4 |
| <a id="runs-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>runs-keygen | 1 | 1 | 1 | mean | 4 |
| <a id="store-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store | 152 kB | 152 kB | 152 kB | mean | 4 |
| <a id="store-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store-pool | 2.34 MB | 2.34 MB | 2.34 MB | mean | 4 |
| <a id="store-stock-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store-stock | 187 kB | 187 kB | 187 kB | mean | 4 |
| <a id="verify-bytes-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall | 55.8 ms | 55.3 ms | 56.4 ms | median | 493 |
| <a id="wall-first-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-first | 467 ms | 466 ms | 469 ms | median | 4 |
| <a id="wall-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-keygen | 933 ms | 929 ms | 935 ms | median | 4 |
| <a id="wall-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-offline | 21.4 ms | 21.1 ms | 21.8 ms | median | 493 |
| <a id="wall-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-online | 34.5 ms | 34.2 ms | 34.7 ms | median | 493 |
| <a id="wall-online-p90-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-online-p90 | 35.5 ms | 31 ms | 118 ms | p90 | 493 |

<a id="t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>

## t = 9, n = 13, f = 4, active = 7, block = 6, pool = 1002, stock = 2, coins = engine, keygen = run, ahead = no, form = late

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>accept | 0.217 | 0.211 | 0.231 | mean | 4008 |
| <a id="attempts-used-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>attempts-used | 7.89 | 7.37 | 8.49 | mean | 508 |
| <a id="blocks-refused-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>blocks-refused | 0 | 0 | 0 | mean | 508 |
| <a id="bytes-first-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-first | 76.9 kB | 76.9 kB | 76.9 kB | mean | 4 |
| <a id="bytes-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-keygen | 63.9 kB | 63.9 kB | 63.9 kB | mean | 4 |
| <a id="bytes-later-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-later | 18.7 kB | 17.8 kB | 19.8 kB | mean | 508 |
| <a id="bytes-later-mean-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-later-mean | 18.5 kB | 17.6 kB | 19.6 kB | mean | 508 |
| <a id="bytes-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-offline | 11.8 kB | 11.2 kB | 12.6 kB | mean | 508 |
| <a id="bytes-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-online | 7.14 kB | 6.49 kB | 7.94 kB | mean | 508 |
| <a id="bytes-online-on-turn-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-online-on-turn | 8.68 kB | 8.04 kB | 9.45 kB | mean | 508 |
| <a id="bytes-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-pool | 46.1 kB | 46.1 kB | 46.1 kB | mean | 4 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-keygen | 2.75 MB | 2.75 MB | 2.75 MB | mean | 4 |
| <a id="coordinator-bytes-later-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-later | 320 kB | 308 kB | 332 kB | mean | 508 |
| <a id="coordinator-bytes-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-offline | 11.1 kB | 10.3 kB | 11.9 kB | mean | 508 |
| <a id="coordinator-bytes-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-online | 309 kB | 298 kB | 320 kB | mean | 508 |
| <a id="cpu-coordinator-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator | 1.99 ms | 1.92 ms | 2.05 ms | median | 508 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-keygen | 51.1 ms | 51.1 ms | 51.2 ms | median | 4 |
| <a id="cpu-coordinator-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-offline | 279 µs | 270 µs | 290 µs | median | 508 |
| <a id="cpu-coordinator-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-online | 1.7 ms | 1.65 ms | 1.76 ms | median | 508 |
| <a id="cpu-party-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party | 45.5 ms | 43.7 ms | 47.2 ms | median | 508 |
| <a id="cpu-party-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-keygen | 866 ms | 863 ms | 873 ms | median | 4 |
| <a id="cpu-party-mean-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean | 45.3 ms | 43.6 ms | 46.9 ms | median | 508 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-keygen | 851 ms | 850 ms | 853 ms | median | 4 |
| <a id="cpu-party-mean-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-offline | 16.8 ms | 16.1 ms | 17.6 ms | median | 508 |
| <a id="cpu-party-mean-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-online | 28.3 ms | 27.6 ms | 29.1 ms | median | 508 |
| <a id="cpu-party-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-offline | 17.1 ms | 16.3 ms | 17.9 ms | median | 508 |
| <a id="cpu-party-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-online | 28.4 ms | 27.7 ms | 29.3 ms | median | 508 |
| <a id="cpu-party-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-pool | 424 ms | 423 ms | 425 ms | median | 4 |
| <a id="format-success-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>format-success | 0.969 | 0.952 | 0.986 | mean | 524 |
| <a id="in-bytes-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-keygen | 213 kB | 213 kB | 213 kB | mean | 4 |
| <a id="in-bytes-later-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-later | 35.6 kB | 34.3 kB | 37 kB | mean | 508 |
| <a id="in-bytes-later-mean-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-later-mean | 35.5 kB | 34.2 kB | 36.8 kB | mean | 508 |
| <a id="in-bytes-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-offline | 1.23 kB | 1.15 kB | 1.32 kB | mean | 508 |
| <a id="in-bytes-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-online | 34.4 kB | 33.2 kB | 35.6 kB | mean | 508 |
| <a id="in-bytes-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-pool | 156 kB | 156 kB | 156 kB | mean | 4 |
| <a id="rounds-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-keygen | 5 | 5 | 5 | mean | 4 |
| <a id="rounds-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-online | 4.76 | 4.51 | 5.03 | mean | 508 |
| <a id="rounds-online-p90-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-online-p90 | 6 | 4 | 16 | p90 | 508 |
| <a id="rounds-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-pool | 38 | 38 | 38 | mean | 4 |
| <a id="runs-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>runs-keygen | 1 | 1 | 1 | mean | 4 |
| <a id="store-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store | 152 kB | 152 kB | 152 kB | mean | 4 |
| <a id="store-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store-pool | 2.44 MB | 2.44 MB | 2.44 MB | mean | 4 |
| <a id="store-stock-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store-stock | 189 kB | 189 kB | 189 kB | mean | 4 |
| <a id="verify-bytes-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall | 56 ms | 53.8 ms | 58.1 ms | median | 508 |
| <a id="wall-first-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-first | 491 ms | 489 ms | 491 ms | median | 4 |
| <a id="wall-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-keygen | 928 ms | 926 ms | 933 ms | median | 4 |
| <a id="wall-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-offline | 21.5 ms | 20.6 ms | 22.4 ms | median | 508 |
| <a id="wall-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-online | 34.3 ms | 33.3 ms | 35.3 ms | median | 508 |
| <a id="wall-online-p90-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-online-p90 | 35.6 ms | 31.2 ms | 126 ms | p90 | 508 |

<a id="t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>

## t = 9, n = 13, f = 4, active = 7, block = 6, pool = 1002, stock = 2, coins = engine, keygen = run, ahead = no

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>accept | 0.21 | 0.201 | 0.22 | mean | 4008 |
| <a id="attempts-used-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>attempts-used | 8.21 | 7.89 | 8.42 | mean | 488 |
| <a id="blocks-refused-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 488 |
| <a id="bytes-first-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-first | 76.1 kB | 76.1 kB | 76.2 kB | mean | 4 |
| <a id="bytes-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-keygen | 63.5 kB | 63.5 kB | 63.5 kB | mean | 4 |
| <a id="bytes-later-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-later | 18.8 kB | 18.3 kB | 19.3 kB | mean | 488 |
| <a id="bytes-later-mean-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-later-mean | 18.6 kB | 18 kB | 19.1 kB | mean | 488 |
| <a id="bytes-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-offline | 11.9 kB | 11.5 kB | 12.3 kB | mean | 488 |
| <a id="bytes-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-online | 7.2 kB | 7.05 kB | 7.51 kB | mean | 488 |
| <a id="bytes-online-on-turn-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-online-on-turn | 8.85 kB | 8.65 kB | 9.07 kB | mean | 488 |
| <a id="bytes-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-pool | 45.8 kB | 45.8 kB | 45.8 kB | mean | 4 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-keygen | 2.75 MB | 2.75 MB | 2.75 MB | mean | 4 |
| <a id="coordinator-bytes-later-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-later | 319 kB | 312 kB | 328 kB | mean | 488 |
| <a id="coordinator-bytes-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-offline | 11.5 kB | 11.1 kB | 11.8 kB | mean | 488 |
| <a id="coordinator-bytes-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-online | 308 kB | 301 kB | 316 kB | mean | 488 |
| <a id="cpu-coordinator-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator | 1.81 ms | 1.79 ms | 1.82 ms | median | 488 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-keygen | 49.5 ms | 49.5 ms | 49.6 ms | median | 4 |
| <a id="cpu-coordinator-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-offline | 285 µs | 280 µs | 289 µs | median | 488 |
| <a id="cpu-coordinator-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-online | 1.52 ms | 1.51 ms | 1.54 ms | median | 488 |
| <a id="cpu-party-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party | 46.1 ms | 45.7 ms | 46.5 ms | median | 488 |
| <a id="cpu-party-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-keygen | 847 ms | 844 ms | 849 ms | median | 4 |
| <a id="cpu-party-load-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-load | 171 ms | 171 ms | 172 ms | median | 4 |
| <a id="cpu-party-mean-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean | 45.9 ms | 45.5 ms | 46.3 ms | median | 488 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-keygen | 835 ms | 834 ms | 835 ms | median | 4 |
| <a id="cpu-party-mean-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-offline | 16.8 ms | 16.6 ms | 16.9 ms | median | 488 |
| <a id="cpu-party-mean-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-online | 29.1 ms | 28.9 ms | 29.3 ms | median | 488 |
| <a id="cpu-party-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-offline | 17.1 ms | 16.9 ms | 17.2 ms | median | 488 |
| <a id="cpu-party-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-online | 29.4 ms | 29.2 ms | 29.5 ms | median | 488 |
| <a id="cpu-party-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-pool | 400 ms | 399 ms | 401 ms | median | 4 |
| <a id="format-success-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>format-success | 0.957 | 0.93 | 0.976 | mean | 510 |
| <a id="in-bytes-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-keygen | 213 kB | 213 kB | 213 kB | mean | 4 |
| <a id="in-bytes-later-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-later | 35.6 kB | 34.7 kB | 36.6 kB | mean | 488 |
| <a id="in-bytes-later-mean-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-later-mean | 35.5 kB | 34.6 kB | 36.5 kB | mean | 488 |
| <a id="in-bytes-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-offline | 1.28 kB | 1.23 kB | 1.31 kB | mean | 488 |
| <a id="in-bytes-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-online | 34.3 kB | 33.5 kB | 35.3 kB | mean | 488 |
| <a id="in-bytes-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-pool | 156 kB | 156 kB | 156 kB | mean | 4 |
| <a id="rounds-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 4 |
| <a id="rounds-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-online | 4.95 | 4.8 | 5.06 | mean | 488 |
| <a id="rounds-online-p90-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-online-p90 | 6.6 | 4 | 20 | p90 | 488 |
| <a id="rounds-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 4 |
| <a id="runs-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 4 |
| <a id="store-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>store | 152 kB | 152 kB | 152 kB | mean | 4 |
| <a id="store-pool-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>store-pool | 2.33 MB | 2.33 MB | 2.33 MB | mean | 4 |
| <a id="store-stock-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>store-stock | 187 kB | 187 kB | 187 kB | mean | 4 |
| <a id="verify-bytes-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>verify-bytes-first | 71.7 kB | 71.7 kB | 71.7 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 992 |
| <a id="verify-time-first-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>verify-time-first | 58.1 ms | 58.1 ms | 58.2 ms | median | 31 |
| <a id="wall-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall | 56.3 ms | 55.9 ms | 56.8 ms | median | 488 |
| <a id="wall-first-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-first | 467 ms | 466 ms | 468 ms | median | 4 |
| <a id="wall-keygen-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-keygen | 902 ms | 900 ms | 904 ms | median | 4 |
| <a id="wall-offline-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-offline | 21.2 ms | 20.9 ms | 21.4 ms | median | 488 |
| <a id="wall-online-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-online | 35.2 ms | 34.9 ms | 35.4 ms | median | 488 |
| <a id="wall-online-p90-t9-n13-f4-active7-block6-pool1002-stock2-coins-engine-keygen-run-ahead-no"></a>wall-online-p90 | 41 ms | 30.8 ms | 135 ms | p90 | 488 |

<a id="t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>

## t = 13, n = 19, f = 6, active = 13, block = 7, pool = 1001, stock = 2, coins = engine, keygen = run, ahead = no, form = bound

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>accept | 0.191 | 0.188 | 0.195 | mean | 4004 |
| <a id="attempts-used-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>attempts-used | 9.74 | 9.53 | 9.96 | mean | 411 |
| <a id="blocks-refused-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>blocks-refused | 0 | 0 | 0 | mean | 411 |
| <a id="bytes-first-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-first | 83.8 kB | 83.8 kB | 83.8 kB | mean | 2 |
| <a id="bytes-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-keygen | 613 kB | 613 kB | 613 kB | mean | 2 |
| <a id="bytes-later-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-later | 28.1 kB | 27.5 kB | 28.7 kB | mean | 411 |
| <a id="bytes-later-mean-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-later-mean | 28.1 kB | 27.5 kB | 28.7 kB | mean | 411 |
| <a id="bytes-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-offline | 17.8 kB | 17.8 kB | 17.9 kB | mean | 411 |
| <a id="bytes-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-online | 10.3 kB | 9.78 kB | 10.8 kB | mean | 411 |
| <a id="bytes-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-pool | 48.8 kB | 48.8 kB | 48.8 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-keygen | 14.9 MB | 14.9 MB | 14.9 MB | mean | 2 |
| <a id="coordinator-bytes-later-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-later | 848 kB | 833 kB | 863 kB | mean | 411 |
| <a id="coordinator-bytes-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-offline | 20.5 kB | 20.1 kB | 20.9 kB | mean | 411 |
| <a id="coordinator-bytes-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-online | 827 kB | 813 kB | 842 kB | mean | 411 |
| <a id="cpu-coordinator-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator | 3.47 ms | 3.44 ms | 3.5 ms | median | 411 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-keygen | 87.4 ms | 87.2 ms | 87.7 ms | median | 2 |
| <a id="cpu-coordinator-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-offline | 582 µs | 580 µs | 583 µs | median | 411 |
| <a id="cpu-coordinator-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-online | 2.89 ms | 2.85 ms | 2.92 ms | median | 411 |
| <a id="cpu-party-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party | 130 ms | 129 ms | 131 ms | median | 411 |
| <a id="cpu-party-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-keygen | 14.6 s | 14.6 s | 14.6 s | median | 2 |
| <a id="cpu-party-mean-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean | 129 ms | 128 ms | 130 ms | median | 411 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-keygen | 14.5 s | 14.5 s | 14.5 s | median | 2 |
| <a id="cpu-party-mean-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-offline | 32.3 ms | 32.1 ms | 32.4 ms | median | 411 |
| <a id="cpu-party-mean-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-online | 96.4 ms | 95.4 ms | 97.3 ms | median | 411 |
| <a id="cpu-party-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-offline | 32.8 ms | 32.6 ms | 33 ms | median | 411 |
| <a id="cpu-party-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-online | 97.8 ms | 96.8 ms | 98.7 ms | median | 411 |
| <a id="cpu-party-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-pool | 1.19 s | 1.19 s | 1.2 s | median | 2 |
| <a id="format-success-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>format-success | 0.924 | 0.909 | 0.938 | mean | 445 |
| <a id="in-bytes-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-keygen | 800 kB | 800 kB | 800 kB | mean | 2 |
| <a id="in-bytes-later-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-later | 65.2 kB | 64.1 kB | 66.4 kB | mean | 411 |
| <a id="in-bytes-later-mean-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-later-mean | 65.2 kB | 64.1 kB | 66.4 kB | mean | 411 |
| <a id="in-bytes-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-offline | 1.58 kB | 1.54 kB | 1.61 kB | mean | 411 |
| <a id="in-bytes-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-online | 63.6 kB | 62.6 kB | 64.8 kB | mean | 411 |
| <a id="in-bytes-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-pool | 162 kB | 162 kB | 162 kB | mean | 2 |
| <a id="rounds-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-keygen | 5 | 5 | 5 | mean | 2 |
| <a id="rounds-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-online | 5.06 | 4.94 | 5.18 | mean | 411 |
| <a id="rounds-online-p90-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-online-p90 | 8 | 4 | 20 | p90 | 411 |
| <a id="rounds-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-pool | 37 | 37 | 37 | mean | 2 |
| <a id="runs-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>runs-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="store-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store | 769 kB | 769 kB | 769 kB | mean | 2 |
| <a id="store-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store-pool | 2.35 MB | 2.35 MB | 2.35 MB | mean | 2 |
| <a id="store-stock-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store-stock | 218 kB | 218 kB | 218 kB | mean | 4 |
| <a id="verify-bytes-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>verify-time | 201 µs | 200 µs | 202 µs | median | 992 |
| <a id="wall-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall | 135 ms | 134 ms | 136 ms | median | 411 |
| <a id="wall-first-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-first | 1.34 s | 1.34 s | 1.34 s | median | 2 |
| <a id="wall-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-keygen | 14.7 s | 14.7 s | 14.7 s | median | 2 |
| <a id="wall-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-offline | 33.8 ms | 33.6 ms | 34 ms | median | 411 |
| <a id="wall-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-online | 101 ms | 100 ms | 102 ms | median | 411 |
| <a id="wall-online-p90-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-online-p90 | 119 ms | 90.2 ms | 332 ms | p90 | 411 |

<a id="t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>

## t = 13, n = 19, f = 6, active = 13, block = 7, pool = 1001, stock = 2, coins = engine, keygen = run, ahead = no, form = late

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>accept | 0.188 | 0.18 | 0.196 | mean | 4004 |
| <a id="attempts-used-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>attempts-used | 9.74 | 9.62 | 9.86 | mean | 411 |
| <a id="blocks-refused-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>blocks-refused | 0 | 0 | 0 | mean | 411 |
| <a id="bytes-first-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-first | 84.3 kB | 84.3 kB | 84.3 kB | mean | 2 |
| <a id="bytes-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-keygen | 613 kB | 613 kB | 613 kB | mean | 2 |
| <a id="bytes-later-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-later | 28.1 kB | 28 kB | 28.2 kB | mean | 411 |
| <a id="bytes-later-mean-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-later-mean | 28.1 kB | 28 kB | 28.2 kB | mean | 411 |
| <a id="bytes-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-offline | 17.8 kB | 17.7 kB | 17.8 kB | mean | 411 |
| <a id="bytes-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-online | 10.3 kB | 10.2 kB | 10.3 kB | mean | 411 |
| <a id="bytes-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-pool | 49.2 kB | 49.2 kB | 49.2 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-keygen | 14.9 MB | 14.9 MB | 14.9 MB | mean | 2 |
| <a id="coordinator-bytes-later-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-later | 858 kB | 853 kB | 863 kB | mean | 411 |
| <a id="coordinator-bytes-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-offline | 20.5 kB | 20.2 kB | 20.7 kB | mean | 411 |
| <a id="coordinator-bytes-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-online | 837 kB | 832 kB | 843 kB | mean | 411 |
| <a id="cpu-coordinator-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator | 3.45 ms | 3.44 ms | 3.45 ms | median | 411 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-keygen | 87.8 ms | 87.2 ms | 88.4 ms | median | 2 |
| <a id="cpu-coordinator-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-offline | 574 µs | 572 µs | 576 µs | median | 411 |
| <a id="cpu-coordinator-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-online | 2.87 ms | 2.87 ms | 2.87 ms | median | 411 |
| <a id="cpu-party-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party | 131 ms | 131 ms | 131 ms | median | 411 |
| <a id="cpu-party-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-keygen | 14.6 s | 14.6 s | 14.6 s | median | 2 |
| <a id="cpu-party-mean-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean | 130 ms | 130 ms | 131 ms | median | 411 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-keygen | 14.5 s | 14.5 s | 14.5 s | median | 2 |
| <a id="cpu-party-mean-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-offline | 33.8 ms | 33.7 ms | 33.9 ms | median | 411 |
| <a id="cpu-party-mean-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-online | 96.4 ms | 95.9 ms | 96.9 ms | median | 411 |
| <a id="cpu-party-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-offline | 34.3 ms | 34.2 ms | 34.4 ms | median | 411 |
| <a id="cpu-party-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-online | 96.8 ms | 96.4 ms | 97.3 ms | median | 411 |
| <a id="cpu-party-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-pool | 1.27 s | 1.26 s | 1.27 s | median | 2 |
| <a id="format-success-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>format-success | 0.943 | 0.929 | 0.958 | mean | 436 |
| <a id="in-bytes-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-keygen | 800 kB | 800 kB | 800 kB | mean | 2 |
| <a id="in-bytes-later-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-later | 66 kB | 65.6 kB | 66.4 kB | mean | 411 |
| <a id="in-bytes-later-mean-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-later-mean | 66 kB | 65.6 kB | 66.4 kB | mean | 411 |
| <a id="in-bytes-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-offline | 1.58 kB | 1.56 kB | 1.6 kB | mean | 411 |
| <a id="in-bytes-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-online | 64.4 kB | 64 kB | 64.8 kB | mean | 411 |
| <a id="in-bytes-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-pool | 162 kB | 162 kB | 162 kB | mean | 2 |
| <a id="rounds-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-keygen | 5 | 5 | 5 | mean | 2 |
| <a id="rounds-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-online | 5.01 | 5 | 5.03 | mean | 411 |
| <a id="rounds-online-p90-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-online-p90 | 8 | 4 | 18 | p90 | 411 |
| <a id="rounds-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-pool | 38 | 38 | 38 | mean | 2 |
| <a id="runs-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>runs-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="store-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store | 769 kB | 769 kB | 769 kB | mean | 2 |
| <a id="store-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store-pool | 2.46 MB | 2.46 MB | 2.46 MB | mean | 2 |
| <a id="store-stock-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store-stock | 220 kB | 220 kB | 220 kB | mean | 4 |
| <a id="verify-bytes-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="wall-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall | 136 ms | 136 ms | 136 ms | median | 411 |
| <a id="wall-first-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-first | 1.42 s | 1.42 s | 1.43 s | median | 2 |
| <a id="wall-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-keygen | 14.7 s | 14.7 s | 14.7 s | median | 2 |
| <a id="wall-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-offline | 35.4 ms | 35.2 ms | 35.5 ms | median | 411 |
| <a id="wall-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-online | 100 ms | 100 ms | 101 ms | median | 411 |
| <a id="wall-online-p90-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-online-p90 | 119 ms | 90.9 ms | 398 ms | p90 | 411 |

<a id="t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>

## t = 13, n = 19, f = 6, active = 13, block = 7, pool = 1001, stock = 2, coins = engine, keygen = run, ahead = no

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>accept | 0.185 | 0.18 | 0.19 | mean | 4004 |
| <a id="attempts-used-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>attempts-used | 10 | 9.58 | 10.5 | mean | 400 |
| <a id="blocks-refused-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 400 |
| <a id="bytes-first-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-first | 83 kB | 83 kB | 83 kB | mean | 2 |
| <a id="bytes-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-keygen | 612 kB | 612 kB | 612 kB | mean | 2 |
| <a id="bytes-later-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-later | 27.5 kB | 26.5 kB | 28.6 kB | mean | 400 |
| <a id="bytes-later-mean-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-later-mean | 27.5 kB | 26.5 kB | 28.6 kB | mean | 400 |
| <a id="bytes-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-offline | 18.3 kB | 18 kB | 18.6 kB | mean | 400 |
| <a id="bytes-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-online | 9.25 kB | 8.55 kB | 10 kB | mean | 400 |
| <a id="bytes-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-pool | 48.8 kB | 48.8 kB | 48.8 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-keygen | 14.9 MB | 14.9 MB | 14.9 MB | mean | 2 |
| <a id="coordinator-bytes-later-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-later | 844 kB | 822 kB | 869 kB | mean | 400 |
| <a id="coordinator-bytes-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-offline | 21.1 kB | 20.1 kB | 22 kB | mean | 400 |
| <a id="coordinator-bytes-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-online | 823 kB | 801 kB | 847 kB | mean | 400 |
| <a id="cpu-coordinator-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator | 2.92 ms | 2.87 ms | 2.96 ms | median | 400 |
| <a id="cpu-coordinator-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-keygen | 66.3 ms | 65.6 ms | 67.1 ms | median | 2 |
| <a id="cpu-coordinator-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-offline | 593 µs | 587 µs | 598 µs | median | 400 |
| <a id="cpu-coordinator-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-online | 2.33 ms | 2.29 ms | 2.37 ms | median | 400 |
| <a id="cpu-party-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party | 129 ms | 127 ms | 130 ms | median | 400 |
| <a id="cpu-party-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-keygen | 14.2 s | 14.1 s | 14.2 s | median | 2 |
| <a id="cpu-party-load-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-load | 2.9 s | 2.9 s | 2.9 s | median | 2 |
| <a id="cpu-party-mean-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean | 128 ms | 126 ms | 130 ms | median | 400 |
| <a id="cpu-party-mean-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-keygen | 14.1 s | 14.1 s | 14.1 s | median | 2 |
| <a id="cpu-party-mean-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-offline | 33.6 ms | 33.1 ms | 34 ms | median | 400 |
| <a id="cpu-party-mean-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-online | 94.6 ms | 93.3 ms | 95.9 ms | median | 400 |
| <a id="cpu-party-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-offline | 33.8 ms | 33.4 ms | 34.3 ms | median | 400 |
| <a id="cpu-party-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-online | 95 ms | 93.7 ms | 96.3 ms | median | 400 |
| <a id="cpu-party-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-pool | 1.22 s | 1.21 s | 1.22 s | median | 2 |
| <a id="format-success-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>format-success | 0.941 | 0.923 | 0.959 | mean | 425 |
| <a id="in-bytes-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-keygen | 800 kB | 800 kB | 800 kB | mean | 2 |
| <a id="in-bytes-later-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-later | 65 kB | 63.2 kB | 66.9 kB | mean | 400 |
| <a id="in-bytes-later-mean-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-later-mean | 65 kB | 63.2 kB | 66.9 kB | mean | 400 |
| <a id="in-bytes-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-offline | 1.62 kB | 1.55 kB | 1.7 kB | mean | 400 |
| <a id="in-bytes-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-online | 63.3 kB | 61.6 kB | 65.2 kB | mean | 400 |
| <a id="in-bytes-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-pool | 162 kB | 162 kB | 162 kB | mean | 2 |
| <a id="rounds-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 2 |
| <a id="rounds-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-online | 5.1 | 4.89 | 5.32 | mean | 400 |
| <a id="rounds-online-p90-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-online-p90 | 8 | 4 | 20 | p90 | 400 |
| <a id="rounds-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 2 |
| <a id="runs-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 2 |
| <a id="store-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>store | 769 kB | 769 kB | 769 kB | mean | 2 |
| <a id="store-pool-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>store-pool | 2.34 MB | 2.34 MB | 2.34 MB | mean | 2 |
| <a id="store-stock-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>store-stock | 218 kB | 218 kB | 218 kB | mean | 4 |
| <a id="verify-bytes-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>verify-bytes-first | 99.4 kB | 99.4 kB | 99.4 kB | mean | 1 |
| <a id="verify-time-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="verify-time-first-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>verify-time-first | 59.6 ms | 59.6 ms | 59.7 ms | median | 31 |
| <a id="wall-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>wall | 133 ms | 131 ms | 135 ms | median | 400 |
| <a id="wall-first-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>wall-first | 1.38 s | 1.38 s | 1.39 s | median | 2 |
| <a id="wall-keygen-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>wall-keygen | 14.2 s | 14.2 s | 14.3 s | median | 2 |
| <a id="wall-offline-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>wall-offline | 35.3 ms | 34.8 ms | 35.8 ms | median | 400 |
| <a id="wall-online-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>wall-online | 97.8 ms | 96.5 ms | 99.2 ms | median | 400 |
| <a id="wall-online-p90-t13-n19-f6-active13-block7-pool1001-stock2-coins-engine-keygen-run-ahead-no"></a>wall-online-p90 | 116 ms | 88.4 ms | 306 ms | p90 | 400 |

<a id="t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>

## t = 17, n = 25, f = 8, active = 17, block = 10, pool = 1000, stock = 2, coins = engine, keygen = run, ahead = no, form = bound

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>accept | 0.124 | 0.124 | 0.124 | mean | 4000 |
| <a id="attempts-used-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>attempts-used | 14.1 | 14.1 | 14.1 | mean | 283 |
| <a id="blocks-refused-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>blocks-refused | 0 | 0 | 0 | mean | 283 |
| <a id="bytes-first-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-first | 99.2 kB | 99.2 kB | 99.2 kB | mean | 1 |
| <a id="bytes-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-keygen | 21.6 MB | 21.6 MB | 21.6 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-later | 37.1 kB | 37.1 kB | 37.1 kB | mean | 283 |
| <a id="bytes-later-mean-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-later-mean | 37.1 kB | 37.1 kB | 37.1 kB | mean | 283 |
| <a id="bytes-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-offline | 25.6 kB | 25.6 kB | 25.6 kB | mean | 283 |
| <a id="bytes-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-online | 11.6 kB | 11.6 kB | 11.6 kB | mean | 283 |
| <a id="bytes-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>bytes-pool | 51.6 kB | 51.6 kB | 51.6 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-keygen | 532 MB | 532 MB | 532 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-later | 1.54 MB | 1.54 MB | 1.54 MB | mean | 283 |
| <a id="coordinator-bytes-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-offline | 39.6 kB | 39.6 kB | 39.6 kB | mean | 283 |
| <a id="coordinator-bytes-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>coordinator-bytes-online | 1.5 MB | 1.5 MB | 1.5 MB | mean | 283 |
| <a id="cpu-coordinator-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator | 5.16 ms | 5.16 ms | 5.16 ms | median | 283 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-keygen | 2.57 s | 2.57 s | 2.57 s | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-offline | 1.05 ms | 1.05 ms | 1.05 ms | median | 283 |
| <a id="cpu-coordinator-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-coordinator-online | 4.11 ms | 4.11 ms | 4.11 ms | median | 283 |
| <a id="cpu-party-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party | 1.09 s | 1.09 s | 1.09 s | median | 283 |
| <a id="cpu-party-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-keygen | 618 s | 618 s | 618 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean | 1.06 s | 1.06 s | 1.06 s | median | 283 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-keygen | 610 s | 610 s | 610 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-offline | 164 ms | 164 ms | 164 ms | median | 283 |
| <a id="cpu-party-mean-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-mean-online | 894 ms | 894 ms | 894 ms | median | 283 |
| <a id="cpu-party-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-offline | 166 ms | 166 ms | 166 ms | median | 283 |
| <a id="cpu-party-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-online | 924 ms | 924 ms | 924 ms | median | 283 |
| <a id="cpu-party-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>cpu-party-pool | 9.09 s | 9.09 s | 9.09 s | median | 1 |
| <a id="format-success-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>format-success | 0.946 | 0.946 | 0.946 | mean | 299 |
| <a id="in-bytes-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-keygen | 21.3 MB | 21.3 MB | 21.3 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-later | 90.3 kB | 90.3 kB | 90.3 kB | mean | 283 |
| <a id="in-bytes-later-mean-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-later-mean | 90.3 kB | 90.3 kB | 90.3 kB | mean | 283 |
| <a id="in-bytes-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-offline | 2.33 kB | 2.33 kB | 2.33 kB | mean | 283 |
| <a id="in-bytes-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-online | 88 kB | 88 kB | 88 kB | mean | 283 |
| <a id="in-bytes-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>in-bytes-pool | 165 kB | 165 kB | 165 kB | mean | 1 |
| <a id="rounds-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-online | 5.06 | 5.06 | 5.06 | mean | 283 |
| <a id="rounds-online-p90-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-online-p90 | 6 | 4 | 23 | p90 | 283 |
| <a id="rounds-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>rounds-pool | 37 | 37 | 37 | mean | 1 |
| <a id="runs-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store | 23.8 MB | 23.8 MB | 23.8 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store-pool | 1.96 MB | 1.96 MB | 1.96 MB | mean | 1 |
| <a id="store-stock-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>store-stock | 312 kB | 312 kB | 312 kB | mean | 4 |
| <a id="verify-bytes-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall | 1.11 s | 1.11 s | 1.11 s | median | 283 |
| <a id="wall-first-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-first | 10.2 s | 10.2 s | 10.2 s | median | 1 |
| <a id="wall-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-keygen | 622 s | 622 s | 622 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-offline | 169 ms | 169 ms | 169 ms | median | 283 |
| <a id="wall-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-online | 938 ms | 938 ms | 938 ms | median | 283 |
| <a id="wall-online-p90-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-bound"></a>wall-online-p90 | 914 ms | 886 ms | 2.66 s | p90 | 283 |

<a id="t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>

## t = 17, n = 25, f = 8, active = 17, block = 10, pool = 1000, stock = 2, coins = engine, keygen = run, ahead = no, form = late

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>accept | 0.136 | 0.136 | 0.136 | mean | 4000 |
| <a id="attempts-used-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>attempts-used | 14 | 14 | 14 | mean | 286 |
| <a id="blocks-refused-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>blocks-refused | 0 | 0 | 0 | mean | 286 |
| <a id="bytes-first-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-first | 99.3 kB | 99.3 kB | 99.3 kB | mean | 1 |
| <a id="bytes-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-keygen | 21.6 MB | 21.6 MB | 21.6 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-later | 37.1 kB | 37.1 kB | 37.1 kB | mean | 286 |
| <a id="bytes-later-mean-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-later-mean | 37.1 kB | 37.1 kB | 37.1 kB | mean | 286 |
| <a id="bytes-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-offline | 25.1 kB | 25.1 kB | 25.1 kB | mean | 286 |
| <a id="bytes-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-online | 12 kB | 12 kB | 12 kB | mean | 286 |
| <a id="bytes-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>bytes-pool | 52.1 kB | 52.1 kB | 52.1 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-keygen | 532 MB | 532 MB | 532 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-later | 1.58 MB | 1.58 MB | 1.58 MB | mean | 286 |
| <a id="coordinator-bytes-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-offline | 39.2 kB | 39.2 kB | 39.2 kB | mean | 286 |
| <a id="coordinator-bytes-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>coordinator-bytes-online | 1.55 MB | 1.55 MB | 1.55 MB | mean | 286 |
| <a id="cpu-coordinator-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator | 5.15 ms | 5.15 ms | 5.15 ms | median | 286 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-keygen | 2.58 s | 2.58 s | 2.58 s | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-offline | 1.03 ms | 1.03 ms | 1.03 ms | median | 286 |
| <a id="cpu-coordinator-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-coordinator-online | 4.12 ms | 4.12 ms | 4.12 ms | median | 286 |
| <a id="cpu-party-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party | 1.17 s | 1.17 s | 1.17 s | median | 286 |
| <a id="cpu-party-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-keygen | 610 s | 610 s | 610 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean | 1.11 s | 1.11 s | 1.11 s | median | 286 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-keygen | 604 s | 604 s | 604 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-offline | 169 ms | 169 ms | 169 ms | median | 286 |
| <a id="cpu-party-mean-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-mean-online | 937 ms | 937 ms | 937 ms | median | 286 |
| <a id="cpu-party-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-offline | 171 ms | 171 ms | 171 ms | median | 286 |
| <a id="cpu-party-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-online | 996 ms | 996 ms | 996 ms | median | 286 |
| <a id="cpu-party-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>cpu-party-pool | 9.44 s | 9.44 s | 9.44 s | median | 1 |
| <a id="format-success-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>format-success | 0.932 | 0.932 | 0.932 | mean | 307 |
| <a id="in-bytes-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-keygen | 21.3 MB | 21.3 MB | 21.3 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-later | 93.2 kB | 93.2 kB | 93.2 kB | mean | 286 |
| <a id="in-bytes-later-mean-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-later-mean | 93.2 kB | 93.2 kB | 93.2 kB | mean | 286 |
| <a id="in-bytes-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-offline | 2.31 kB | 2.31 kB | 2.31 kB | mean | 286 |
| <a id="in-bytes-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-online | 90.9 kB | 90.9 kB | 90.9 kB | mean | 286 |
| <a id="in-bytes-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>in-bytes-pool | 165 kB | 165 kB | 165 kB | mean | 1 |
| <a id="rounds-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-online | 5.08 | 5.08 | 5.08 | mean | 286 |
| <a id="rounds-online-p90-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-online-p90 | 8 | 4 | 19 | p90 | 286 |
| <a id="rounds-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>rounds-pool | 38 | 38 | 38 | mean | 1 |
| <a id="runs-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store | 23.8 MB | 23.8 MB | 23.8 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store-pool | 2.04 MB | 2.04 MB | 2.04 MB | mean | 1 |
| <a id="store-stock-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>store-stock | 315 kB | 315 kB | 315 kB | mean | 4 |
| <a id="verify-bytes-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="wall-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall | 1.18 s | 1.18 s | 1.18 s | median | 286 |
| <a id="wall-first-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-first | 10.5 s | 10.5 s | 10.5 s | median | 1 |
| <a id="wall-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-keygen | 613 s | 613 s | 613 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-offline | 174 ms | 174 ms | 174 ms | median | 286 |
| <a id="wall-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-online | 1 s | 1 s | 1 s | median | 286 |
| <a id="wall-online-p90-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no-form-late"></a>wall-online-p90 | 975 ms | 927 ms | 2.89 s | p90 | 286 |

<a id="t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>

## t = 17, n = 25, f = 8, active = 17, block = 10, pool = 1000, stock = 2, coins = engine, keygen = run, ahead = no

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>accept | 0.144 | 0.144 | 0.144 | mean | 4000 |
| <a id="attempts-used-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>attempts-used | 13.6 | 13.6 | 13.6 | mean | 295 |
| <a id="blocks-refused-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>blocks-refused | 0 | 0 | 0 | mean | 295 |
| <a id="bytes-first-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-first | 97.6 kB | 97.6 kB | 97.6 kB | mean | 1 |
| <a id="bytes-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-keygen | 21.6 MB | 21.6 MB | 21.6 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-later | 35 kB | 35 kB | 35 kB | mean | 295 |
| <a id="bytes-later-mean-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-later-mean | 35 kB | 35 kB | 35 kB | mean | 295 |
| <a id="bytes-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-offline | 25 kB | 25 kB | 25 kB | mean | 295 |
| <a id="bytes-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-online | 10 kB | 10 kB | 10 kB | mean | 295 |
| <a id="bytes-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>bytes-pool | 51.6 kB | 51.6 kB | 51.6 kB | mean | 1 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-keygen | 532 MB | 532 MB | 532 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-later | 1.55 MB | 1.55 MB | 1.55 MB | mean | 295 |
| <a id="coordinator-bytes-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-offline | 38 kB | 38 kB | 38 kB | mean | 295 |
| <a id="coordinator-bytes-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>coordinator-bytes-online | 1.51 MB | 1.51 MB | 1.51 MB | mean | 295 |
| <a id="cpu-coordinator-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator | 4.28 ms | 4.28 ms | 4.28 ms | median | 295 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-keygen | 1.46 s | 1.46 s | 1.46 s | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-offline | 1.02 ms | 1.02 ms | 1.02 ms | median | 295 |
| <a id="cpu-coordinator-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-coordinator-online | 3.25 ms | 3.25 ms | 3.25 ms | median | 295 |
| <a id="cpu-party-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party | 1.11 s | 1.11 s | 1.11 s | median | 295 |
| <a id="cpu-party-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-keygen | 614 s | 614 s | 614 s | median | 1 |
| <a id="cpu-party-load-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-load | 113 s | 113 s | 113 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean | 1.07 s | 1.07 s | 1.07 s | median | 295 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-keygen | 600 s | 600 s | 600 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-offline | 157 ms | 157 ms | 157 ms | median | 295 |
| <a id="cpu-party-mean-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-mean-online | 915 ms | 915 ms | 915 ms | median | 295 |
| <a id="cpu-party-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-offline | 158 ms | 158 ms | 158 ms | median | 295 |
| <a id="cpu-party-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-online | 949 ms | 949 ms | 949 ms | median | 295 |
| <a id="cpu-party-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>cpu-party-pool | 8.96 s | 8.96 s | 8.96 s | median | 1 |
| <a id="format-success-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>format-success | 0.913 | 0.913 | 0.913 | mean | 323 |
| <a id="in-bytes-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-keygen | 21.3 MB | 21.3 MB | 21.3 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-later | 91.1 kB | 91.1 kB | 91.1 kB | mean | 295 |
| <a id="in-bytes-later-mean-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-later-mean | 91.1 kB | 91.1 kB | 91.1 kB | mean | 295 |
| <a id="in-bytes-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-offline | 2.24 kB | 2.24 kB | 2.24 kB | mean | 295 |
| <a id="in-bytes-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-online | 88.8 kB | 88.8 kB | 88.8 kB | mean | 295 |
| <a id="in-bytes-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>in-bytes-pool | 165 kB | 165 kB | 165 kB | mean | 1 |
| <a id="rounds-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-keygen | 5 | 5 | 5 | mean | 1 |
| <a id="rounds-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-online | 5 | 5 | 5 | mean | 295 |
| <a id="rounds-online-p90-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-online-p90 | 8 | 4 | 14 | p90 | 295 |
| <a id="rounds-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>rounds-pool | 37 | 37 | 37 | mean | 1 |
| <a id="runs-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>runs-keygen | 1 | 1 | 1 | mean | 1 |
| <a id="store-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>store | 23.8 MB | 23.8 MB | 23.8 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>store-pool | 1.96 MB | 1.96 MB | 1.96 MB | mean | 1 |
| <a id="store-stock-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>store-stock | 312 kB | 312 kB | 312 kB | mean | 4 |
| <a id="verify-bytes-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>verify-bytes-first | 127 kB | 127 kB | 127 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="verify-time-first-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>verify-time-first | 61.4 ms | 61.3 ms | 61.5 ms | median | 31 |
| <a id="wall-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>wall | 1.12 s | 1.12 s | 1.12 s | median | 295 |
| <a id="wall-first-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>wall-first | 9.92 s | 9.92 s | 9.92 s | median | 1 |
| <a id="wall-keygen-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>wall-keygen | 616 s | 616 s | 616 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>wall-offline | 161 ms | 161 ms | 161 ms | median | 295 |
| <a id="wall-online-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>wall-online | 957 ms | 957 ms | 957 ms | median | 295 |
| <a id="wall-online-p90-t17-n25-f8-active17-block10-pool1000-stock2-coins-engine-keygen-run-ahead-no"></a>wall-online-p90 | 918 ms | 870 ms | 1.82 s | p90 | 295 |
