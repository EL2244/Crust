# Measured costs: Nunatak on cores

Rows count the steady state. The batch that fills the pool has its own rows, and first signatures come from batches of four attempts. Rows are not scaled: bytes, rounds and times per signature vary with the row attempts-used. At 9 of 25 a row is one run. Rows with guards are those of the sealed form. See the [page](../../ideas/test-opened/nunatak-cores.md), [specification](../../specs/nunatak-cores.md), [nunatak-cores](../../code/nunatak-cores).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *guards*: the sealed form; *stages*: blocks of a core, opened one at a time; *streams*: the generator of long streams; *ahead*: the next attempt starts one round ahead; *slots*: gates that one message carries, with all holders as preparers; *approve*: holders that approve, of whom T sign in turns.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh nunatak-cores turns=yes 2-of-3 3-of-5 5-of-9 3-of-7` | measured, 8 | `3d1360074eed` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh nunatak-cores guards=yes 2-of-3 3-of-5 5-of-9 3-of-7` | measured, 8 | `3d1360074eed` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh nunatak-cores 2-of-3 3-of-5 5-of-9 3-of-7` | measured, 8 | `3d1360074eed` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh nunatak-cores turns=yes 4-of-10 5-of-13` | measured, 8 | `3d1360074eed` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh nunatak-cores guards=yes 4-of-10 5-of-13` | measured, 8 | `3d1360074eed` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh nunatak-cores 4-of-10 5-of-13` | measured, 8 | `3d1360074eed` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh nunatak-cores turns=yes 7-of-13` | measured, 8 | `3d1360074eed` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh nunatak-cores guards=yes 7-of-13 9-of-17` | measured, 8 | `3d1360074eed` |
| <a id="run-9"></a>9 | `taskset -c 0-7 bash code/bench.sh nunatak-cores 7-of-13 9-of-17` | measured, 8 | `3d1360074eed` |
| <a id="run-10"></a>10 | `taskset -c 0-7 bash code/bench.sh nunatak-cores turns=yes 9-of-17 form=coarse` | measured, 8 | `3d1360074eed` |
| <a id="run-11"></a>11 | `taskset -c 0-7 bash code/bench.sh nunatak-cores streams=keccak 9-of-17 form=coarse batches=2 runs=5 firsts=1` | measured, 8 | `3d1360074eed` |
| <a id="run-12"></a>12 | `taskset -c 0-24 bash code/bench.sh nunatak-cores turns=yes 9-of-25 form=coarse runs=1 firsts=1` | measured, 25 | `3d1360074eed` |
| <a id="run-13"></a>13 | `taskset -c 0-24 bash code/bench.sh nunatak-cores guards=yes 9-of-25 form=coarse batches=10 runs=1` | measured, 25 | `3d1360074eed` |
| <a id="run-14"></a>14 | `taskset -c 0-24 bash code/bench.sh nunatak-cores 9-of-25 form=coarse batches=20 runs=1` | measured, 25 | `3d1360074eed` |

<a id="t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>

## t = 2, n = 3, f = 1, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, approve = 3

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>accept | 0.187 | 0.166 | 0.208 | mean | 1300 |
| <a id="attempts-used-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>attempts-used | 6.32 | 5.77 | 6.98 | mean | 243 |
| <a id="bytes-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>bytes-fill | 605 kB | 605 kB | 605 kB | mean | 6 |
| <a id="bytes-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>bytes-keygen | 66.9 kB | 66.9 kB | 66.9 kB | mean | 2 |
| <a id="bytes-later-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>bytes-later | 69.4 kB | 63.1 kB | 77.1 kB | mean | 243 |
| <a id="bytes-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>bytes-offline | 49.7 kB | 45.2 kB | 55.1 kB | mean | 243 |
| <a id="bytes-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>bytes-online | 19.9 kB | 18.2 kB | 22.1 kB | mean | 243 |
| <a id="bytes-online-on-turn-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>bytes-online-on-turn | 29.3 kB | 27 kB | 32.1 kB | mean | 243 |
| <a id="coordinator-bytes-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>coordinator-bytes-fill | 1.67 MB | 1.67 MB | 1.67 MB | mean | 6 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>coordinator-bytes-keygen | 202 kB | 202 kB | 202 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>coordinator-bytes-later | 226 kB | 206 kB | 250 kB | mean | 243 |
| <a id="coordinator-bytes-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>coordinator-bytes-offline | 186 kB | 169 kB | 207 kB | mean | 243 |
| <a id="coordinator-bytes-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>coordinator-bytes-online | 40.2 kB | 37.1 kB | 44 kB | mean | 243 |
| <a id="cores-used-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cores-used | 3.87 | 3.49 | 4.32 | mean | 243 |
| <a id="cpu-coordinator-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-coordinator | 877 µs | 838 µs | 916 µs | median | 243 |
| <a id="cpu-coordinator-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-coordinator-fill | 3.03 ms | 3 ms | 3.06 ms | median | 6 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-coordinator-keygen | 907 µs | 898 µs | 915 µs | median | 2 |
| <a id="cpu-coordinator-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-coordinator-offline | 473 µs | 450 µs | 496 µs | median | 243 |
| <a id="cpu-coordinator-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-coordinator-online | 404 µs | 388 µs | 421 µs | median | 243 |
| <a id="cpu-party-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-party | 9.62 ms | 9.13 ms | 10.1 ms | median | 243 |
| <a id="cpu-party-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-party-fill | 157 ms | 157 ms | 158 ms | median | 6 |
| <a id="cpu-party-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-party-keygen | 4.39 ms | 4.37 ms | 4.41 ms | median | 2 |
| <a id="cpu-party-mean-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-party-mean | 9.53 ms | 9.05 ms | 10 ms | median | 243 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-party-mean-keygen | 4.19 ms | 4.18 ms | 4.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-party-mean-offline | 9.14 ms | 8.68 ms | 9.6 ms | median | 243 |
| <a id="cpu-party-mean-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-party-mean-online | 389 µs | 370 µs | 407 µs | median | 243 |
| <a id="cpu-party-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-party-offline | 9.21 ms | 8.75 ms | 9.68 ms | median | 243 |
| <a id="cpu-party-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>cpu-party-online | 404 µs | 385 µs | 424 µs | median | 243 |
| <a id="in-bytes-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>in-bytes-fill | 659 kB | 659 kB | 659 kB | mean | 6 |
| <a id="in-bytes-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>in-bytes-keygen | 67.2 kB | 67.2 kB | 67.2 kB | mean | 2 |
| <a id="in-bytes-later-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>in-bytes-later | 75.7 kB | 69 kB | 83.8 kB | mean | 243 |
| <a id="in-bytes-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>in-bytes-offline | 62.1 kB | 56.4 kB | 68.9 kB | mean | 243 |
| <a id="in-bytes-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>in-bytes-online | 13.6 kB | 12.6 kB | 14.9 kB | mean | 243 |
| <a id="nonces-used-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>nonces-used | 1.71 | 1.56 | 1.89 | mean | 243 |
| <a id="rounds-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>rounds-fill | 40 | 40 | 40 | mean | 6 |
| <a id="rounds-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>rounds-offline | 39 | 39 | 39 | mean | 48 |
| <a id="rounds-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>rounds-online | 16.6 | 15.3 | 18.2 | mean | 243 |
| <a id="rounds-online-p90-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>rounds-online-p90 | 28 | 13 | 76 | p90 | 243 |
| <a id="store-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>store | 73.7 kB | 73.7 kB | 73.7 kB | mean | 2 |
| <a id="store-pool-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>store-pool | 1.57 MB | 1.57 MB | 1.57 MB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>wall | 17.7 ms | 16.8 ms | 18.6 ms | median | 243 |
| <a id="wall-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>wall-fill | 172 ms | 172 ms | 173 ms | median | 6 |
| <a id="wall-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>wall-keygen | 5.35 ms | 5.31 ms | 5.38 ms | median | 2 |
| <a id="wall-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>wall-offline | 16.7 ms | 15.8 ms | 17.6 ms | median | 243 |
| <a id="wall-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>wall-online | 1.02 ms | 977 µs | 1.07 ms | median | 243 |
| <a id="wall-online-p90-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve3"></a>wall-online-p90 | 1.69 ms | 833 µs | 4.27 ms | p90 | 243 |

<a id="t2-n3-f1-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve3"></a>

## t = 2, n = 3, f = 1, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, approve = 3

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve3"></a>bytes-first | 128 kB | 87.6 kB | 448 kB | mean | 42 |
| <a id="wall-first-t2-n3-f1-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve3"></a>wall-first | 25.9 ms | 24.5 ms | 37.3 ms | median | 42 |

<a id="t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 2, n = 3, f = 1, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>accept | 0.203 | 0.199 | 0.207 | mean | 1280 |
| <a id="attempts-used-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>attempts-used | 5.91 | 5.82 | 6 | mean | 260 |
| <a id="bytes-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-fill | 605 kB | 605 kB | 605 kB | mean | 2 |
| <a id="bytes-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-keygen | 67 kB | 67 kB | 67 kB | mean | 2 |
| <a id="bytes-later-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later | 68.7 kB | 68.6 kB | 68.8 kB | mean | 260 |
| <a id="bytes-later-helper-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later-helper | 56.7 kB | 56.6 kB | 56.9 kB | mean | 260 |
| <a id="bytes-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-offline | 56.7 kB | 56.6 kB | 56.9 kB | mean | 260 |
| <a id="bytes-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-online | 27.6 kB | 27.5 kB | 27.7 kB | mean | 260 |
| <a id="coordinator-bytes-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-fill | 1.67 MB | 1.67 MB | 1.67 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-keygen | 202 kB | 202 kB | 202 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-later | 211 kB | 211 kB | 211 kB | mean | 260 |
| <a id="coordinator-bytes-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-offline | 173 kB | 173 kB | 173 kB | mean | 260 |
| <a id="coordinator-bytes-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-online | 37.6 kB | 37.4 kB | 37.8 kB | mean | 260 |
| <a id="cores-used-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cores-used | 3.55 | 3.52 | 3.58 | mean | 260 |
| <a id="cpu-coordinator-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator | 891 µs | 889 µs | 893 µs | median | 260 |
| <a id="cpu-coordinator-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-fill | 3.56 ms | 3.56 ms | 3.57 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-keygen | 934 µs | 925 µs | 943 µs | median | 2 |
| <a id="cpu-coordinator-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-offline | 513 µs | 512 µs | 515 µs | median | 260 |
| <a id="cpu-coordinator-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-online | 378 µs | 377 µs | 378 µs | median | 260 |
| <a id="cpu-party-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party | 13.4 ms | 13.3 ms | 13.4 ms | median | 260 |
| <a id="cpu-party-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-fill | 159 ms | 156 ms | 162 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-keygen | 5 ms | 4.94 ms | 5.07 ms | median | 2 |
| <a id="cpu-party-mean-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean | 8.73 ms | 8.72 ms | 8.74 ms | median | 260 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-keygen | 4.84 ms | 4.78 ms | 4.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-offline | 8.39 ms | 8.38 ms | 8.39 ms | median | 260 |
| <a id="cpu-party-mean-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-online | 514 µs | 513 µs | 514 µs | median | 260 |
| <a id="cpu-party-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-offline | 13.4 ms | 13.3 ms | 13.4 ms | median | 260 |
| <a id="cpu-party-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-online | 530 µs | 530 µs | 531 µs | median | 260 |
| <a id="in-bytes-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-fill | 659 kB | 659 kB | 659 kB | mean | 2 |
| <a id="in-bytes-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-keygen | 67.2 kB | 67.2 kB | 67.2 kB | mean | 2 |
| <a id="in-bytes-later-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-later | 85.6 kB | 85.5 kB | 85.6 kB | mean | 260 |
| <a id="in-bytes-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-offline | 66.8 kB | 66.7 kB | 66.8 kB | mean | 260 |
| <a id="in-bytes-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-online | 18.8 kB | 18.7 kB | 18.9 kB | mean | 260 |
| <a id="nonces-used-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>nonces-used | 1.64 | 1.57 | 1.71 | mean | 260 |
| <a id="rounds-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-fill | 40 | 40 | 40 | mean | 2 |
| <a id="rounds-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-offline | 39 | 39 | 39 | mean | 48 |
| <a id="rounds-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online | 14.4 | 14.4 | 14.4 | mean | 260 |
| <a id="rounds-online-p90-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online-p90 | 28 | 12 | 51 | p90 | 260 |
| <a id="store-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store | 73.9 kB | 73.9 kB | 73.9 kB | mean | 2 |
| <a id="store-pool-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store-pool | 582 kB | 582 kB | 582 kB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall | 16.3 ms | 16.3 ms | 16.3 ms | median | 260 |
| <a id="wall-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-fill | 174 ms | 172 ms | 177 ms | median | 2 |
| <a id="wall-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-keygen | 6.05 ms | 5.98 ms | 6.12 ms | median | 2 |
| <a id="wall-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-offline | 15.4 ms | 15.3 ms | 15.4 ms | median | 260 |
| <a id="wall-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online | 916 µs | 915 µs | 917 µs | median | 260 |
| <a id="wall-online-p90-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online-p90 | 1.67 ms | 770 µs | 2.84 ms | p90 | 260 |

<a id="t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>

## t = 2, n = 3, f = 1, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>accept | 0.179 | 0.176 | 0.182 | mean | 1314 |
| <a id="attempts-used-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>attempts-used | 6.54 | 6.46 | 6.62 | mean | 235 |
| <a id="bytes-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-fill | 605 kB | 605 kB | 605 kB | mean | 2 |
| <a id="bytes-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-keygen | 66.9 kB | 66.9 kB | 66.9 kB | mean | 2 |
| <a id="bytes-later-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-later | 75.1 kB | 73.9 kB | 76.3 kB | mean | 235 |
| <a id="bytes-later-helper-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-later-helper | 62 kB | 61 kB | 63.1 kB | mean | 235 |
| <a id="bytes-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-offline | 62 kB | 61 kB | 63.1 kB | mean | 235 |
| <a id="bytes-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-online | 30.1 kB | 29.6 kB | 30.6 kB | mean | 235 |
| <a id="coordinator-bytes-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-fill | 1.67 MB | 1.67 MB | 1.67 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-keygen | 202 kB | 202 kB | 202 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-later | 230 kB | 227 kB | 234 kB | mean | 235 |
| <a id="coordinator-bytes-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-offline | 190 kB | 187 kB | 193 kB | mean | 235 |
| <a id="coordinator-bytes-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-online | 40.4 kB | 39.9 kB | 41 kB | mean | 235 |
| <a id="cores-used-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cores-used | 3.96 | 3.91 | 4.01 | mean | 235 |
| <a id="cpu-coordinator-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator | 909 µs | 900 µs | 918 µs | median | 235 |
| <a id="cpu-coordinator-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-fill | 3.17 ms | 3.17 ms | 3.18 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-keygen | 916 µs | 914 µs | 918 µs | median | 2 |
| <a id="cpu-coordinator-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-offline | 495 µs | 490 µs | 500 µs | median | 235 |
| <a id="cpu-coordinator-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-online | 414 µs | 410 µs | 419 µs | median | 235 |
| <a id="cpu-party-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party | 15.2 ms | 15.1 ms | 15.3 ms | median | 235 |
| <a id="cpu-party-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-fill | 169 ms | 168 ms | 169 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-keygen | 4.46 ms | 4.46 ms | 4.46 ms | median | 2 |
| <a id="cpu-party-mean-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean | 9.81 ms | 9.73 ms | 9.89 ms | median | 235 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-keygen | 4.24 ms | 4.24 ms | 4.24 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-offline | 9.43 ms | 9.35 ms | 9.5 ms | median | 235 |
| <a id="cpu-party-mean-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-online | 571 µs | 566 µs | 576 µs | median | 235 |
| <a id="cpu-party-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-offline | 15.2 ms | 15.1 ms | 15.3 ms | median | 235 |
| <a id="cpu-party-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-online | 591 µs | 586 µs | 596 µs | median | 235 |
| <a id="in-bytes-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-fill | 659 kB | 659 kB | 659 kB | mean | 2 |
| <a id="in-bytes-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-keygen | 67.2 kB | 67.2 kB | 67.2 kB | mean | 2 |
| <a id="in-bytes-later-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-later | 93.3 kB | 91.9 kB | 94.8 kB | mean | 235 |
| <a id="in-bytes-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-offline | 73.1 kB | 71.9 kB | 74.3 kB | mean | 235 |
| <a id="in-bytes-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-online | 20.2 kB | 20 kB | 20.5 kB | mean | 235 |
| <a id="nonces-used-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>nonces-used | 1.69 | 1.64 | 1.74 | mean | 235 |
| <a id="rounds-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-fill | 40 | 40 | 40 | mean | 2 |
| <a id="rounds-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-offline | 39 | 39 | 39 | mean | 48 |
| <a id="rounds-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-online | 15.7 | 15.5 | 15.9 | mean | 235 |
| <a id="rounds-online-p90-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-online-p90 | 29 | 12 | 59 | p90 | 235 |
| <a id="store-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>store | 73.7 kB | 73.7 kB | 73.7 kB | mean | 2 |
| <a id="store-pool-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>store-pool | 582 kB | 582 kB | 582 kB | mean | 1 |
| <a id="verify-bytes-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall | 18.3 ms | 18.2 ms | 18.5 ms | median | 235 |
| <a id="wall-fill-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-fill | 183 ms | 183 ms | 184 ms | median | 2 |
| <a id="wall-keygen-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-keygen | 5.45 ms | 5.44 ms | 5.46 ms | median | 2 |
| <a id="wall-offline-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-offline | 17.3 ms | 17.1 ms | 17.4 ms | median | 235 |
| <a id="wall-online-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-online | 1.01 ms | 1 ms | 1.02 ms | median | 235 |
| <a id="wall-online-p90-t2-n3-f1-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-online-p90 | 1.84 ms | 813 µs | 3.53 ms | p90 | 235 |

<a id="t2-n3-f1-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 2, n = 3, f = 1, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-first | 117 kB | 87.4 kB | 257 kB | mean | 42 |
| <a id="wall-first-t2-n3-f1-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-first | 24.4 ms | 23.6 ms | 37 ms | median | 42 |

<a id="t2-n3-f1-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>

## t = 2, n = 3, f = 1, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>bytes-first | 125 kB | 87.5 kB | 300 kB | mean | 42 |
| <a id="wall-first-t2-n3-f1-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>wall-first | 29.5 ms | 24.8 ms | 40.1 ms | median | 42 |

<a id="t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>

## t = 3, n = 5, f = 2, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, approve = 5

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>accept | 0.18 | 0.18 | 0.18 | mean | 1360 |
| <a id="attempts-used-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>attempts-used | 6.53 | 6.5 | 6.56 | mean | 245 |
| <a id="bytes-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>bytes-fill | 815 kB | 815 kB | 815 kB | mean | 10 |
| <a id="bytes-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>bytes-keygen | 86.8 kB | 86.8 kB | 86.8 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>bytes-later | 89.7 kB | 89.4 kB | 90 kB | mean | 245 |
| <a id="bytes-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>bytes-offline | 71.9 kB | 71.6 kB | 72.2 kB | mean | 245 |
| <a id="bytes-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>bytes-online | 18.5 kB | 18.4 kB | 18.6 kB | mean | 245 |
| <a id="bytes-online-on-turn-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>bytes-online-on-turn | 30 kB | 29.7 kB | 30.3 kB | mean | 245 |
| <a id="coordinator-bytes-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>coordinator-bytes-fill | 5.24 MB | 5.24 MB | 5.24 MB | mean | 10 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>coordinator-bytes-keygen | 436 kB | 436 kB | 436 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>coordinator-bytes-later | 611 kB | 608 kB | 613 kB | mean | 245 |
| <a id="coordinator-bytes-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>coordinator-bytes-offline | 549 kB | 547 kB | 552 kB | mean | 245 |
| <a id="coordinator-bytes-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>coordinator-bytes-online | 61.2 kB | 60.9 kB | 61.4 kB | mean | 245 |
| <a id="cores-used-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cores-used | 3.96 | 3.94 | 3.98 | mean | 245 |
| <a id="cpu-coordinator-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-coordinator | 1.22 ms | 1.22 ms | 1.23 ms | median | 245 |
| <a id="cpu-coordinator-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-coordinator-fill | 5.2 ms | 5.16 ms | 5.29 ms | median | 10 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-coordinator-keygen | 1.39 ms | 1.38 ms | 1.4 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-coordinator-offline | 764 µs | 762 µs | 767 µs | median | 245 |
| <a id="cpu-coordinator-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-coordinator-online | 460 µs | 460 µs | 461 µs | median | 245 |
| <a id="cpu-party-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-party | 16 ms | 16 ms | 16.1 ms | median | 245 |
| <a id="cpu-party-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-party-fill | 221 ms | 219 ms | 222 ms | median | 10 |
| <a id="cpu-party-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-party-keygen | 6.3 ms | 6.27 ms | 6.33 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-party-mean | 15.8 ms | 15.8 ms | 15.8 ms | median | 245 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-party-mean-keygen | 5.86 ms | 5.84 ms | 5.88 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-party-mean-offline | 15.4 ms | 15.4 ms | 15.4 ms | median | 245 |
| <a id="cpu-party-mean-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-party-mean-online | 426 µs | 426 µs | 427 µs | median | 245 |
| <a id="cpu-party-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-party-offline | 15.6 ms | 15.5 ms | 15.7 ms | median | 245 |
| <a id="cpu-party-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>cpu-party-online | 443 µs | 440 µs | 445 µs | median | 245 |
| <a id="in-bytes-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>in-bytes-fill | 1.17 MB | 1.17 MB | 1.17 MB | mean | 10 |
| <a id="in-bytes-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>in-bytes-keygen | 87.2 kB | 87.2 kB | 87.2 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>in-bytes-later | 123 kB | 122 kB | 123 kB | mean | 245 |
| <a id="in-bytes-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>in-bytes-offline | 110 kB | 110 kB | 111 kB | mean | 245 |
| <a id="in-bytes-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>in-bytes-online | 12.4 kB | 12.4 kB | 12.5 kB | mean | 245 |
| <a id="nonces-used-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>nonces-used | 1.69 | 1.68 | 1.69 | mean | 245 |
| <a id="rounds-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>rounds-fill | 40 | 40 | 40 | mean | 10 |
| <a id="rounds-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>rounds-offline | 40 | 40 | 40 | mean | 50 |
| <a id="rounds-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>rounds-online | 16.9 | 16.8 | 16.9 | mean | 245 |
| <a id="rounds-online-p90-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>rounds-online-p90 | 34.6 | 13 | 65 | p90 | 245 |
| <a id="store-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>store | 108 kB | 108 kB | 108 kB | mean | 2 |
| <a id="store-pool-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>store-pool | 3.39 MB | 3.39 MB | 3.39 MB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>wall | 24.3 ms | 24.2 ms | 24.3 ms | median | 245 |
| <a id="wall-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>wall-fill | 238 ms | 237 ms | 239 ms | median | 10 |
| <a id="wall-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>wall-keygen | 7.77 ms | 7.71 ms | 7.83 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>wall-offline | 23 ms | 23 ms | 23.1 ms | median | 245 |
| <a id="wall-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>wall-online | 1.23 ms | 1.23 ms | 1.24 ms | median | 245 |
| <a id="wall-online-p90-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve5"></a>wall-online-p90 | 2.46 ms | 914 µs | 4.68 ms | p90 | 245 |

<a id="t3-n5-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve5"></a>

## t = 3, n = 5, f = 2, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, approve = 5

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve5"></a>bytes-first | 148 kB | 114 kB | 342 kB | mean | 24 |
| <a id="wall-first-t3-n5-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve5"></a>wall-first | 33.7 ms | 33.4 ms | 51 ms | median | 24 |

<a id="t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 3, n = 5, f = 2, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>accept | 0.184 | 0.163 | 0.207 | mean | 1303 |
| <a id="attempts-used-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>attempts-used | 6.4 | 5.82 | 7.11 | mean | 240 |
| <a id="bytes-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-fill | 815 kB | 815 kB | 815 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-keygen | 86.9 kB | 86.9 kB | 86.9 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later | 91.7 kB | 84.1 kB | 101 kB | mean | 240 |
| <a id="bytes-later-helper-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later-helper | 78.9 kB | 72.4 kB | 86.9 kB | mean | 240 |
| <a id="bytes-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-offline | 78.9 kB | 72.4 kB | 86.9 kB | mean | 240 |
| <a id="bytes-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-online | 29.2 kB | 26.9 kB | 32 kB | mean | 240 |
| <a id="coordinator-bytes-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-fill | 5.24 MB | 5.24 MB | 5.24 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-keygen | 436 kB | 436 kB | 436 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-later | 590 kB | 541 kB | 648 kB | mean | 240 |
| <a id="coordinator-bytes-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-offline | 531 kB | 486 kB | 585 kB | mean | 240 |
| <a id="coordinator-bytes-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-online | 58.7 kB | 54.8 kB | 63.5 kB | mean | 240 |
| <a id="cores-used-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cores-used | 3.83 | 3.47 | 4.26 | mean | 240 |
| <a id="cpu-coordinator-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator | 1.32 ms | 1.26 ms | 1.38 ms | median | 240 |
| <a id="cpu-coordinator-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-fill | 6.26 ms | 6.23 ms | 6.28 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-keygen | 1.46 ms | 1.45 ms | 1.47 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-offline | 873 µs | 831 µs | 915 µs | median | 240 |
| <a id="cpu-coordinator-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-online | 445 µs | 429 µs | 461 µs | median | 240 |
| <a id="cpu-party-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party | 19.9 ms | 19 ms | 20.8 ms | median | 240 |
| <a id="cpu-party-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-fill | 217 ms | 217 ms | 217 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-keygen | 7 ms | 6.98 ms | 7.03 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean | 15.3 ms | 14.6 ms | 16 ms | median | 240 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-keygen | 6.63 ms | 6.63 ms | 6.63 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-offline | 14.9 ms | 14.2 ms | 15.6 ms | median | 240 |
| <a id="cpu-party-mean-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-online | 657 µs | 629 µs | 684 µs | median | 240 |
| <a id="cpu-party-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-offline | 19.9 ms | 19 ms | 20.8 ms | median | 240 |
| <a id="cpu-party-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-online | 682 µs | 654 µs | 711 µs | median | 240 |
| <a id="in-bytes-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-fill | 1.17 MB | 1.17 MB | 1.17 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-keygen | 87.2 kB | 87.2 kB | 87.2 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-later | 137 kB | 126 kB | 151 kB | mean | 240 |
| <a id="in-bytes-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-offline | 118 kB | 108 kB | 130 kB | mean | 240 |
| <a id="in-bytes-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-online | 19.6 kB | 18.3 kB | 21.2 kB | mean | 240 |
| <a id="nonces-used-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>nonces-used | 1.6 | 1.52 | 1.69 | mean | 240 |
| <a id="rounds-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-fill | 40 | 40 | 40 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-offline | 40 | 40 | 40 | mean | 48 |
| <a id="rounds-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online | 15.2 | 14.1 | 16.6 | mean | 240 |
| <a id="rounds-online-p90-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online-p90 | 27.1 | 12 | 52 | p90 | 240 |
| <a id="store-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store | 109 kB | 109 kB | 109 kB | mean | 2 |
| <a id="store-pool-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store-pool | 768 kB | 768 kB | 768 kB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall | 23.6 ms | 22.6 ms | 24.7 ms | median | 240 |
| <a id="wall-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-fill | 237 ms | 237 ms | 237 ms | median | 2 |
| <a id="wall-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-keygen | 8.58 ms | 8.56 ms | 8.6 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-offline | 22.5 ms | 21.5 ms | 23.5 ms | median | 240 |
| <a id="wall-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online | 1.15 ms | 1.1 ms | 1.19 ms | median | 240 |
| <a id="wall-online-p90-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online-p90 | 2.05 ms | 916 µs | 3.83 ms | p90 | 240 |

<a id="t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>

## t = 3, n = 5, f = 2, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>accept | 0.191 | 0.177 | 0.206 | mean | 1297 |
| <a id="attempts-used-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>attempts-used | 6.19 | 5.82 | 6.62 | mean | 248 |
| <a id="bytes-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-fill | 815 kB | 815 kB | 815 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-keygen | 86.8 kB | 86.8 kB | 86.8 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-later | 89.6 kB | 84.7 kB | 95.3 kB | mean | 248 |
| <a id="bytes-later-helper-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-later-helper | 77.3 kB | 73 kB | 82.2 kB | mean | 248 |
| <a id="bytes-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-offline | 77.3 kB | 73 kB | 82.2 kB | mean | 248 |
| <a id="bytes-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-online | 28.6 kB | 27.1 kB | 30.3 kB | mean | 248 |
| <a id="coordinator-bytes-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-fill | 5.24 MB | 5.24 MB | 5.24 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-keygen | 436 kB | 436 kB | 436 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-later | 577 kB | 546 kB | 613 kB | mean | 248 |
| <a id="coordinator-bytes-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-offline | 519 kB | 490 kB | 553 kB | mean | 248 |
| <a id="coordinator-bytes-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-online | 57.9 kB | 55.2 kB | 60.9 kB | mean | 248 |
| <a id="cores-used-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cores-used | 3.73 | 3.48 | 4.01 | mean | 248 |
| <a id="cpu-coordinator-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator | 1.23 ms | 1.21 ms | 1.25 ms | median | 248 |
| <a id="cpu-coordinator-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-fill | 5.47 ms | 5.4 ms | 5.55 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-keygen | 1.4 ms | 1.39 ms | 1.41 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-offline | 778 µs | 764 µs | 792 µs | median | 248 |
| <a id="cpu-coordinator-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-online | 456 µs | 450 µs | 462 µs | median | 248 |
| <a id="cpu-party-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party | 20.9 ms | 20.6 ms | 21.3 ms | median | 248 |
| <a id="cpu-party-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-fill | 232 ms | 231 ms | 233 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-keygen | 6.34 ms | 6.33 ms | 6.36 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean | 15.9 ms | 15.6 ms | 16.2 ms | median | 248 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-keygen | 5.91 ms | 5.89 ms | 5.92 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-offline | 15.5 ms | 15.2 ms | 15.8 ms | median | 248 |
| <a id="cpu-party-mean-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-online | 659 µs | 644 µs | 673 µs | median | 248 |
| <a id="cpu-party-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-offline | 20.9 ms | 20.6 ms | 21.3 ms | median | 248 |
| <a id="cpu-party-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-online | 691 µs | 676 µs | 707 µs | median | 248 |
| <a id="in-bytes-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-fill | 1.17 MB | 1.17 MB | 1.17 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-keygen | 87.2 kB | 87.2 kB | 87.2 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-later | 134 kB | 127 kB | 143 kB | mean | 248 |
| <a id="in-bytes-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-offline | 115 kB | 109 kB | 122 kB | mean | 248 |
| <a id="in-bytes-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-online | 19.3 kB | 18.4 kB | 20.3 kB | mean | 248 |
| <a id="nonces-used-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>nonces-used | 1.6 | 1.56 | 1.65 | mean | 248 |
| <a id="rounds-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-fill | 40 | 40 | 40 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-offline | 40 | 40 | 40 | mean | 48 |
| <a id="rounds-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-online | 14.9 | 14.1 | 15.8 | mean | 248 |
| <a id="rounds-online-p90-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-online-p90 | 28.3 | 12 | 58 | p90 | 248 |
| <a id="store-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>store | 108 kB | 108 kB | 108 kB | mean | 2 |
| <a id="store-pool-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>store-pool | 768 kB | 768 kB | 768 kB | mean | 1 |
| <a id="verify-bytes-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall | 24.7 ms | 24.3 ms | 25.1 ms | median | 248 |
| <a id="wall-fill-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-fill | 250 ms | 249 ms | 251 ms | median | 2 |
| <a id="wall-keygen-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-keygen | 7.81 ms | 7.77 ms | 7.86 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-offline | 23.6 ms | 23.2 ms | 23.9 ms | median | 248 |
| <a id="wall-online-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-online | 1.17 ms | 1.15 ms | 1.19 ms | median | 248 |
| <a id="wall-online-p90-t3-n5-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-online-p90 | 2.17 ms | 925 µs | 4.46 ms | p90 | 248 |

<a id="t3-n5-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 3, n = 5, f = 2, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-first | 144 kB | 114 kB | 290 kB | mean | 24 |
| <a id="wall-first-t3-n5-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-first | 33.7 ms | 32.7 ms | 46.5 ms | median | 24 |

<a id="t3-n5-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>

## t = 3, n = 5, f = 2, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>bytes-first | 173 kB | 114 kB | 381 kB | mean | 24 |
| <a id="wall-first-t3-n5-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>wall-first | 35.7 ms | 34.7 ms | 65.4 ms | median | 24 |

<a id="t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>

## t = 3, n = 7, f = 2, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, slots = 3, approve = 5

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>accept | 0.189 | 0.179 | 0.2 | mean | 1351 |
| <a id="attempts-used-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>attempts-used | 6.25 | 5.97 | 6.56 | mean | 256 |
| <a id="bytes-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>bytes-fill | 485 kB | 485 kB | 485 kB | mean | 10 |
| <a id="bytes-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>bytes-keygen | 105 kB | 105 kB | 105 kB | mean | 2 |
| <a id="bytes-later-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>bytes-later | 45.7 kB | 44.1 kB | 47.4 kB | mean | 256 |
| <a id="bytes-later-helper-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>bytes-later-helper | 45.7 kB | 44.1 kB | 47.4 kB | mean | 256 |
| <a id="bytes-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>bytes-offline | 45.7 kB | 44.1 kB | 47.4 kB | mean | 256 |
| <a id="bytes-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>bytes-online | 17.4 kB | 16.9 kB | 18 kB | mean | 256 |
| <a id="bytes-online-on-turn-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>bytes-online-on-turn | 28.5 kB | 27.7 kB | 29.3 kB | mean | 256 |
| <a id="coordinator-bytes-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>coordinator-bytes-fill | 7.71 MB | 7.71 MB | 7.71 MB | mean | 10 |
| <a id="coordinator-bytes-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>coordinator-bytes-keygen | 738 kB | 738 kB | 738 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>coordinator-bytes-later | 818 kB | 790 kB | 849 kB | mean | 256 |
| <a id="coordinator-bytes-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>coordinator-bytes-offline | 760 kB | 733 kB | 789 kB | mean | 256 |
| <a id="coordinator-bytes-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>coordinator-bytes-online | 58.3 kB | 57.1 kB | 59.7 kB | mean | 256 |
| <a id="cores-used-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cores-used | 3.73 | 3.59 | 3.89 | mean | 256 |
| <a id="cpu-coordinator-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-coordinator | 1.62 ms | 1.59 ms | 1.65 ms | median | 256 |
| <a id="cpu-coordinator-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-coordinator-fill | 8.43 ms | 8.38 ms | 8.49 ms | median | 10 |
| <a id="cpu-coordinator-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-coordinator-keygen | 1.94 ms | 1.93 ms | 1.94 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-coordinator-offline | 1.18 ms | 1.15 ms | 1.2 ms | median | 256 |
| <a id="cpu-coordinator-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-coordinator-online | 445 µs | 439 µs | 451 µs | median | 256 |
| <a id="cpu-party-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-party | 17.7 ms | 17.3 ms | 18.2 ms | median | 256 |
| <a id="cpu-party-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-party-fill | 189 ms | 187 ms | 192 ms | median | 10 |
| <a id="cpu-party-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-party-keygen | 7.84 ms | 7.73 ms | 7.96 ms | median | 2 |
| <a id="cpu-party-mean-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-party-mean | 11.4 ms | 11.2 ms | 11.7 ms | median | 256 |
| <a id="cpu-party-mean-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-party-mean-keygen | 7.22 ms | 7.16 ms | 7.27 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-party-mean-offline | 11.1 ms | 10.9 ms | 11.4 ms | median | 256 |
| <a id="cpu-party-mean-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-party-mean-online | 409 µs | 401 µs | 417 µs | median | 256 |
| <a id="cpu-party-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-party-offline | 17.7 ms | 17.3 ms | 18.2 ms | median | 256 |
| <a id="cpu-party-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>cpu-party-online | 424 µs | 414 µs | 435 µs | median | 256 |
| <a id="in-bytes-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>in-bytes-fill | 1.19 MB | 1.19 MB | 1.19 MB | mean | 10 |
| <a id="in-bytes-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>in-bytes-keygen | 105 kB | 105 kB | 105 kB | mean | 2 |
| <a id="in-bytes-later-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>in-bytes-later | 128 kB | 124 kB | 133 kB | mean | 256 |
| <a id="in-bytes-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>in-bytes-offline | 117 kB | 112 kB | 121 kB | mean | 256 |
| <a id="in-bytes-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>in-bytes-online | 11.8 kB | 11.6 kB | 12.1 kB | mean | 256 |
| <a id="nonces-used-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>nonces-used | 1.59 | 1.57 | 1.62 | mean | 256 |
| <a id="rounds-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>rounds-fill | 33 | 33 | 33 | mean | 10 |
| <a id="rounds-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>rounds-keygen | 11 | 11 | 11 | mean | 2 |
| <a id="rounds-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>rounds-offline | 33 | 33 | 33 | mean | 50 |
| <a id="rounds-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>rounds-online | 16.1 | 15.6 | 16.6 | mean | 256 |
| <a id="rounds-online-p90-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>rounds-online-p90 | 29.5 | 12.5 | 72 | p90 | 256 |
| <a id="store-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>store | 144 kB | 144 kB | 144 kB | mean | 2 |
| <a id="store-pool-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>store-pool | 3.39 MB | 3.39 MB | 3.39 MB | mean | 1 |
| <a id="verify-bytes-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>wall | 21.6 ms | 21.1 ms | 22.1 ms | median | 256 |
| <a id="wall-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>wall-fill | 210 ms | 208 ms | 213 ms | median | 10 |
| <a id="wall-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>wall-keygen | 10.1 ms | 9.84 ms | 10.3 ms | median | 2 |
| <a id="wall-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>wall-offline | 20.4 ms | 19.9 ms | 20.9 ms | median | 256 |
| <a id="wall-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>wall-online | 1.19 ms | 1.17 ms | 1.21 ms | median | 256 |
| <a id="wall-online-p90-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>wall-online-p90 | 2.22 ms | 924 µs | 4.91 ms | p90 | 256 |

<a id="t3-n7-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>

## t = 3, n = 7, f = 2, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, slots = 3, approve = 5

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n7-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>bytes-first | 131 kB | 71.7 kB | 236 kB | mean | 18 |
| <a id="wall-first-t3-n7-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots3-approve5"></a>wall-first | 53.4 ms | 33.6 ms | 78.9 ms | median | 18 |

<a id="t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>

## t = 3, n = 7, f = 2, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, slots = 3, guards = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>accept | 0.186 | 0.178 | 0.195 | mean | 1298 |
| <a id="attempts-used-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>attempts-used | 6.35 | 6.1 | 6.62 | mean | 242 |
| <a id="bytes-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>bytes-fill | 340 kB | 340 kB | 340 kB | mean | 2 |
| <a id="bytes-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>bytes-keygen | 106 kB | 106 kB | 106 kB | mean | 2 |
| <a id="bytes-later-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>bytes-later | 59.2 kB | 56.9 kB | 61.7 kB | mean | 242 |
| <a id="bytes-later-helper-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>bytes-later-helper | 33 kB | 31.7 kB | 34.4 kB | mean | 242 |
| <a id="bytes-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>bytes-offline | 33 kB | 31.7 kB | 34.4 kB | mean | 242 |
| <a id="bytes-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>bytes-online | 28.6 kB | 27.6 kB | 29.8 kB | mean | 242 |
| <a id="coordinator-bytes-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>coordinator-bytes-fill | 7.86 MB | 7.86 MB | 7.86 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>coordinator-bytes-keygen | 738 kB | 738 kB | 738 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>coordinator-bytes-later | 846 kB | 812 kB | 882 kB | mean | 242 |
| <a id="coordinator-bytes-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>coordinator-bytes-offline | 788 kB | 757 kB | 823 kB | mean | 242 |
| <a id="coordinator-bytes-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>coordinator-bytes-online | 57.4 kB | 55.4 kB | 59.5 kB | mean | 242 |
| <a id="cores-used-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cores-used | 3.71 | 3.54 | 3.88 | mean | 242 |
| <a id="cpu-coordinator-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-coordinator | 2.15 ms | 2.1 ms | 2.19 ms | median | 242 |
| <a id="cpu-coordinator-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-coordinator-fill | 12.4 ms | 12.3 ms | 12.5 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-coordinator-keygen | 3.07 ms | 3.06 ms | 3.07 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-coordinator-offline | 1.71 ms | 1.68 ms | 1.75 ms | median | 242 |
| <a id="cpu-coordinator-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-coordinator-online | 434 µs | 427 µs | 442 µs | median | 242 |
| <a id="cpu-party-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-party | 13.3 ms | 13 ms | 13.6 ms | median | 242 |
| <a id="cpu-party-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-party-fill | 133 ms | 133 ms | 133 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-party-keygen | 8.56 ms | 8.56 ms | 8.57 ms | median | 2 |
| <a id="cpu-party-mean-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-party-mean | 11.8 ms | 11.5 ms | 12 ms | median | 242 |
| <a id="cpu-party-mean-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-party-mean-keygen | 8.1 ms | 8.09 ms | 8.11 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-party-mean-offline | 11.5 ms | 11.2 ms | 11.7 ms | median | 242 |
| <a id="cpu-party-mean-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-party-mean-online | 634 µs | 621 µs | 647 µs | median | 242 |
| <a id="cpu-party-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-party-offline | 13.3 ms | 13 ms | 13.6 ms | median | 242 |
| <a id="cpu-party-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>cpu-party-online | 658 µs | 645 µs | 671 µs | median | 242 |
| <a id="in-bytes-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>in-bytes-fill | 1.21 MB | 1.21 MB | 1.21 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>in-bytes-keygen | 105 kB | 105 kB | 105 kB | mean | 2 |
| <a id="in-bytes-later-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>in-bytes-later | 140 kB | 135 kB | 146 kB | mean | 242 |
| <a id="in-bytes-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>in-bytes-offline | 121 kB | 116 kB | 127 kB | mean | 242 |
| <a id="in-bytes-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>in-bytes-online | 19.1 kB | 18.5 kB | 19.8 kB | mean | 242 |
| <a id="nonces-used-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>nonces-used | 1.61 | 1.56 | 1.66 | mean | 242 |
| <a id="rounds-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>rounds-fill | 33 | 33 | 33 | mean | 2 |
| <a id="rounds-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>rounds-keygen | 11 | 11 | 11 | mean | 2 |
| <a id="rounds-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>rounds-offline | 33 | 33 | 33 | mean | 48 |
| <a id="rounds-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>rounds-online | 14.9 | 14.3 | 15.5 | mean | 242 |
| <a id="rounds-online-p90-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>rounds-online-p90 | 27.9 | 12 | 61 | p90 | 242 |
| <a id="store-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>store | 144 kB | 144 kB | 144 kB | mean | 2 |
| <a id="store-pool-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>store-pool | 768 kB | 768 kB | 768 kB | mean | 1 |
| <a id="verify-bytes-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>wall | 17.5 ms | 17.1 ms | 17.9 ms | median | 242 |
| <a id="wall-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>wall-fill | 155 ms | 155 ms | 156 ms | median | 2 |
| <a id="wall-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>wall-keygen | 11.7 ms | 11.7 ms | 11.7 ms | median | 2 |
| <a id="wall-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>wall-offline | 16.4 ms | 16 ms | 16.8 ms | median | 242 |
| <a id="wall-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>wall-online | 1.11 ms | 1.09 ms | 1.13 ms | median | 242 |
| <a id="wall-online-p90-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>wall-online-p90 | 2.05 ms | 904 µs | 4.38 ms | p90 | 242 |

<a id="t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>

## t = 3, n = 7, f = 2, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, slots = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>accept | 0.19 | 0.186 | 0.195 | mean | 1297 |
| <a id="attempts-used-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>attempts-used | 6.22 | 6.1 | 6.35 | mean | 247 |
| <a id="bytes-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-fill | 340 kB | 340 kB | 340 kB | mean | 2 |
| <a id="bytes-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-keygen | 105 kB | 105 kB | 105 kB | mean | 2 |
| <a id="bytes-later-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-later | 57.5 kB | 56.8 kB | 58.2 kB | mean | 247 |
| <a id="bytes-later-helper-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-later-helper | 32.7 kB | 32.4 kB | 33 kB | mean | 247 |
| <a id="bytes-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-offline | 32.7 kB | 32.4 kB | 33 kB | mean | 247 |
| <a id="bytes-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-online | 28.5 kB | 28.2 kB | 28.7 kB | mean | 247 |
| <a id="coordinator-bytes-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>coordinator-bytes-fill | 7.86 MB | 7.86 MB | 7.86 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>coordinator-bytes-keygen | 738 kB | 738 kB | 738 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>coordinator-bytes-later | 838 kB | 830 kB | 847 kB | mean | 247 |
| <a id="coordinator-bytes-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>coordinator-bytes-offline | 781 kB | 773 kB | 789 kB | mean | 247 |
| <a id="coordinator-bytes-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>coordinator-bytes-online | 57.6 kB | 57.2 kB | 58.1 kB | mean | 247 |
| <a id="cores-used-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cores-used | 3.72 | 3.66 | 3.79 | mean | 247 |
| <a id="cpu-coordinator-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-coordinator | 1.73 ms | 1.71 ms | 1.75 ms | median | 247 |
| <a id="cpu-coordinator-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-coordinator-fill | 9.34 ms | 9.29 ms | 9.39 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-coordinator-keygen | 1.9 ms | 1.9 ms | 1.9 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-coordinator-offline | 1.3 ms | 1.28 ms | 1.31 ms | median | 247 |
| <a id="cpu-coordinator-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-coordinator-online | 437 µs | 434 µs | 440 µs | median | 247 |
| <a id="cpu-party-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party | 13.3 ms | 13.3 ms | 13.4 ms | median | 247 |
| <a id="cpu-party-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-fill | 138 ms | 136 ms | 139 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-keygen | 7.53 ms | 7.47 ms | 7.59 ms | median | 2 |
| <a id="cpu-party-mean-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-mean | 11.7 ms | 11.7 ms | 11.8 ms | median | 247 |
| <a id="cpu-party-mean-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-mean-keygen | 7.05 ms | 7.04 ms | 7.06 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-mean-offline | 11.5 ms | 11.4 ms | 11.5 ms | median | 247 |
| <a id="cpu-party-mean-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-mean-online | 632 µs | 628 µs | 635 µs | median | 247 |
| <a id="cpu-party-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-offline | 13.3 ms | 13.3 ms | 13.4 ms | median | 247 |
| <a id="cpu-party-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-online | 659 µs | 656 µs | 663 µs | median | 247 |
| <a id="in-bytes-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>in-bytes-fill | 1.21 MB | 1.21 MB | 1.21 MB | mean | 2 |
| <a id="in-bytes-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>in-bytes-keygen | 105 kB | 105 kB | 105 kB | mean | 2 |
| <a id="in-bytes-later-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>in-bytes-later | 139 kB | 138 kB | 141 kB | mean | 247 |
| <a id="in-bytes-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>in-bytes-offline | 120 kB | 119 kB | 121 kB | mean | 247 |
| <a id="in-bytes-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>in-bytes-online | 19.2 kB | 19.1 kB | 19.4 kB | mean | 247 |
| <a id="nonces-used-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>nonces-used | 1.56 | 1.53 | 1.6 | mean | 247 |
| <a id="rounds-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-fill | 33 | 33 | 33 | mean | 2 |
| <a id="rounds-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-keygen | 11 | 11 | 11 | mean | 2 |
| <a id="rounds-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-offline | 33 | 33 | 33 | mean | 48 |
| <a id="rounds-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-online | 14.9 | 14.7 | 15 | mean | 247 |
| <a id="rounds-online-p90-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-online-p90 | 28.4 | 11 | 59 | p90 | 247 |
| <a id="store-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>store | 144 kB | 144 kB | 144 kB | mean | 2 |
| <a id="store-pool-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>store-pool | 768 kB | 768 kB | 768 kB | mean | 1 |
| <a id="verify-bytes-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>wall | 17.2 ms | 17.1 ms | 17.3 ms | median | 247 |
| <a id="wall-fill-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-fill | 157 ms | 155 ms | 159 ms | median | 2 |
| <a id="wall-keygen-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-keygen | 9.49 ms | 9.45 ms | 9.53 ms | median | 2 |
| <a id="wall-offline-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-offline | 16.1 ms | 16 ms | 16.2 ms | median | 247 |
| <a id="wall-online-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-online | 1.11 ms | 1.11 ms | 1.12 ms | median | 247 |
| <a id="wall-online-p90-t3-n7-f2-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-online-p90 | 2.06 ms | 845 µs | 4.56 ms | p90 | 247 |

<a id="t3-n7-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>

## t = 3, n = 7, f = 2, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, slots = 3, guards = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n7-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>bytes-first | 71.5 kB | 52.5 kB | 151 kB | mean | 18 |
| <a id="wall-first-t3-n7-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots3-guards-yes"></a>wall-first | 30.1 ms | 29.4 ms | 43.8 ms | median | 18 |

<a id="t3-n7-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots3"></a>

## t = 3, n = 7, f = 2, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, slots = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n7-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-first | 78.2 kB | 52.5 kB | 205 kB | mean | 18 |
| <a id="wall-first-t3-n7-f2-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-first | 35.8 ms | 29 ms | 48.7 ms | median | 18 |

<a id="t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>

## t = 5, n = 9, f = 4, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, approve = 9

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>accept | 0.199 | 0.194 | 0.204 | mean | 964 |
| <a id="attempts-used-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>attempts-used | 6.01 | 5.87 | 6.15 | mean | 192 |
| <a id="bytes-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>bytes-fill | 949 kB | 949 kB | 949 kB | mean | 18 |
| <a id="bytes-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>bytes-keygen | 128 kB | 128 kB | 128 kB | mean | 2 |
| <a id="bytes-later-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>bytes-later | 105 kB | 104 kB | 106 kB | mean | 192 |
| <a id="bytes-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>bytes-offline | 88.9 kB | 88.1 kB | 89.8 kB | mean | 192 |
| <a id="bytes-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>bytes-online | 16 kB | 15.9 kB | 16.2 kB | mean | 192 |
| <a id="bytes-online-on-turn-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>bytes-online-on-turn | 27.9 kB | 27.7 kB | 28.1 kB | mean | 192 |
| <a id="coordinator-bytes-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>coordinator-bytes-fill | 15.4 MB | 15.4 MB | 15.4 MB | mean | 18 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>coordinator-bytes-keygen | 1.15 MB | 1.15 MB | 1.15 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>coordinator-bytes-later | 1.57 MB | 1.56 MB | 1.59 MB | mean | 192 |
| <a id="coordinator-bytes-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>coordinator-bytes-offline | 1.48 MB | 1.46 MB | 1.49 MB | mean | 192 |
| <a id="coordinator-bytes-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>coordinator-bytes-online | 94.3 kB | 93.4 kB | 95.3 kB | mean | 192 |
| <a id="cores-used-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cores-used | 3.57 | 3.47 | 3.68 | mean | 192 |
| <a id="cpu-coordinator-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-coordinator | 1.79 ms | 1.77 ms | 1.8 ms | median | 192 |
| <a id="cpu-coordinator-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-coordinator-fill | 9.81 ms | 9.7 ms | 9.91 ms | median | 18 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-coordinator-keygen | 2.88 ms | 2.88 ms | 2.88 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-coordinator-offline | 1.27 ms | 1.26 ms | 1.28 ms | median | 192 |
| <a id="cpu-coordinator-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-coordinator-online | 516 µs | 514 µs | 518 µs | median | 192 |
| <a id="cpu-party-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-party | 22.4 ms | 22.3 ms | 22.5 ms | median | 192 |
| <a id="cpu-party-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-party-fill | 229 ms | 228 ms | 230 ms | median | 18 |
| <a id="cpu-party-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-party-keygen | 12.6 ms | 12.6 ms | 12.6 ms | median | 2 |
| <a id="cpu-party-mean-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-party-mean | 22 ms | 21.9 ms | 22.1 ms | median | 192 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-party-mean-keygen | 12.1 ms | 12 ms | 12.1 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-party-mean-offline | 21.5 ms | 21.4 ms | 21.6 ms | median | 192 |
| <a id="cpu-party-mean-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-party-mean-online | 487 µs | 485 µs | 488 µs | median | 192 |
| <a id="cpu-party-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-party-offline | 21.9 ms | 21.8 ms | 22 ms | median | 192 |
| <a id="cpu-party-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>cpu-party-online | 522 µs | 522 µs | 522 µs | median | 192 |
| <a id="in-bytes-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>in-bytes-fill | 1.71 MB | 1.71 MB | 1.71 MB | mean | 18 |
| <a id="in-bytes-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>in-bytes-keygen | 128 kB | 128 kB | 128 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>in-bytes-later | 175 kB | 173 kB | 177 kB | mean | 192 |
| <a id="in-bytes-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>in-bytes-offline | 164 kB | 163 kB | 166 kB | mean | 192 |
| <a id="in-bytes-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>in-bytes-online | 10.9 kB | 10.7 kB | 11.1 kB | mean | 192 |
| <a id="nonces-used-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>nonces-used | 1.59 | 1.52 | 1.65 | mean | 192 |
| <a id="rounds-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>rounds-fill | 41 | 41 | 41 | mean | 18 |
| <a id="rounds-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>rounds-offline | 41 | 41 | 41 | mean | 36 |
| <a id="rounds-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>rounds-online | 15.5 | 15.3 | 15.7 | mean | 192 |
| <a id="rounds-online-p90-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>rounds-online-p90 | 29 | 13 | 45 | p90 | 192 |
| <a id="store-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>store | 179 kB | 179 kB | 179 kB | mean | 2 |
| <a id="store-pool-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>store-pool | 6.04 MB | 6.04 MB | 6.04 MB | mean | 1 |
| <a id="verify-bytes-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>wall | 25.5 ms | 25.4 ms | 25.6 ms | median | 192 |
| <a id="wall-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>wall-fill | 243 ms | 242 ms | 244 ms | median | 18 |
| <a id="wall-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>wall-keygen | 15.7 ms | 15.7 ms | 15.8 ms | median | 2 |
| <a id="wall-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>wall-offline | 24 ms | 23.9 ms | 24.1 ms | median | 192 |
| <a id="wall-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>wall-online | 1.5 ms | 1.49 ms | 1.5 ms | median | 192 |
| <a id="wall-online-p90-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve9"></a>wall-online-p90 | 2.76 ms | 1.23 ms | 4.29 ms | p90 | 192 |

<a id="t5-n9-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve9"></a>

## t = 5, n = 9, f = 4, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, approve = 9

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n9-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve9"></a>bytes-first | 229 kB | 142 kB | 339 kB | mean | 14 |
| <a id="wall-first-t5-n9-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve9"></a>wall-first | 67.1 ms | 65.2 ms | 75.3 ms | median | 14 |

<a id="t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 5, n = 9, f = 4, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>accept | 0.189 | 0.178 | 0.2 | mean | 867 |
| <a id="attempts-used-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>attempts-used | 6.25 | 5.97 | 6.56 | mean | 164 |
| <a id="bytes-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-fill | 950 kB | 950 kB | 950 kB | mean | 2 |
| <a id="bytes-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-keygen | 128 kB | 128 kB | 128 kB | mean | 2 |
| <a id="bytes-later-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later | 127 kB | 121 kB | 133 kB | mean | 164 |
| <a id="bytes-later-helper-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later-helper | 85.8 kB | 82 kB | 90 kB | mean | 164 |
| <a id="bytes-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-offline | 97.5 kB | 93.2 kB | 102 kB | mean | 164 |
| <a id="bytes-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-online | 29 kB | 27.8 kB | 30.4 kB | mean | 164 |
| <a id="coordinator-bytes-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-fill | 15.4 MB | 15.4 MB | 15.4 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-keygen | 1.15 MB | 1.15 MB | 1.15 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-later | 1.63 MB | 1.56 MB | 1.71 MB | mean | 164 |
| <a id="coordinator-bytes-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-offline | 1.53 MB | 1.46 MB | 1.61 MB | mean | 164 |
| <a id="coordinator-bytes-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-online | 96.7 kB | 93.4 kB | 100 kB | mean | 164 |
| <a id="cores-used-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cores-used | 3.76 | 3.6 | 3.94 | mean | 164 |
| <a id="cpu-coordinator-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator | 2.23 ms | 2.17 ms | 2.29 ms | median | 164 |
| <a id="cpu-coordinator-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-fill | 13 ms | 13 ms | 13 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-keygen | 2.94 ms | 2.93 ms | 2.96 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-offline | 1.71 ms | 1.66 ms | 1.76 ms | median | 164 |
| <a id="cpu-coordinator-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-online | 522 µs | 512 µs | 533 µs | median | 164 |
| <a id="cpu-party-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party | 23.7 ms | 23 ms | 24.3 ms | median | 164 |
| <a id="cpu-party-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-fill | 232 ms | 230 ms | 233 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-keygen | 13.9 ms | 13.9 ms | 13.9 ms | median | 2 |
| <a id="cpu-party-mean-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean | 22.6 ms | 22 ms | 23.2 ms | median | 164 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-keygen | 13.4 ms | 13.4 ms | 13.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-offline | 22.2 ms | 21.6 ms | 22.8 ms | median | 164 |
| <a id="cpu-party-mean-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-online | 847 µs | 826 µs | 867 µs | median | 164 |
| <a id="cpu-party-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-offline | 22.8 ms | 22.2 ms | 23.4 ms | median | 164 |
| <a id="cpu-party-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-online | 887 µs | 865 µs | 908 µs | median | 164 |
| <a id="in-bytes-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-fill | 1.71 MB | 1.71 MB | 1.71 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-keygen | 128 kB | 128 kB | 128 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-later | 190 kB | 181 kB | 199 kB | mean | 164 |
| <a id="in-bytes-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-offline | 170 kB | 163 kB | 179 kB | mean | 164 |
| <a id="in-bytes-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-online | 19.3 kB | 18.7 kB | 20.1 kB | mean | 164 |
| <a id="nonces-used-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>nonces-used | 1.58 | 1.51 | 1.65 | mean | 164 |
| <a id="rounds-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-fill | 41 | 41 | 41 | mean | 2 |
| <a id="rounds-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-offline | 41 | 41 | 41 | mean | 32 |
| <a id="rounds-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online | 15 | 14.4 | 15.6 | mean | 164 |
| <a id="rounds-online-p90-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online-p90 | 29 | 12 | 49 | p90 | 164 |
| <a id="store-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store | 180 kB | 180 kB | 180 kB | mean | 2 |
| <a id="store-pool-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store-pool | 772 kB | 772 kB | 772 kB | mean | 1 |
| <a id="verify-bytes-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall | 26.5 ms | 25.8 ms | 27.2 ms | median | 164 |
| <a id="wall-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-fill | 247 ms | 246 ms | 249 ms | median | 2 |
| <a id="wall-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-keygen | 17 ms | 16.9 ms | 17.1 ms | median | 2 |
| <a id="wall-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-offline | 25.1 ms | 24.4 ms | 25.7 ms | median | 164 |
| <a id="wall-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online | 1.46 ms | 1.42 ms | 1.49 ms | median | 164 |
| <a id="wall-online-p90-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online-p90 | 2.68 ms | 1.16 ms | 4.49 ms | p90 | 164 |

<a id="t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>

## t = 5, n = 9, f = 4, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>accept | 0.169 | 0.163 | 0.176 | mean | 880 |
| <a id="attempts-used-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>attempts-used | 6.87 | 6.65 | 7.11 | mean | 149 |
| <a id="bytes-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-fill | 949 kB | 949 kB | 949 kB | mean | 2 |
| <a id="bytes-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-keygen | 128 kB | 128 kB | 128 kB | mean | 2 |
| <a id="bytes-later-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-later | 138 kB | 135 kB | 141 kB | mean | 149 |
| <a id="bytes-later-helper-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-later-helper | 93.7 kB | 91.9 kB | 95.8 kB | mean | 149 |
| <a id="bytes-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-offline | 106 kB | 104 kB | 109 kB | mean | 149 |
| <a id="bytes-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-online | 31.6 kB | 31 kB | 32.2 kB | mean | 149 |
| <a id="coordinator-bytes-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-fill | 15.4 MB | 15.4 MB | 15.4 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-keygen | 1.15 MB | 1.15 MB | 1.15 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-later | 1.78 MB | 1.74 MB | 1.82 MB | mean | 149 |
| <a id="coordinator-bytes-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-offline | 1.67 MB | 1.64 MB | 1.71 MB | mean | 149 |
| <a id="coordinator-bytes-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-online | 103 kB | 102 kB | 105 kB | mean | 149 |
| <a id="cores-used-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cores-used | 4.11 | 4.01 | 4.21 | mean | 149 |
| <a id="cpu-coordinator-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator | 2.03 ms | 2 ms | 2.06 ms | median | 149 |
| <a id="cpu-coordinator-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-fill | 9.83 ms | 9.79 ms | 9.87 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-keygen | 2.75 ms | 2.74 ms | 2.75 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-offline | 1.46 ms | 1.43 ms | 1.49 ms | median | 149 |
| <a id="cpu-coordinator-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-online | 569 µs | 563 µs | 576 µs | median | 149 |
| <a id="cpu-party-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party | 26.5 ms | 26.1 ms | 26.9 ms | median | 149 |
| <a id="cpu-party-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-fill | 234 ms | 233 ms | 235 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-keygen | 12.6 ms | 12.6 ms | 12.7 ms | median | 2 |
| <a id="cpu-party-mean-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean | 25.1 ms | 24.8 ms | 25.4 ms | median | 149 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-keygen | 12.1 ms | 12 ms | 12.1 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-offline | 24.6 ms | 24.3 ms | 24.9 ms | median | 149 |
| <a id="cpu-party-mean-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-online | 923 µs | 914 µs | 933 µs | median | 149 |
| <a id="cpu-party-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-offline | 25.5 ms | 25.1 ms | 25.9 ms | median | 149 |
| <a id="cpu-party-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-online | 972 µs | 962 µs | 982 µs | median | 149 |
| <a id="in-bytes-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-fill | 1.71 MB | 1.71 MB | 1.71 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-keygen | 128 kB | 128 kB | 128 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-later | 207 kB | 203 kB | 211 kB | mean | 149 |
| <a id="in-bytes-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-offline | 186 kB | 182 kB | 190 kB | mean | 149 |
| <a id="in-bytes-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-online | 20.7 kB | 20.4 kB | 21 kB | mean | 149 |
| <a id="nonces-used-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>nonces-used | 1.7 | 1.7 | 1.71 | mean | 149 |
| <a id="rounds-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-fill | 41 | 41 | 41 | mean | 2 |
| <a id="rounds-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-offline | 41 | 41 | 41 | mean | 32 |
| <a id="rounds-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-online | 16.2 | 15.9 | 16.5 | mean | 149 |
| <a id="rounds-online-p90-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-online-p90 | 31.4 | 11 | 74 | p90 | 149 |
| <a id="store-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>store | 179 kB | 179 kB | 179 kB | mean | 2 |
| <a id="store-pool-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>store-pool | 772 kB | 772 kB | 772 kB | mean | 1 |
| <a id="verify-bytes-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall | 29.5 ms | 29.1 ms | 29.8 ms | median | 149 |
| <a id="wall-fill-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-fill | 249 ms | 248 ms | 251 ms | median | 2 |
| <a id="wall-keygen-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-keygen | 15.6 ms | 15.6 ms | 15.6 ms | median | 2 |
| <a id="wall-offline-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-offline | 27.9 ms | 27.5 ms | 28.2 ms | median | 149 |
| <a id="wall-online-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-online | 1.59 ms | 1.58 ms | 1.61 ms | median | 149 |
| <a id="wall-online-p90-t5-n9-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-online-p90 | 3.04 ms | 1.16 ms | 6.97 ms | p90 | 149 |

<a id="t5-n9-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 5, n = 9, f = 4, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n9-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-first | 216 kB | 143 kB | 493 kB | mean | 14 |
| <a id="wall-first-t5-n9-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-first | 44.5 ms | 43.9 ms | 73.8 ms | median | 14 |

<a id="t5-n9-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>

## t = 5, n = 9, f = 4, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n9-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>bytes-first | 239 kB | 142 kB | 488 kB | mean | 14 |
| <a id="wall-first-t5-n9-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>wall-first | 65.9 ms | 45.7 ms | 90.1 ms | median | 14 |

<a id="t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>

## t = 4, n = 10, f = 3, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, slots = 4, approve = 7

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>accept | 0.199 | 0.19 | 0.208 | mean | 1127 |
| <a id="attempts-used-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>attempts-used | 6 | 5.8 | 6.22 | mean | 224 |
| <a id="bytes-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>bytes-fill | 439 kB | 439 kB | 439 kB | mean | 14 |
| <a id="bytes-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>bytes-keygen | 137 kB | 137 kB | 137 kB | mean | 2 |
| <a id="bytes-later-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>bytes-later | 45.3 kB | 44.5 kB | 46.3 kB | mean | 224 |
| <a id="bytes-later-helper-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>bytes-later-helper | 40.2 kB | 39.6 kB | 40.9 kB | mean | 224 |
| <a id="bytes-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>bytes-offline | 40.2 kB | 39.6 kB | 40.9 kB | mean | 224 |
| <a id="bytes-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>bytes-online | 16.4 kB | 16.1 kB | 16.7 kB | mean | 224 |
| <a id="bytes-online-on-turn-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>bytes-online-on-turn | 27.9 kB | 27.5 kB | 28.3 kB | mean | 224 |
| <a id="coordinator-bytes-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>coordinator-bytes-fill | 17.1 MB | 17.1 MB | 17.1 MB | mean | 14 |
| <a id="coordinator-bytes-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>coordinator-bytes-keygen | 1.37 MB | 1.37 MB | 1.37 MB | mean | 2 |
| <a id="coordinator-bytes-later-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>coordinator-bytes-later | 1.69 MB | 1.66 MB | 1.72 MB | mean | 224 |
| <a id="coordinator-bytes-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>coordinator-bytes-offline | 1.61 MB | 1.59 MB | 1.64 MB | mean | 224 |
| <a id="coordinator-bytes-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>coordinator-bytes-online | 74.8 kB | 74.1 kB | 75.6 kB | mean | 224 |
| <a id="cores-used-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cores-used | 3.53 | 3.46 | 3.62 | mean | 224 |
| <a id="cpu-coordinator-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-coordinator | 2.34 ms | 2.29 ms | 2.4 ms | median | 224 |
| <a id="cpu-coordinator-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-coordinator-fill | 14.4 ms | 14.2 ms | 14.6 ms | median | 14 |
| <a id="cpu-coordinator-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-coordinator-keygen | 3.27 ms | 3.22 ms | 3.32 ms | median | 2 |
| <a id="cpu-coordinator-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-coordinator-offline | 1.86 ms | 1.81 ms | 1.9 ms | median | 224 |
| <a id="cpu-coordinator-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-coordinator-online | 487 µs | 479 µs | 494 µs | median | 224 |
| <a id="cpu-party-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-party | 21.1 ms | 20.7 ms | 21.4 ms | median | 224 |
| <a id="cpu-party-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-party-fill | 226 ms | 221 ms | 233 ms | median | 14 |
| <a id="cpu-party-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-party-keygen | 14.8 ms | 14.8 ms | 14.8 ms | median | 2 |
| <a id="cpu-party-mean-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-party-mean | 16.9 ms | 16.7 ms | 17.2 ms | median | 224 |
| <a id="cpu-party-mean-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-party-mean-keygen | 14.5 ms | 14.4 ms | 14.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-party-mean-offline | 16.6 ms | 16.3 ms | 16.9 ms | median | 224 |
| <a id="cpu-party-mean-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-party-mean-online | 453 µs | 448 µs | 459 µs | median | 224 |
| <a id="cpu-party-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-party-offline | 21.1 ms | 20.7 ms | 21.4 ms | median | 224 |
| <a id="cpu-party-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>cpu-party-online | 478 µs | 471 µs | 485 µs | median | 224 |
| <a id="in-bytes-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>in-bytes-fill | 1.81 MB | 1.81 MB | 1.81 MB | mean | 14 |
| <a id="in-bytes-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>in-bytes-keygen | 137 kB | 137 kB | 137 kB | mean | 2 |
| <a id="in-bytes-later-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>in-bytes-later | 177 kB | 175 kB | 180 kB | mean | 224 |
| <a id="in-bytes-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>in-bytes-offline | 166 kB | 164 kB | 169 kB | mean | 224 |
| <a id="in-bytes-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>in-bytes-online | 11 kB | 10.9 kB | 11.1 kB | mean | 224 |
| <a id="nonces-used-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>nonces-used | 1.61 | 1.57 | 1.64 | mean | 224 |
| <a id="rounds-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>rounds-fill | 34 | 34 | 34 | mean | 14 |
| <a id="rounds-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>rounds-keygen | 11 | 11 | 11 | mean | 2 |
| <a id="rounds-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>rounds-offline | 34 | 34 | 34 | mean | 42 |
| <a id="rounds-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>rounds-online | 15.4 | 15.2 | 15.7 | mean | 224 |
| <a id="rounds-online-p90-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>rounds-online-p90 | 28 | 12 | 69 | p90 | 224 |
| <a id="store-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>store | 197 kB | 197 kB | 197 kB | mean | 2 |
| <a id="store-pool-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>store-pool | 5.08 MB | 5.08 MB | 5.08 MB | mean | 1 |
| <a id="verify-bytes-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>wall | 25.7 ms | 25.2 ms | 26.2 ms | median | 224 |
| <a id="wall-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>wall-fill | 250 ms | 246 ms | 259 ms | median | 14 |
| <a id="wall-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>wall-keygen | 18.6 ms | 18.5 ms | 18.7 ms | median | 2 |
| <a id="wall-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>wall-offline | 24.3 ms | 23.8 ms | 24.8 ms | median | 224 |
| <a id="wall-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>wall-online | 1.37 ms | 1.35 ms | 1.39 ms | median | 224 |
| <a id="wall-online-p90-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>wall-online-p90 | 2.47 ms | 1.07 ms | 5.83 ms | p90 | 224 |

<a id="t4-n10-f3-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>

## t = 4, n = 10, f = 3, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, slots = 4, approve = 7

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t4-n10-f3-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>bytes-first | 80.8 kB | 64.9 kB | 114 kB | mean | 12 |
| <a id="wall-first-t4-n10-f3-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots4-approve7"></a>wall-first | 43.9 ms | 43.5 ms | 69.2 ms | median | 12 |

<a id="t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>

## t = 4, n = 10, f = 3, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, slots = 4, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>accept | 0.191 | 0.183 | 0.198 | mean | 865 |
| <a id="attempts-used-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>attempts-used | 6.21 | 6.02 | 6.4 | mean | 165 |
| <a id="bytes-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>bytes-fill | 344 kB | 344 kB | 344 kB | mean | 2 |
| <a id="bytes-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>bytes-keygen | 137 kB | 137 kB | 137 kB | mean | 2 |
| <a id="bytes-later-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>bytes-later | 59.9 kB | 57.6 kB | 62.4 kB | mean | 165 |
| <a id="bytes-later-helper-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>bytes-later-helper | 33.5 kB | 32.1 kB | 35.1 kB | mean | 165 |
| <a id="bytes-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>bytes-offline | 33.5 kB | 32.1 kB | 35.1 kB | mean | 165 |
| <a id="bytes-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>bytes-online | 29 kB | 27.8 kB | 30.3 kB | mean | 165 |
| <a id="coordinator-bytes-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>coordinator-bytes-fill | 16.2 MB | 16.2 MB | 16.2 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>coordinator-bytes-keygen | 1.37 MB | 1.37 MB | 1.37 MB | mean | 2 |
| <a id="coordinator-bytes-later-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>coordinator-bytes-later | 1.68 MB | 1.61 MB | 1.76 MB | mean | 165 |
| <a id="coordinator-bytes-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>coordinator-bytes-offline | 1.61 MB | 1.53 MB | 1.68 MB | mean | 165 |
| <a id="coordinator-bytes-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>coordinator-bytes-online | 77 kB | 74.3 kB | 79.9 kB | mean | 165 |
| <a id="cores-used-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cores-used | 3.71 | 3.56 | 3.87 | mean | 165 |
| <a id="cpu-coordinator-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-coordinator | 3.14 ms | 3.09 ms | 3.19 ms | median | 165 |
| <a id="cpu-coordinator-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-coordinator-fill | 19.6 ms | 19.4 ms | 19.7 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-coordinator-keygen | 5.63 ms | 5.53 ms | 5.73 ms | median | 2 |
| <a id="cpu-coordinator-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-coordinator-offline | 2.66 ms | 2.62 ms | 2.7 ms | median | 165 |
| <a id="cpu-coordinator-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-coordinator-online | 479 µs | 471 µs | 486 µs | median | 165 |
| <a id="cpu-party-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-party | 20 ms | 19.6 ms | 20.4 ms | median | 165 |
| <a id="cpu-party-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-party-fill | 199 ms | 198 ms | 200 ms | median | 2 |
| <a id="cpu-party-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-party-keygen | 16.4 ms | 16.4 ms | 16.4 ms | median | 2 |
| <a id="cpu-party-mean-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-party-mean | 18.3 ms | 17.9 ms | 18.6 ms | median | 165 |
| <a id="cpu-party-mean-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-party-mean-keygen | 16.1 ms | 16 ms | 16.1 ms | median | 2 |
| <a id="cpu-party-mean-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-party-mean-offline | 18 ms | 17.6 ms | 18.3 ms | median | 165 |
| <a id="cpu-party-mean-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-party-mean-online | 743 µs | 729 µs | 758 µs | median | 165 |
| <a id="cpu-party-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-party-offline | 20 ms | 19.6 ms | 20.4 ms | median | 165 |
| <a id="cpu-party-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>cpu-party-online | 778 µs | 764 µs | 791 µs | median | 165 |
| <a id="in-bytes-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>in-bytes-fill | 1.72 MB | 1.72 MB | 1.72 MB | mean | 2 |
| <a id="in-bytes-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>in-bytes-keygen | 137 kB | 137 kB | 137 kB | mean | 2 |
| <a id="in-bytes-later-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>in-bytes-later | 189 kB | 181 kB | 198 kB | mean | 165 |
| <a id="in-bytes-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>in-bytes-offline | 170 kB | 162 kB | 178 kB | mean | 165 |
| <a id="in-bytes-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>in-bytes-online | 19.3 kB | 18.6 kB | 20 kB | mean | 165 |
| <a id="nonces-used-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>nonces-used | 1.65 | 1.54 | 1.76 | mean | 165 |
| <a id="rounds-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>rounds-fill | 34 | 34 | 34 | mean | 2 |
| <a id="rounds-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>rounds-keygen | 11 | 11 | 11 | mean | 2 |
| <a id="rounds-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>rounds-offline | 34 | 34 | 34 | mean | 32 |
| <a id="rounds-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>rounds-online | 14.9 | 14.4 | 15.5 | mean | 165 |
| <a id="rounds-online-p90-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>rounds-online-p90 | 33.6 | 10 | 55 | p90 | 165 |
| <a id="store-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>store | 198 kB | 198 kB | 198 kB | mean | 2 |
| <a id="store-pool-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>store-pool | 825 kB | 825 kB | 825 kB | mean | 1 |
| <a id="verify-bytes-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>wall | 25.5 ms | 25 ms | 25.9 ms | median | 165 |
| <a id="wall-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>wall-fill | 233 ms | 230 ms | 235 ms | median | 2 |
| <a id="wall-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>wall-keygen | 22.8 ms | 22.6 ms | 22.9 ms | median | 2 |
| <a id="wall-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>wall-offline | 24.2 ms | 23.7 ms | 24.6 ms | median | 165 |
| <a id="wall-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>wall-online | 1.29 ms | 1.27 ms | 1.31 ms | median | 165 |
| <a id="wall-online-p90-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>wall-online-p90 | 2.85 ms | 924 µs | 4.72 ms | p90 | 165 |

<a id="t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>

## t = 4, n = 10, f = 3, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, slots = 4

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>accept | 0.187 | 0.171 | 0.203 | mean | 867 |
| <a id="attempts-used-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>attempts-used | 6.32 | 5.89 | 6.83 | mean | 162 |
| <a id="bytes-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-fill | 344 kB | 344 kB | 344 kB | mean | 2 |
| <a id="bytes-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-keygen | 137 kB | 137 kB | 137 kB | mean | 2 |
| <a id="bytes-later-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-later | 58.6 kB | 54.1 kB | 63.8 kB | mean | 162 |
| <a id="bytes-later-helper-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-later-helper | 33.6 kB | 30.9 kB | 36.8 kB | mean | 162 |
| <a id="bytes-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-offline | 33.6 kB | 30.9 kB | 36.8 kB | mean | 162 |
| <a id="bytes-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-online | 29 kB | 26.8 kB | 31.6 kB | mean | 162 |
| <a id="coordinator-bytes-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>coordinator-bytes-fill | 16.2 MB | 16.2 MB | 16.2 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>coordinator-bytes-keygen | 1.37 MB | 1.37 MB | 1.37 MB | mean | 2 |
| <a id="coordinator-bytes-later-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>coordinator-bytes-later | 1.69 MB | 1.55 MB | 1.84 MB | mean | 162 |
| <a id="coordinator-bytes-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>coordinator-bytes-offline | 1.61 MB | 1.48 MB | 1.76 MB | mean | 162 |
| <a id="coordinator-bytes-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>coordinator-bytes-online | 77.4 kB | 71.9 kB | 83.6 kB | mean | 162 |
| <a id="cores-used-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cores-used | 3.77 | 3.44 | 4.14 | mean | 162 |
| <a id="cpu-coordinator-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-coordinator | 2.57 ms | 2.47 ms | 2.66 ms | median | 162 |
| <a id="cpu-coordinator-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-coordinator-fill | 14.5 ms | 14.3 ms | 14.6 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-coordinator-keygen | 3.21 ms | 3.18 ms | 3.23 ms | median | 2 |
| <a id="cpu-coordinator-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-coordinator-offline | 2.08 ms | 2 ms | 2.16 ms | median | 162 |
| <a id="cpu-coordinator-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-coordinator-online | 485 µs | 468 µs | 502 µs | median | 162 |
| <a id="cpu-party-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party | 20.3 ms | 19.4 ms | 21.2 ms | median | 162 |
| <a id="cpu-party-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-fill | 198 ms | 198 ms | 199 ms | median | 2 |
| <a id="cpu-party-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-keygen | 14.6 ms | 14.6 ms | 14.6 ms | median | 2 |
| <a id="cpu-party-mean-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-mean | 18.4 ms | 17.6 ms | 19.2 ms | median | 162 |
| <a id="cpu-party-mean-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-mean-keygen | 14.2 ms | 14.2 ms | 14.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-mean-offline | 18.1 ms | 17.4 ms | 18.9 ms | median | 162 |
| <a id="cpu-party-mean-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-mean-online | 754 µs | 724 µs | 784 µs | median | 162 |
| <a id="cpu-party-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-offline | 20.3 ms | 19.4 ms | 21.2 ms | median | 162 |
| <a id="cpu-party-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-online | 789 µs | 758 µs | 820 µs | median | 162 |
| <a id="in-bytes-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>in-bytes-fill | 1.72 MB | 1.72 MB | 1.72 MB | mean | 2 |
| <a id="in-bytes-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>in-bytes-keygen | 137 kB | 137 kB | 137 kB | mean | 2 |
| <a id="in-bytes-later-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>in-bytes-later | 189 kB | 174 kB | 207 kB | mean | 162 |
| <a id="in-bytes-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>in-bytes-offline | 170 kB | 156 kB | 186 kB | mean | 162 |
| <a id="in-bytes-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>in-bytes-online | 19.3 kB | 18 kB | 20.9 kB | mean | 162 |
| <a id="nonces-used-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>nonces-used | 1.57 | 1.45 | 1.72 | mean | 162 |
| <a id="rounds-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-fill | 34 | 34 | 34 | mean | 2 |
| <a id="rounds-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-keygen | 11 | 11 | 11 | mean | 2 |
| <a id="rounds-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-offline | 34 | 34 | 34 | mean | 32 |
| <a id="rounds-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-online | 15 | 13.9 | 16.3 | mean | 162 |
| <a id="rounds-online-p90-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-online-p90 | 29.9 | 10 | 65 | p90 | 162 |
| <a id="store-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>store | 197 kB | 197 kB | 197 kB | mean | 2 |
| <a id="store-pool-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>store-pool | 825 kB | 825 kB | 825 kB | mean | 1 |
| <a id="verify-bytes-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>wall | 25.1 ms | 24 ms | 26.2 ms | median | 162 |
| <a id="wall-fill-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-fill | 226 ms | 226 ms | 226 ms | median | 2 |
| <a id="wall-keygen-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-keygen | 18.3 ms | 18.2 ms | 18.3 ms | median | 2 |
| <a id="wall-offline-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-offline | 23.8 ms | 22.7 ms | 24.9 ms | median | 162 |
| <a id="wall-online-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-online | 1.31 ms | 1.26 ms | 1.35 ms | median | 162 |
| <a id="wall-online-p90-t4-n10-f3-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-online-p90 | 2.41 ms | 941 µs | 5.38 ms | p90 | 162 |

<a id="t4-n10-f3-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>

## t = 4, n = 10, f = 3, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, slots = 4, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t4-n10-f3-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>bytes-first | 63.1 kB | 52 kB | 96.8 kB | mean | 12 |
| <a id="wall-first-t4-n10-f3-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots4-guards-yes"></a>wall-first | 45.9 ms | 45.1 ms | 56.5 ms | median | 12 |

<a id="t4-n10-f3-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots4"></a>

## t = 4, n = 10, f = 3, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, slots = 4

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t4-n10-f3-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-first | 101 kB | 52.1 kB | 233 kB | mean | 12 |
| <a id="wall-first-t4-n10-f3-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-first | 73.9 ms | 43.7 ms | 95.8 ms | median | 12 |

<a id="t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>

## t = 5, n = 13, f = 4, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, slots = 5, approve = 9

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>accept | 0.202 | 0.173 | 0.233 | mean | 959 |
| <a id="attempts-used-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>attempts-used | 5.94 | 5.29 | 6.78 | mean | 194 |
| <a id="bytes-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>bytes-fill | 459 kB | 459 kB | 459 kB | mean | 18 |
| <a id="bytes-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>bytes-keygen | 179 kB | 179 kB | 179 kB | mean | 2 |
| <a id="bytes-later-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>bytes-later | 44.4 kB | 40.6 kB | 49.3 kB | mean | 194 |
| <a id="bytes-later-helper-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>bytes-later-helper | 41.7 kB | 38.1 kB | 46.3 kB | mean | 194 |
| <a id="bytes-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>bytes-offline | 41.7 kB | 38.1 kB | 46.3 kB | mean | 194 |
| <a id="bytes-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>bytes-online | 15.9 kB | 14.8 kB | 17.5 kB | mean | 194 |
| <a id="bytes-online-on-turn-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>bytes-online-on-turn | 27.7 kB | 25.6 kB | 30.5 kB | mean | 194 |
| <a id="coordinator-bytes-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>coordinator-bytes-fill | 29.1 MB | 29.1 MB | 29.1 MB | mean | 18 |
| <a id="coordinator-bytes-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>coordinator-bytes-keygen | 2.32 MB | 2.32 MB | 2.32 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>coordinator-bytes-later | 2.77 MB | 2.54 MB | 3.08 MB | mean | 194 |
| <a id="coordinator-bytes-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>coordinator-bytes-offline | 2.68 MB | 2.45 MB | 2.98 MB | mean | 194 |
| <a id="coordinator-bytes-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>coordinator-bytes-online | 93.4 kB | 87.2 kB | 101 kB | mean | 194 |
| <a id="cores-used-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cores-used | 3.51 | 3.13 | 4 | mean | 194 |
| <a id="cpu-coordinator-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-coordinator | 3.38 ms | 3.18 ms | 3.58 ms | median | 194 |
| <a id="cpu-coordinator-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-coordinator-fill | 22 ms | 21.6 ms | 23.7 ms | median | 18 |
| <a id="cpu-coordinator-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-coordinator-keygen | 4.93 ms | 4.91 ms | 4.94 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-coordinator-offline | 2.84 ms | 2.66 ms | 3.03 ms | median | 194 |
| <a id="cpu-coordinator-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-coordinator-online | 538 µs | 517 µs | 558 µs | median | 194 |
| <a id="cpu-party-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-party | 44.2 ms | 42.1 ms | 46.4 ms | median | 194 |
| <a id="cpu-party-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-party-fill | 461 ms | 459 ms | 467 ms | median | 18 |
| <a id="cpu-party-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-party-keygen | 46.2 ms | 46.2 ms | 46.2 ms | median | 2 |
| <a id="cpu-party-mean-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-party-mean | 38.6 ms | 36.7 ms | 40.5 ms | median | 194 |
| <a id="cpu-party-mean-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-party-mean-keygen | 45 ms | 45 ms | 45.1 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-party-mean-offline | 38.2 ms | 36.3 ms | 40.1 ms | median | 194 |
| <a id="cpu-party-mean-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-party-mean-online | 521 µs | 498 µs | 544 µs | median | 194 |
| <a id="cpu-party-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-party-offline | 44.2 ms | 42.1 ms | 46.4 ms | median | 194 |
| <a id="cpu-party-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>cpu-party-online | 555 µs | 529 µs | 582 µs | median | 194 |
| <a id="in-bytes-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>in-bytes-fill | 2.33 MB | 2.33 MB | 2.33 MB | mean | 18 |
| <a id="in-bytes-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>in-bytes-keygen | 179 kB | 179 kB | 179 kB | mean | 2 |
| <a id="in-bytes-later-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>in-bytes-later | 223 kB | 204 kB | 247 kB | mean | 194 |
| <a id="in-bytes-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>in-bytes-offline | 212 kB | 194 kB | 236 kB | mean | 194 |
| <a id="in-bytes-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>in-bytes-online | 10.7 kB | 10.1 kB | 11.6 kB | mean | 194 |
| <a id="nonces-used-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>nonces-used | 1.62 | 1.61 | 1.65 | mean | 194 |
| <a id="rounds-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>rounds-fill | 34 | 34 | 34 | mean | 18 |
| <a id="rounds-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>rounds-keygen | 11 | 11 | 11 | mean | 2 |
| <a id="rounds-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>rounds-offline | 34 | 34 | 34 | mean | 36 |
| <a id="rounds-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>rounds-online | 15.4 | 14.2 | 16.9 | mean | 194 |
| <a id="rounds-online-p90-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>rounds-online-p90 | 28 | 13 | 58 | p90 | 194 |
| <a id="store-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>store | 265 kB | 265 kB | 265 kB | mean | 2 |
| <a id="store-pool-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>store-pool | 9.88 MB | 9.88 MB | 9.88 MB | mean | 1 |
| <a id="verify-bytes-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>wall | 50.6 ms | 48.1 ms | 53.2 ms | median | 194 |
| <a id="wall-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>wall-fill | 504 ms | 501 ms | 514 ms | median | 18 |
| <a id="wall-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>wall-keygen | 51.7 ms | 51.6 ms | 51.7 ms | median | 2 |
| <a id="wall-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>wall-offline | 49 ms | 46.5 ms | 51.5 ms | median | 194 |
| <a id="wall-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>wall-online | 1.61 ms | 1.54 ms | 1.68 ms | median | 194 |
| <a id="wall-online-p90-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>wall-online-p90 | 2.92 ms | 1.29 ms | 5.77 ms | p90 | 194 |

<a id="t5-n13-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>

## t = 5, n = 13, f = 4, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, slots = 5, approve = 9

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n13-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>bytes-first | 90.6 kB | 67.9 kB | 134 kB | mean | 8 |
| <a id="wall-first-t5-n13-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots5-approve9"></a>wall-first | 120 ms | 93.2 ms | 154 ms | median | 8 |

<a id="t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>

## t = 5, n = 13, f = 4, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, slots = 5, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>accept | 0.172 | 0.164 | 0.181 | mean | 876 |
| <a id="attempts-used-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>attempts-used | 6.78 | 6.48 | 7.11 | mean | 151 |
| <a id="bytes-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>bytes-fill | 357 kB | 357 kB | 357 kB | mean | 2 |
| <a id="bytes-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>bytes-keygen | 180 kB | 180 kB | 180 kB | mean | 2 |
| <a id="bytes-later-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>bytes-later | 66.3 kB | 64.5 kB | 68.2 kB | mean | 151 |
| <a id="bytes-later-helper-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>bytes-later-helper | 37.5 kB | 36.7 kB | 38.4 kB | mean | 151 |
| <a id="bytes-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>bytes-offline | 37.5 kB | 36.7 kB | 38.4 kB | mean | 151 |
| <a id="bytes-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>bytes-online | 31.3 kB | 30.6 kB | 32 kB | mean | 151 |
| <a id="coordinator-bytes-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>coordinator-bytes-fill | 26.2 MB | 26.2 MB | 26.2 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>coordinator-bytes-keygen | 2.32 MB | 2.32 MB | 2.32 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>coordinator-bytes-later | 2.85 MB | 2.79 MB | 2.92 MB | mean | 151 |
| <a id="coordinator-bytes-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>coordinator-bytes-offline | 2.75 MB | 2.69 MB | 2.82 MB | mean | 151 |
| <a id="coordinator-bytes-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>coordinator-bytes-online | 103 kB | 101 kB | 104 kB | mean | 151 |
| <a id="cores-used-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cores-used | 4.08 | 3.96 | 4.2 | mean | 151 |
| <a id="cpu-coordinator-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-coordinator | 4.79 ms | 4.71 ms | 4.87 ms | median | 151 |
| <a id="cpu-coordinator-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-coordinator-fill | 29 ms | 28.9 ms | 29.1 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-coordinator-keygen | 8.81 ms | 8.71 ms | 8.92 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-coordinator-offline | 4.22 ms | 4.15 ms | 4.3 ms | median | 151 |
| <a id="cpu-coordinator-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-coordinator-online | 570 µs | 564 µs | 577 µs | median | 151 |
| <a id="cpu-party-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-party | 47.5 ms | 46.9 ms | 48.1 ms | median | 151 |
| <a id="cpu-party-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-party-fill | 438 ms | 436 ms | 439 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-party-keygen | 48.4 ms | 48.3 ms | 48.5 ms | median | 2 |
| <a id="cpu-party-mean-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-party-mean | 44.1 ms | 43.6 ms | 44.7 ms | median | 151 |
| <a id="cpu-party-mean-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-party-mean-keygen | 47.3 ms | 47.3 ms | 47.3 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-party-mean-offline | 43.8 ms | 43.2 ms | 44.3 ms | median | 151 |
| <a id="cpu-party-mean-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-party-mean-online | 943 µs | 933 µs | 954 µs | median | 151 |
| <a id="cpu-party-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-party-offline | 47.5 ms | 46.9 ms | 48.1 ms | median | 151 |
| <a id="cpu-party-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>cpu-party-online | 993 µs | 982 µs | 1 ms | median | 151 |
| <a id="in-bytes-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>in-bytes-fill | 2.1 MB | 2.1 MB | 2.1 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>in-bytes-keygen | 179 kB | 179 kB | 179 kB | mean | 2 |
| <a id="in-bytes-later-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>in-bytes-later | 241 kB | 236 kB | 247 kB | mean | 151 |
| <a id="in-bytes-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>in-bytes-offline | 220 kB | 216 kB | 226 kB | mean | 151 |
| <a id="in-bytes-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>in-bytes-online | 20.6 kB | 20.3 kB | 20.9 kB | mean | 151 |
| <a id="nonces-used-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>nonces-used | 1.69 | 1.67 | 1.71 | mean | 151 |
| <a id="rounds-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>rounds-fill | 34 | 34 | 34 | mean | 2 |
| <a id="rounds-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>rounds-keygen | 11 | 11 | 11 | mean | 2 |
| <a id="rounds-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>rounds-offline | 34 | 34 | 34 | mean | 32 |
| <a id="rounds-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>rounds-online | 16.1 | 15.7 | 16.4 | mean | 151 |
| <a id="rounds-online-p90-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>rounds-online-p90 | 30 | 12 | 53 | p90 | 151 |
| <a id="store-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>store | 266 kB | 266 kB | 266 kB | mean | 2 |
| <a id="store-pool-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>store-pool | 1.25 MB | 1.25 MB | 1.25 MB | mean | 1 |
| <a id="verify-bytes-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>wall | 55.7 ms | 55 ms | 56.5 ms | median | 151 |
| <a id="wall-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>wall-fill | 483 ms | 483 ms | 484 ms | median | 2 |
| <a id="wall-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>wall-keygen | 58 ms | 58 ms | 58 ms | median | 2 |
| <a id="wall-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>wall-offline | 54.1 ms | 53.4 ms | 54.8 ms | median | 151 |
| <a id="wall-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>wall-online | 1.62 ms | 1.6 ms | 1.64 ms | median | 151 |
| <a id="wall-online-p90-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>wall-online-p90 | 2.99 ms | 1.31 ms | 5.21 ms | p90 | 151 |

<a id="t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>

## t = 5, n = 13, f = 4, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, slots = 5

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>accept | 0.18 | 0.178 | 0.182 | mean | 871 |
| <a id="attempts-used-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>attempts-used | 6.52 | 6.48 | 6.56 | mean | 157 |
| <a id="bytes-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-fill | 357 kB | 357 kB | 357 kB | mean | 2 |
| <a id="bytes-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-keygen | 179 kB | 179 kB | 179 kB | mean | 2 |
| <a id="bytes-later-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-later | 61.4 kB | 61.3 kB | 61.5 kB | mean | 157 |
| <a id="bytes-later-helper-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-later-helper | 36 kB | 35.9 kB | 36.1 kB | mean | 157 |
| <a id="bytes-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-offline | 36 kB | 35.9 kB | 36.1 kB | mean | 157 |
| <a id="bytes-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-online | 30.1 kB | 30 kB | 30.2 kB | mean | 157 |
| <a id="coordinator-bytes-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>coordinator-bytes-fill | 26.2 MB | 26.2 MB | 26.2 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>coordinator-bytes-keygen | 2.32 MB | 2.32 MB | 2.32 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>coordinator-bytes-later | 2.74 MB | 2.73 MB | 2.75 MB | mean | 157 |
| <a id="coordinator-bytes-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>coordinator-bytes-offline | 2.64 MB | 2.63 MB | 2.65 MB | mean | 157 |
| <a id="coordinator-bytes-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>coordinator-bytes-online | 99.4 kB | 99.1 kB | 99.7 kB | mean | 157 |
| <a id="cores-used-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cores-used | 3.92 | 3.91 | 3.92 | mean | 157 |
| <a id="cpu-coordinator-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-coordinator | 3.85 ms | 3.82 ms | 3.89 ms | median | 157 |
| <a id="cpu-coordinator-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-coordinator-fill | 26.4 ms | 24.6 ms | 28.2 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-coordinator-keygen | 5.03 ms | 4.98 ms | 5.08 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-coordinator-offline | 3.29 ms | 3.26 ms | 3.32 ms | median | 157 |
| <a id="cpu-coordinator-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-coordinator-online | 561 µs | 560 µs | 561 µs | median | 157 |
| <a id="cpu-party-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party | 45.8 ms | 45.7 ms | 45.9 ms | median | 157 |
| <a id="cpu-party-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-fill | 442 ms | 441 ms | 442 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-keygen | 48.5 ms | 47.3 ms | 49.7 ms | median | 2 |
| <a id="cpu-party-mean-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-mean | 42.5 ms | 42.4 ms | 42.6 ms | median | 157 |
| <a id="cpu-party-mean-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-mean-keygen | 45.3 ms | 45.1 ms | 45.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-mean-offline | 42.2 ms | 42.1 ms | 42.3 ms | median | 157 |
| <a id="cpu-party-mean-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-mean-online | 915 µs | 914 µs | 916 µs | median | 157 |
| <a id="cpu-party-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-offline | 45.8 ms | 45.7 ms | 45.9 ms | median | 157 |
| <a id="cpu-party-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-online | 966 µs | 964 µs | 968 µs | median | 157 |
| <a id="in-bytes-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>in-bytes-fill | 2.1 MB | 2.1 MB | 2.1 MB | mean | 2 |
| <a id="in-bytes-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>in-bytes-keygen | 179 kB | 179 kB | 179 kB | mean | 2 |
| <a id="in-bytes-later-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>in-bytes-later | 231 kB | 231 kB | 232 kB | mean | 157 |
| <a id="in-bytes-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>in-bytes-offline | 211 kB | 211 kB | 212 kB | mean | 157 |
| <a id="in-bytes-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>in-bytes-online | 19.9 kB | 19.8 kB | 19.9 kB | mean | 157 |
| <a id="nonces-used-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>nonces-used | 1.61 | 1.56 | 1.66 | mean | 157 |
| <a id="rounds-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-fill | 34 | 34 | 34 | mean | 2 |
| <a id="rounds-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-keygen | 11 | 11 | 11 | mean | 2 |
| <a id="rounds-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-offline | 34 | 34 | 34 | mean | 32 |
| <a id="rounds-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-online | 15.5 | 15.4 | 15.5 | mean | 157 |
| <a id="rounds-online-p90-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-online-p90 | 26.8 | 12 | 78 | p90 | 157 |
| <a id="store-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>store | 265 kB | 265 kB | 265 kB | mean | 2 |
| <a id="store-pool-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>store-pool | 1.25 MB | 1.25 MB | 1.25 MB | mean | 1 |
| <a id="verify-bytes-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>wall | 53 ms | 52.9 ms | 53.2 ms | median | 157 |
| <a id="wall-fill-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-fill | 486 ms | 483 ms | 488 ms | median | 2 |
| <a id="wall-keygen-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-keygen | 55.1 ms | 53.4 ms | 56.8 ms | median | 2 |
| <a id="wall-offline-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-offline | 51.4 ms | 51.3 ms | 51.6 ms | median | 157 |
| <a id="wall-online-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-online | 1.58 ms | 1.57 ms | 1.58 ms | median | 157 |
| <a id="wall-online-p90-t5-n13-f4-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-online-p90 | 2.79 ms | 1.27 ms | 7.41 ms | p90 | 157 |

<a id="t5-n13-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>

## t = 5, n = 13, f = 4, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, slots = 5, guards = yes

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n13-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>bytes-first | 96.2 kB | 55.5 kB | 249 kB | mean | 8 |
| <a id="wall-first-t5-n13-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots5-guards-yes"></a>wall-first | 105 ms | 104 ms | 138 ms | median | 8 |

<a id="t5-n13-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots5"></a>

## t = 5, n = 13, f = 4, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, slots = 5

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n13-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-first | 74.1 kB | 55.3 kB | 164 kB | mean | 8 |
| <a id="wall-first-t5-n13-f4-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-first | 105 ms | 105 ms | 119 ms | median | 8 |

<a id="t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>

## t = 7, n = 13, f = 6, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, approve = 13

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>accept | 0.186 | 0.164 | 0.208 | mean | 705 |
| <a id="attempts-used-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>attempts-used | 6.36 | 5.78 | 7.07 | mean | 131 |
| <a id="bytes-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>bytes-fill | 1.23 MB | 1.23 MB | 1.23 MB | mean | 26 |
| <a id="bytes-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>bytes-keygen | 187 kB | 187 kB | 187 kB | mean | 2 |
| <a id="bytes-later-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>bytes-later | 139 kB | 125 kB | 157 kB | mean | 131 |
| <a id="bytes-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>bytes-offline | 123 kB | 109 kB | 138 kB | mean | 131 |
| <a id="bytes-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>bytes-online | 17 kB | 15.2 kB | 19.2 kB | mean | 131 |
| <a id="bytes-online-on-turn-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>bytes-online-on-turn | 30 kB | 27.1 kB | 33.6 kB | mean | 131 |
| <a id="coordinator-bytes-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>coordinator-bytes-fill | 28 MB | 28 MB | 28 MB | mean | 26 |
| <a id="coordinator-bytes-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>coordinator-bytes-keygen | 2.44 MB | 2.44 MB | 2.44 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>coordinator-bytes-later | 3.03 MB | 2.72 MB | 3.42 MB | mean | 131 |
| <a id="coordinator-bytes-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>coordinator-bytes-offline | 2.89 MB | 2.59 MB | 3.26 MB | mean | 131 |
| <a id="coordinator-bytes-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>coordinator-bytes-online | 141 kB | 128 kB | 158 kB | mean | 131 |
| <a id="cores-used-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cores-used | 3.84 | 3.41 | 4.37 | mean | 131 |
| <a id="cpu-coordinator-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-coordinator | 2.72 ms | 2.57 ms | 2.88 ms | median | 131 |
| <a id="cpu-coordinator-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-coordinator-fill | 15.1 ms | 15 ms | 15.4 ms | median | 26 |
| <a id="cpu-coordinator-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-coordinator-keygen | 5.09 ms | 5.09 ms | 5.09 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-coordinator-offline | 2.05 ms | 1.93 ms | 2.16 ms | median | 131 |
| <a id="cpu-coordinator-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-coordinator-online | 677 µs | 638 µs | 715 µs | median | 131 |
| <a id="cpu-party-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-party | 50 ms | 47.1 ms | 52.8 ms | median | 131 |
| <a id="cpu-party-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-party-fill | 470 ms | 469 ms | 472 ms | median | 26 |
| <a id="cpu-party-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-party-keygen | 56.9 ms | 56.9 ms | 56.9 ms | median | 2 |
| <a id="cpu-party-mean-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-party-mean | 49.4 ms | 46.5 ms | 52.2 ms | median | 131 |
| <a id="cpu-party-mean-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-party-mean-keygen | 56.2 ms | 56.2 ms | 56.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-party-mean-offline | 48.7 ms | 45.9 ms | 51.5 ms | median | 131 |
| <a id="cpu-party-mean-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-party-mean-online | 669 µs | 632 µs | 706 µs | median | 131 |
| <a id="cpu-party-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-party-offline | 49.2 ms | 46.4 ms | 52.1 ms | median | 131 |
| <a id="cpu-party-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>cpu-party-online | 733 µs | 702 µs | 764 µs | median | 131 |
| <a id="in-bytes-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>in-bytes-fill | 2.15 MB | 2.15 MB | 2.15 MB | mean | 26 |
| <a id="in-bytes-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>in-bytes-keygen | 188 kB | 188 kB | 188 kB | mean | 2 |
| <a id="in-bytes-later-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>in-bytes-later | 234 kB | 209 kB | 264 kB | mean | 131 |
| <a id="in-bytes-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>in-bytes-offline | 222 kB | 199 kB | 251 kB | mean | 131 |
| <a id="in-bytes-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>in-bytes-online | 11.4 kB | 10.3 kB | 12.7 kB | mean | 131 |
| <a id="nonces-used-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>nonces-used | 1.73 | 1.54 | 1.97 | mean | 131 |
| <a id="rounds-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>rounds-fill | 42 | 42 | 42 | mean | 26 |
| <a id="rounds-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>rounds-offline | 42 | 42 | 42 | mean | 26 |
| <a id="rounds-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>rounds-online | 16.5 | 15 | 18.4 | mean | 131 |
| <a id="rounds-online-p90-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>rounds-online-p90 | 31 | 13 | 63 | p90 | 131 |
| <a id="store-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>store | 275 kB | 275 kB | 275 kB | mean | 2 |
| <a id="store-pool-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>store-pool | 9.38 MB | 9.38 MB | 9.38 MB | mean | 1 |
| <a id="verify-bytes-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>wall | 55.2 ms | 52 ms | 58.3 ms | median | 131 |
| <a id="wall-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>wall-fill | 494 ms | 491 ms | 497 ms | median | 26 |
| <a id="wall-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>wall-keygen | 62.8 ms | 62.8 ms | 62.9 ms | median | 2 |
| <a id="wall-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>wall-offline | 53.1 ms | 50 ms | 56.1 ms | median | 131 |
| <a id="wall-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>wall-online | 2.12 ms | 2 ms | 2.24 ms | median | 131 |
| <a id="wall-online-p90-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve13"></a>wall-online-p90 | 3.88 ms | 1.71 ms | 9.01 ms | p90 | 131 |

<a id="t7-n13-f6-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve13"></a>

## t = 7, n = 13, f = 6, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, approve = 13

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n13-f6-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve13"></a>bytes-first | 329 kB | 183 kB | 543 kB | mean | 8 |
| <a id="wall-first-t7-n13-f6-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve13"></a>wall-first | 164 ms | 129 ms | 217 ms | median | 8 |

<a id="t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 7, n = 13, f = 6, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>accept | 0.149 | 0.147 | 0.151 | mean | 558 |
| <a id="attempts-used-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>attempts-used | 7.71 | 7.62 | 7.8 | mean | 83 |
| <a id="bytes-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-fill | 1.23 MB | 1.23 MB | 1.23 MB | mean | 2 |
| <a id="bytes-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-keygen | 187 kB | 187 kB | 187 kB | mean | 2 |
| <a id="bytes-later-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later | 187 kB | 186 kB | 188 kB | mean | 83 |
| <a id="bytes-later-helper-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later-helper | 137 kB | 136 kB | 137 kB | mean | 83 |
| <a id="bytes-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-offline | 151 kB | 151 kB | 152 kB | mean | 83 |
| <a id="bytes-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-online | 35.3 kB | 35.3 kB | 35.3 kB | mean | 83 |
| <a id="coordinator-bytes-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-fill | 28 MB | 28 MB | 28 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-keygen | 2.44 MB | 2.44 MB | 2.44 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-later | 3.57 MB | 3.55 MB | 3.58 MB | mean | 83 |
| <a id="coordinator-bytes-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-offline | 3.41 MB | 3.39 MB | 3.42 MB | mean | 83 |
| <a id="coordinator-bytes-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-online | 158 kB | 158 kB | 158 kB | mean | 83 |
| <a id="cores-used-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cores-used | 4.62 | 4.58 | 4.66 | mean | 83 |
| <a id="cpu-coordinator-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator | 3.95 ms | 3.94 ms | 3.96 ms | median | 83 |
| <a id="cpu-coordinator-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-fill | 20.7 ms | 20.6 ms | 20.8 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-keygen | 5.36 ms | 5.36 ms | 5.37 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-offline | 3.21 ms | 3.2 ms | 3.21 ms | median | 83 |
| <a id="cpu-coordinator-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-online | 743 µs | 741 µs | 745 µs | median | 83 |
| <a id="cpu-party-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party | 59.7 ms | 59.6 ms | 59.7 ms | median | 83 |
| <a id="cpu-party-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-fill | 477 ms | 474 ms | 480 ms | median | 2 |
| <a id="cpu-party-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-keygen | 58.8 ms | 58.8 ms | 58.9 ms | median | 2 |
| <a id="cpu-party-mean-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean | 57.5 ms | 57.4 ms | 57.6 ms | median | 83 |
| <a id="cpu-party-mean-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-keygen | 58.2 ms | 58.2 ms | 58.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-offline | 56.8 ms | 56.7 ms | 56.9 ms | median | 83 |
| <a id="cpu-party-mean-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-online | 1.29 ms | 1.29 ms | 1.29 ms | median | 83 |
| <a id="cpu-party-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-offline | 58.3 ms | 58.2 ms | 58.4 ms | median | 83 |
| <a id="cpu-party-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-online | 1.37 ms | 1.37 ms | 1.37 ms | median | 83 |
| <a id="in-bytes-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-fill | 2.15 MB | 2.15 MB | 2.15 MB | mean | 2 |
| <a id="in-bytes-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-keygen | 188 kB | 188 kB | 188 kB | mean | 2 |
| <a id="in-bytes-later-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-later | 285 kB | 284 kB | 286 kB | mean | 83 |
| <a id="in-bytes-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-offline | 262 kB | 261 kB | 264 kB | mean | 83 |
| <a id="in-bytes-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-online | 22.6 kB | 22.6 kB | 22.6 kB | mean | 83 |
| <a id="nonces-used-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>nonces-used | 1.88 | 1.85 | 1.9 | mean | 83 |
| <a id="rounds-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-fill | 42 | 42 | 42 | mean | 2 |
| <a id="rounds-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-offline | 42 | 42 | 42 | mean | 20 |
| <a id="rounds-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online | 17.9 | 17.8 | 17.9 | mean | 83 |
| <a id="rounds-online-p90-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online-p90 | 32.6 | 13 | 80 | p90 | 83 |
| <a id="store-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store | 276 kB | 276 kB | 276 kB | mean | 2 |
| <a id="store-pool-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store-pool | 831 kB | 831 kB | 831 kB | mean | 1 |
| <a id="verify-bytes-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall | 66 ms | 65.8 ms | 66.2 ms | median | 83 |
| <a id="wall-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-fill | 512 ms | 509 ms | 515 ms | median | 2 |
| <a id="wall-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-keygen | 64.8 ms | 64.8 ms | 64.9 ms | median | 2 |
| <a id="wall-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-offline | 63.8 ms | 63.6 ms | 64 ms | median | 83 |
| <a id="wall-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online | 2.21 ms | 2.21 ms | 2.21 ms | median | 83 |
| <a id="wall-online-p90-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online-p90 | 4.09 ms | 1.66 ms | 9.47 ms | p90 | 83 |

<a id="t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>

## t = 7, n = 13, f = 6, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>accept | 0.18 | 0.176 | 0.183 | mean | 545 |
| <a id="attempts-used-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>attempts-used | 6.52 | 6.38 | 6.67 | mean | 98 |
| <a id="bytes-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-fill | 1.23 MB | 1.23 MB | 1.23 MB | mean | 2 |
| <a id="bytes-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-keygen | 187 kB | 187 kB | 187 kB | mean | 2 |
| <a id="bytes-later-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-later | 161 kB | 159 kB | 163 kB | mean | 98 |
| <a id="bytes-later-helper-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-later-helper | 118 kB | 116 kB | 120 kB | mean | 98 |
| <a id="bytes-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-offline | 130 kB | 129 kB | 132 kB | mean | 98 |
| <a id="bytes-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-online | 30.7 kB | 30.3 kB | 31.1 kB | mean | 98 |
| <a id="coordinator-bytes-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-fill | 28 MB | 28 MB | 28 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-keygen | 2.44 MB | 2.44 MB | 2.44 MB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-later | 3.08 MB | 3.05 MB | 3.12 MB | mean | 98 |
| <a id="coordinator-bytes-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-offline | 2.94 MB | 2.91 MB | 2.98 MB | mean | 98 |
| <a id="coordinator-bytes-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-online | 142 kB | 140 kB | 143 kB | mean | 98 |
| <a id="cores-used-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cores-used | 3.96 | 3.96 | 3.97 | mean | 98 |
| <a id="cpu-coordinator-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator | 2.69 ms | 2.69 ms | 2.69 ms | median | 98 |
| <a id="cpu-coordinator-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-fill | 14.8 ms | 14.8 ms | 14.9 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-keygen | 5.03 ms | 5.02 ms | 5.04 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-offline | 2.03 ms | 2.03 ms | 2.03 ms | median | 98 |
| <a id="cpu-coordinator-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-online | 664 µs | 662 µs | 666 µs | median | 98 |
| <a id="cpu-party-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party | 50.7 ms | 50.4 ms | 51 ms | median | 98 |
| <a id="cpu-party-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-fill | 467 ms | 467 ms | 467 ms | median | 2 |
| <a id="cpu-party-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-keygen | 57 ms | 56.9 ms | 57.1 ms | median | 2 |
| <a id="cpu-party-mean-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean | 49.1 ms | 48.9 ms | 49.4 ms | median | 98 |
| <a id="cpu-party-mean-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-keygen | 56.3 ms | 56.3 ms | 56.3 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-offline | 48.5 ms | 48.3 ms | 48.8 ms | median | 98 |
| <a id="cpu-party-mean-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-online | 1.13 ms | 1.12 ms | 1.14 ms | median | 98 |
| <a id="cpu-party-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-offline | 49.5 ms | 49.2 ms | 49.8 ms | median | 98 |
| <a id="cpu-party-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-online | 1.21 ms | 1.2 ms | 1.21 ms | median | 98 |
| <a id="in-bytes-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-fill | 2.15 MB | 2.15 MB | 2.15 MB | mean | 2 |
| <a id="in-bytes-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-keygen | 188 kB | 188 kB | 188 kB | mean | 2 |
| <a id="in-bytes-later-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-later | 247 kB | 244 kB | 250 kB | mean | 98 |
| <a id="in-bytes-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-offline | 226 kB | 224 kB | 229 kB | mean | 98 |
| <a id="in-bytes-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-online | 20.2 kB | 20 kB | 20.5 kB | mean | 98 |
| <a id="nonces-used-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>nonces-used | 1.67 | 1.54 | 1.8 | mean | 98 |
| <a id="rounds-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-fill | 42 | 42 | 42 | mean | 2 |
| <a id="rounds-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-offline | 42 | 42 | 42 | mean | 20 |
| <a id="rounds-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-online | 15.7 | 15.6 | 15.7 | mean | 98 |
| <a id="rounds-online-p90-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-online-p90 | 29 | 12 | 75 | p90 | 98 |
| <a id="store-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>store | 275 kB | 275 kB | 275 kB | mean | 2 |
| <a id="store-pool-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>store-pool | 810 kB | 810 kB | 810 kB | mean | 1 |
| <a id="verify-bytes-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall | 54.3 ms | 54.1 ms | 54.6 ms | median | 98 |
| <a id="wall-fill-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-fill | 488 ms | 488 ms | 489 ms | median | 2 |
| <a id="wall-keygen-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-keygen | 62.7 ms | 62.6 ms | 62.8 ms | median | 2 |
| <a id="wall-offline-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-offline | 52.4 ms | 52.1 ms | 52.7 ms | median | 98 |
| <a id="wall-online-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-online | 1.95 ms | 1.94 ms | 1.96 ms | median | 98 |
| <a id="wall-online-p90-t7-n13-f6-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-online-p90 | 3.63 ms | 1.56 ms | 8.93 ms | p90 | 98 |

<a id="t7-n13-f6-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 7, n = 13, f = 6, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n13-f6-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-first | 319 kB | 180 kB | 616 kB | mean | 8 |
| <a id="wall-first-t7-n13-f6-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-first | 150 ms | 126 ms | 178 ms | median | 8 |

<a id="t7-n13-f6-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>

## t = 7, n = 13, f = 6, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n13-f6-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>bytes-first | 348 kB | 176 kB | 785 kB | mean | 8 |
| <a id="wall-first-t7-n13-f6-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>wall-first | 141 ms | 119 ms | 181 ms | median | 8 |

<a id="t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>

## t = 9, n = 17, f = 8, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, approve = 17

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>accept | 0.163 | 0.147 | 0.179 | mean | 939 |
| <a id="attempts-used-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>attempts-used | 7.12 | 6.57 | 7.77 | mean | 153 |
| <a id="bytes-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>bytes-fill | 1.48 MB | 1.48 MB | 1.48 MB | mean | 34 |
| <a id="bytes-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>bytes-keygen | 526 kB | 526 kB | 526 kB | mean | 2 |
| <a id="bytes-later-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>bytes-later | 177 kB | 164 kB | 192 kB | mean | 153 |
| <a id="bytes-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>bytes-offline | 159 kB | 147 kB | 172 kB | mean | 153 |
| <a id="bytes-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>bytes-online | 18.2 kB | 17.1 kB | 19.4 kB | mean | 153 |
| <a id="bytes-online-on-turn-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>bytes-online-on-turn | 32.8 kB | 30.5 kB | 35.6 kB | mean | 153 |
| <a id="coordinator-bytes-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>coordinator-bytes-fill | 46.3 MB | 46.3 MB | 46.3 MB | mean | 34 |
| <a id="coordinator-bytes-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>coordinator-bytes-keygen | 8.95 MB | 8.95 MB | 8.95 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>coordinator-bytes-later | 5.33 MB | 4.96 MB | 5.79 MB | mean | 153 |
| <a id="coordinator-bytes-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>coordinator-bytes-offline | 5.14 MB | 4.77 MB | 5.58 MB | mean | 153 |
| <a id="coordinator-bytes-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>coordinator-bytes-online | 195 kB | 183 kB | 209 kB | mean | 153 |
| <a id="cores-used-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cores-used | 4.3 | 3.94 | 4.73 | mean | 153 |
| <a id="cpu-coordinator-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-coordinator | 4.22 ms | 4.07 ms | 4.37 ms | median | 153 |
| <a id="cpu-coordinator-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-coordinator-fill | 25.9 ms | 24.7 ms | 28.7 ms | median | 34 |
| <a id="cpu-coordinator-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-coordinator-keygen | 14.6 ms | 14 ms | 15.1 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-coordinator-offline | 3.31 ms | 3.15 ms | 3.46 ms | median | 153 |
| <a id="cpu-coordinator-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-coordinator-online | 917 µs | 906 µs | 927 µs | median | 153 |
| <a id="cpu-party-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-party | 466 ms | 447 ms | 485 ms | median | 153 |
| <a id="cpu-party-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-party-fill | 4.25 s | 4.21 s | 4.27 s | median | 34 |
| <a id="cpu-party-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-party-keygen | 731 ms | 730 ms | 732 ms | median | 2 |
| <a id="cpu-party-mean-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-party-mean | 463 ms | 444 ms | 482 ms | median | 153 |
| <a id="cpu-party-mean-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-party-mean-keygen | 726 ms | 726 ms | 726 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-party-mean-offline | 462 ms | 444 ms | 481 ms | median | 153 |
| <a id="cpu-party-mean-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-party-mean-online | 889 µs | 853 µs | 925 µs | median | 153 |
| <a id="cpu-party-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-party-offline | 465 ms | 446 ms | 484 ms | median | 153 |
| <a id="cpu-party-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>cpu-party-online | 1.04 ms | 999 µs | 1.08 ms | median | 153 |
| <a id="in-bytes-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>in-bytes-fill | 2.72 MB | 2.72 MB | 2.72 MB | mean | 34 |
| <a id="in-bytes-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>in-bytes-keygen | 526 kB | 526 kB | 526 kB | mean | 2 |
| <a id="in-bytes-later-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>in-bytes-later | 314 kB | 292 kB | 341 kB | mean | 153 |
| <a id="in-bytes-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>in-bytes-offline | 302 kB | 281 kB | 328 kB | mean | 153 |
| <a id="in-bytes-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>in-bytes-online | 11.9 kB | 11.2 kB | 12.7 kB | mean | 153 |
| <a id="nonces-used-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>nonces-used | 1.67 | 1.63 | 1.71 | mean | 153 |
| <a id="rounds-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>rounds-fill | 42 | 42 | 42 | mean | 34 |
| <a id="rounds-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>rounds-offline | 42 | 42 | 42 | mean | 34 |
| <a id="rounds-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>rounds-online | 17.8 | 16.7 | 19.1 | mean | 153 |
| <a id="rounds-online-p90-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>rounds-online-p90 | 30.8 | 15 | 72 | p90 | 153 |
| <a id="store-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>store | 726 kB | 726 kB | 726 kB | mean | 2 |
| <a id="store-pool-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>store-pool | 16.9 MB | 16.9 MB | 16.9 MB | mean | 1 |
| <a id="verify-bytes-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>wall | 480 ms | 460 ms | 500 ms | median | 153 |
| <a id="wall-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>wall-fill | 4.31 s | 4.26 s | 4.32 s | median | 34 |
| <a id="wall-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>wall-keygen | 748 ms | 748 ms | 749 ms | median | 2 |
| <a id="wall-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>wall-offline | 477 ms | 457 ms | 497 ms | median | 153 |
| <a id="wall-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>wall-online | 2.9 ms | 2.85 ms | 2.96 ms | median | 153 |
| <a id="wall-online-p90-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-approve17"></a>wall-online-p90 | 5.57 ms | 2.27 ms | 19.8 ms | p90 | 153 |

<a id="t9-n17-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve17"></a>

## t = 9, n = 17, f = 8, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, approve = 17

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n17-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve17"></a>bytes-first | 287 kB | 208 kB | 424 kB | mean | 6 |
| <a id="wall-first-t9-n17-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-approve17"></a>wall-first | 894 ms | 721 ms | 1.17 s | median | 6 |

<a id="t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 9, n = 17, f = 8, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>accept | 0.168 | 0.142 | 0.195 | mean | 274 |
| <a id="attempts-used-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>attempts-used | 6.96 | 6.15 | 8 | mean | 46 |
| <a id="bytes-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-fill | 1.48 MB | 1.48 MB | 1.48 MB | mean | 2 |
| <a id="bytes-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-keygen | 526 kB | 526 kB | 526 kB | mean | 2 |
| <a id="bytes-later-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later | 202 kB | 175 kB | 237 kB | mean | 46 |
| <a id="bytes-later-helper-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later-helper | 154 kB | 133 kB | 181 kB | mean | 46 |
| <a id="bytes-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-offline | 168 kB | 146 kB | 197 kB | mean | 46 |
| <a id="bytes-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-online | 33.4 kB | 28.9 kB | 39.3 kB | mean | 46 |
| <a id="coordinator-bytes-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-fill | 46.3 MB | 46.3 MB | 46.3 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-keygen | 8.95 MB | 8.95 MB | 8.95 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-later | 5.4 MB | 4.69 MB | 6.33 MB | mean | 46 |
| <a id="coordinator-bytes-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-offline | 5.21 MB | 4.52 MB | 6.11 MB | mean | 46 |
| <a id="coordinator-bytes-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-online | 194 kB | 172 kB | 222 kB | mean | 46 |
| <a id="cores-used-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cores-used | 4.31 | 3.78 | 5 | mean | 46 |
| <a id="cpu-coordinator-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator | 5.65 ms | 5.07 ms | 6.22 ms | median | 46 |
| <a id="cpu-coordinator-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-fill | 38.4 ms | 34.7 ms | 42.1 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-keygen | 13.6 ms | 13.5 ms | 13.7 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-offline | 4.82 ms | 4.3 ms | 5.34 ms | median | 46 |
| <a id="cpu-coordinator-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-online | 826 µs | 768 µs | 883 µs | median | 46 |
| <a id="cpu-party-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party | 500 ms | 463 ms | 536 ms | median | 46 |
| <a id="cpu-party-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-fill | 4.45 s | 4.41 s | 4.5 s | median | 2 |
| <a id="cpu-party-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-keygen | 834 ms | 828 ms | 841 ms | median | 2 |
| <a id="cpu-party-mean-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean | 489 ms | 454 ms | 524 ms | median | 46 |
| <a id="cpu-party-mean-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-keygen | 760 ms | 755 ms | 766 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-offline | 488 ms | 453 ms | 523 ms | median | 46 |
| <a id="cpu-party-mean-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-online | 1.53 ms | 1.42 ms | 1.65 ms | median | 46 |
| <a id="cpu-party-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-offline | 498 ms | 462 ms | 534 ms | median | 46 |
| <a id="cpu-party-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-online | 1.62 ms | 1.5 ms | 1.75 ms | median | 46 |
| <a id="in-bytes-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-fill | 2.72 MB | 2.72 MB | 2.72 MB | mean | 2 |
| <a id="in-bytes-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-keygen | 526 kB | 526 kB | 526 kB | mean | 2 |
| <a id="in-bytes-later-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-later | 328 kB | 285 kB | 384 kB | mean | 46 |
| <a id="in-bytes-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-offline | 307 kB | 266 kB | 359 kB | mean | 46 |
| <a id="in-bytes-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-online | 21.5 kB | 19.1 kB | 24.7 kB | mean | 46 |
| <a id="nonces-used-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>nonces-used | 1.83 | 1.5 | 2.25 | mean | 46 |
| <a id="rounds-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-fill | 42 | 42 | 42 | mean | 2 |
| <a id="rounds-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-offline | 42 | 42 | 42 | mean | 10 |
| <a id="rounds-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online | 16.8 | 14.8 | 19.4 | mean | 46 |
| <a id="store-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store | 727 kB | 727 kB | 727 kB | mean | 2 |
| <a id="store-pool-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store-pool | 1.15 MB | 1.15 MB | 1.15 MB | mean | 1 |
| <a id="verify-bytes-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall | 528 ms | 491 ms | 565 ms | median | 46 |
| <a id="wall-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-fill | 4.51 s | 4.46 s | 4.56 s | median | 2 |
| <a id="wall-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-keygen | 852 ms | 846 ms | 859 ms | median | 2 |
| <a id="wall-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-offline | 525 ms | 488 ms | 562 ms | median | 46 |
| <a id="wall-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online | 2.58 ms | 2.39 ms | 2.77 ms | median | 46 |

<a id="t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>

## t = 9, n = 17, f = 8, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>accept | 0.188 | 0.182 | 0.194 | mean | 271 |
| <a id="attempts-used-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>attempts-used | 6.29 | 6.15 | 6.44 | mean | 51 |
| <a id="bytes-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-fill | 1.48 MB | 1.48 MB | 1.48 MB | mean | 2 |
| <a id="bytes-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-keygen | 526 kB | 526 kB | 526 kB | mean | 2 |
| <a id="bytes-later-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-later | 182 kB | 181 kB | 182 kB | mean | 51 |
| <a id="bytes-later-helper-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-later-helper | 139 kB | 138 kB | 139 kB | mean | 51 |
| <a id="bytes-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-offline | 151 kB | 151 kB | 152 kB | mean | 51 |
| <a id="bytes-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>bytes-online | 30.5 kB | 30.3 kB | 30.7 kB | mean | 51 |
| <a id="coordinator-bytes-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-fill | 46.3 MB | 46.3 MB | 46.3 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-keygen | 8.95 MB | 8.95 MB | 8.95 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-later | 4.88 MB | 4.85 MB | 4.91 MB | mean | 51 |
| <a id="coordinator-bytes-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-offline | 4.7 MB | 4.68 MB | 4.73 MB | mean | 51 |
| <a id="coordinator-bytes-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-online | 177 kB | 176 kB | 178 kB | mean | 51 |
| <a id="cores-used-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cores-used | 3.8 | 3.76 | 3.84 | mean | 51 |
| <a id="cpu-coordinator-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator | 3.44 ms | 3.43 ms | 3.45 ms | median | 51 |
| <a id="cpu-coordinator-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-fill | 26 ms | 25.8 ms | 26.2 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-keygen | 13.1 ms | 13 ms | 13.3 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-offline | 2.67 ms | 2.66 ms | 2.68 ms | median | 51 |
| <a id="cpu-coordinator-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-online | 773 µs | 771 µs | 776 µs | median | 51 |
| <a id="cpu-party-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party | 425 ms | 424 ms | 426 ms | median | 51 |
| <a id="cpu-party-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-fill | 4.19 s | 4.19 s | 4.2 s | median | 2 |
| <a id="cpu-party-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-keygen | 741 ms | 740 ms | 741 ms | median | 2 |
| <a id="cpu-party-mean-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean | 421 ms | 421 ms | 422 ms | median | 51 |
| <a id="cpu-party-mean-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-keygen | 730 ms | 730 ms | 730 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-offline | 421 ms | 420 ms | 421 ms | median | 51 |
| <a id="cpu-party-mean-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-online | 1.43 ms | 1.42 ms | 1.43 ms | median | 51 |
| <a id="cpu-party-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-offline | 423 ms | 423 ms | 424 ms | median | 51 |
| <a id="cpu-party-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>cpu-party-online | 1.64 ms | 1.57 ms | 1.71 ms | median | 51 |
| <a id="in-bytes-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-fill | 2.72 MB | 2.72 MB | 2.72 MB | mean | 2 |
| <a id="in-bytes-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-keygen | 526 kB | 526 kB | 526 kB | mean | 2 |
| <a id="in-bytes-later-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-later | 297 kB | 295 kB | 298 kB | mean | 51 |
| <a id="in-bytes-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-offline | 277 kB | 275 kB | 278 kB | mean | 51 |
| <a id="in-bytes-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>in-bytes-online | 19.7 kB | 19.5 kB | 19.8 kB | mean | 51 |
| <a id="nonces-used-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>nonces-used | 1.76 | 1.68 | 1.85 | mean | 51 |
| <a id="rounds-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-fill | 42 | 42 | 42 | mean | 2 |
| <a id="rounds-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-keygen | 17 | 17 | 17 | mean | 2 |
| <a id="rounds-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-offline | 42 | 42 | 42 | mean | 10 |
| <a id="rounds-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-online | 15.3 | 15.2 | 15.3 | mean | 51 |
| <a id="rounds-online-p90-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>rounds-online-p90 | 28 | 10 | 59 | p90 | 51 |
| <a id="store-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>store | 726 kB | 726 kB | 726 kB | mean | 2 |
| <a id="store-pool-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>store-pool | 1.15 MB | 1.15 MB | 1.15 MB | mean | 1 |
| <a id="verify-bytes-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall | 431 ms | 430 ms | 431 ms | median | 51 |
| <a id="wall-fill-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-fill | 4.24 s | 4.24 s | 4.25 s | median | 2 |
| <a id="wall-keygen-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-keygen | 759 ms | 759 ms | 759 ms | median | 2 |
| <a id="wall-offline-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-offline | 428 ms | 427 ms | 429 ms | median | 51 |
| <a id="wall-online-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-online | 2.58 ms | 2.49 ms | 2.67 ms | median | 51 |
| <a id="wall-online-p90-t9-n17-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes"></a>wall-online-p90 | 4.65 ms | 1.74 ms | 11.5 ms | p90 | 51 |

<a id="t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>

## t = 9, n = 17, f = 8, stages = 3, batch = 32, streams = keccak, keygen = run, ahead = yes

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>accept | 0.164 | 0.103 | 0.231 | mean | 275 |
| <a id="attempts-used-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>attempts-used | 7.13 | 5.33 | 10.8 | mean | 45 |
| <a id="bytes-fill-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>bytes-fill | 1.48 MB | 1.48 MB | 1.48 MB | mean | 5 |
| <a id="bytes-keygen-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>bytes-keygen | 526 kB | 526 kB | 526 kB | mean | 5 |
| <a id="bytes-later-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>bytes-later | 195 kB | 156 kB | 309 kB | mean | 45 |
| <a id="bytes-later-helper-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>bytes-later-helper | 148 kB | 119 kB | 236 kB | mean | 45 |
| <a id="bytes-offline-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>bytes-offline | 163 kB | 129 kB | 258 kB | mean | 45 |
| <a id="bytes-online-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>bytes-online | 32.5 kB | 26.3 kB | 51 kB | mean | 45 |
| <a id="coordinator-bytes-fill-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>coordinator-bytes-fill | 46.3 MB | 46.3 MB | 46.3 MB | mean | 5 |
| <a id="coordinator-bytes-keygen-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>coordinator-bytes-keygen | 8.95 MB | 8.95 MB | 8.95 MB | mean | 5 |
| <a id="coordinator-bytes-later-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>coordinator-bytes-later | 5.24 MB | 4.16 MB | 8.29 MB | mean | 45 |
| <a id="coordinator-bytes-offline-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>coordinator-bytes-offline | 5.05 MB | 4.01 MB | 8 MB | mean | 45 |
| <a id="coordinator-bytes-online-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>coordinator-bytes-online | 189 kB | 156 kB | 291 kB | mean | 45 |
| <a id="cores-used-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cores-used | 4.25 | 3.17 | 7.06 | mean | 45 |
| <a id="cpu-coordinator-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-coordinator | 3.12 ms | 3.11 ms | 5.37 ms | median | 45 |
| <a id="cpu-coordinator-fill-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-coordinator-fill | 26.4 ms | 26 ms | 26.9 ms | median | 5 |
| <a id="cpu-coordinator-keygen-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-coordinator-keygen | 13.4 ms | 13.3 ms | 13.7 ms | median | 5 |
| <a id="cpu-coordinator-offline-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-coordinator-offline | 2.46 ms | 2.45 ms | 4.25 ms | median | 45 |
| <a id="cpu-coordinator-online-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-coordinator-online | 658 µs | 658 µs | 1.11 ms | median | 45 |
| <a id="cpu-party-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-party | 4.36 s | 4.27 s | 7.64 s | median | 45 |
| <a id="cpu-party-fill-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-party-fill | 47.7 s | 47.4 s | 47.9 s | median | 5 |
| <a id="cpu-party-keygen-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-party-keygen | 6.95 s | 6.94 s | 6.96 s | median | 5 |
| <a id="cpu-party-mean-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-party-mean | 4.33 s | 4.17 s | 7.58 s | median | 45 |
| <a id="cpu-party-mean-keygen-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-party-mean-keygen | 6.81 s | 6.81 s | 6.82 s | median | 5 |
| <a id="cpu-party-mean-offline-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-party-mean-offline | 4.33 s | 4.17 s | 7.58 s | median | 45 |
| <a id="cpu-party-mean-online-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-party-mean-online | 1.21 ms | 1.21 ms | 2.03 ms | median | 45 |
| <a id="cpu-party-offline-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-party-offline | 4.36 s | 4.27 s | 7.63 s | median | 45 |
| <a id="cpu-party-online-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>cpu-party-online | 1.51 ms | 1.26 ms | 2.14 ms | median | 45 |
| <a id="in-bytes-fill-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>in-bytes-fill | 2.72 MB | 2.72 MB | 2.72 MB | mean | 5 |
| <a id="in-bytes-keygen-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>in-bytes-keygen | 526 kB | 526 kB | 526 kB | mean | 5 |
| <a id="in-bytes-later-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>in-bytes-later | 318 kB | 253 kB | 503 kB | mean | 45 |
| <a id="in-bytes-offline-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>in-bytes-offline | 297 kB | 236 kB | 471 kB | mean | 45 |
| <a id="in-bytes-online-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>in-bytes-online | 21 kB | 17.3 kB | 32.4 kB | mean | 45 |
| <a id="nonces-used-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>nonces-used | 1.6 | 1.27 | 2.5 | mean | 45 |
| <a id="rounds-fill-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>rounds-fill | 42 | 42 | 42 | mean | 5 |
| <a id="rounds-keygen-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>rounds-keygen | 17 | 17 | 17 | mean | 5 |
| <a id="rounds-offline-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>rounds-offline | 42 | 42 | 42 | mean | 10 |
| <a id="rounds-online-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>rounds-online | 16.5 | 13.2 | 25.7 | mean | 45 |
| <a id="store-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>store | 726 kB | 726 kB | 726 kB | mean | 5 |
| <a id="store-pool-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>store-pool | 1.15 MB | 1.15 MB | 1.15 MB | mean | 1 |
| <a id="verify-bytes-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>wall | 4.38 s | 4.28 s | 7.66 s | median | 45 |
| <a id="wall-fill-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>wall-fill | 47.7 s | 47.5 s | 47.9 s | median | 5 |
| <a id="wall-keygen-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>wall-keygen | 6.97 s | 6.97 s | 6.98 s | median | 5 |
| <a id="wall-offline-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>wall-offline | 4.37 s | 4.28 s | 7.66 s | median | 45 |
| <a id="wall-online-t9-n17-f8-stages3-batch32-streams-keccak-keygen-run-ahead-yes"></a>wall-online | 2.32 ms | 2.04 ms | 3.42 ms | median | 45 |

<a id="t9-n17-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 9, n = 17, f = 8, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n17-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-first | 305 kB | 210 kB | 406 kB | mean | 6 |
| <a id="wall-first-t9-n17-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-first | 1.18 s | 869 ms | 1.25 s | median | 6 |

<a id="t9-n17-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>

## t = 9, n = 17, f = 8, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n17-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>bytes-first | 345 kB | 208 kB | 489 kB | mean | 6 |
| <a id="wall-first-t9-n17-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes"></a>wall-first | 1.16 s | 1.14 s | 1.2 s | median | 6 |

<a id="t9-n17-f8-stages3-batch4-streams-keccak-keygen-run-ahead-yes"></a>

## t = 9, n = 17, f = 8, stages = 3, batch = 4, streams = keccak, keygen = run, ahead = yes

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n17-f8-stages3-batch4-streams-keccak-keygen-run-ahead-yes"></a>bytes-first | 398 kB | 208 kB | 901 kB | mean | 5 |
| <a id="wall-first-t9-n17-f8-stages3-batch4-streams-keccak-keygen-run-ahead-yes"></a>wall-first | 12.6 s | 8.19 s | 14 s | median | 5 |

<a id="t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>

## t = 9, n = 25, f = 8, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, slots = 9, approve = 17

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>accept | 0.16 | 0.16 | 0.16 | mean | 470 |
| <a id="attempts-used-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>attempts-used | 7.24 | 7.24 | 7.24 | mean | 75 |
| <a id="bytes-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>bytes-fill | 291 kB | 291 kB | 291 kB | mean | 17 |
| <a id="bytes-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>bytes-keygen | 21.4 MB | 21.4 MB | 21.4 MB | mean | 1 |
| <a id="bytes-later-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>bytes-later | 50.9 kB | 50.9 kB | 50.9 kB | mean | 75 |
| <a id="bytes-later-helper-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>bytes-later-helper | 33.6 kB | 33.6 kB | 33.6 kB | mean | 75 |
| <a id="bytes-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>bytes-offline | 33.6 kB | 33.6 kB | 33.6 kB | mean | 75 |
| <a id="bytes-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>bytes-online | 18 kB | 18 kB | 18 kB | mean | 75 |
| <a id="bytes-online-on-turn-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>bytes-online-on-turn | 32.1 kB | 32.1 kB | 32.1 kB | mean | 75 |
| <a id="coordinator-bytes-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>coordinator-bytes-fill | 74.4 MB | 74.4 MB | 74.4 MB | mean | 17 |
| <a id="coordinator-bytes-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>coordinator-bytes-keygen | 529 MB | 529 MB | 529 MB | mean | 1 |
| <a id="coordinator-bytes-later-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>coordinator-bytes-later | 8.41 MB | 8.41 MB | 8.41 MB | mean | 75 |
| <a id="coordinator-bytes-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>coordinator-bytes-offline | 8.21 MB | 8.21 MB | 8.21 MB | mean | 75 |
| <a id="coordinator-bytes-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>coordinator-bytes-online | 195 kB | 195 kB | 195 kB | mean | 75 |
| <a id="cores-used-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cores-used | 4.34 | 4.34 | 4.34 | mean | 75 |
| <a id="cpu-coordinator-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-coordinator | 13.7 ms | 13.7 ms | 13.7 ms | median | 75 |
| <a id="cpu-coordinator-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-coordinator-fill | 76.3 ms | 72.7 ms | 78.3 ms | median | 17 |
| <a id="cpu-coordinator-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-coordinator-keygen | 620 ms | 620 ms | 620 ms | median | 1 |
| <a id="cpu-coordinator-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-coordinator-offline | 12.9 ms | 12.9 ms | 12.9 ms | median | 75 |
| <a id="cpu-coordinator-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-coordinator-online | 811 µs | 811 µs | 811 µs | median | 75 |
| <a id="cpu-party-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-party | 41.2 s | 41.2 s | 41.2 s | median | 75 |
| <a id="cpu-party-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-party-fill | 336 s | 332 s | 339 s | median | 17 |
| <a id="cpu-party-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-party-keygen | 109 s | 109 s | 109 s | median | 1 |
| <a id="cpu-party-mean-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-party-mean | 40.6 s | 40.6 s | 40.6 s | median | 75 |
| <a id="cpu-party-mean-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-party-mean-keygen | 106 s | 106 s | 106 s | median | 1 |
| <a id="cpu-party-mean-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-party-mean-offline | 40.6 s | 40.6 s | 40.6 s | median | 75 |
| <a id="cpu-party-mean-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-party-mean-online | 893 µs | 893 µs | 893 µs | median | 75 |
| <a id="cpu-party-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-party-offline | 41.2 s | 41.2 s | 41.2 s | median | 75 |
| <a id="cpu-party-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>cpu-party-online | 977 µs | 977 µs | 977 µs | median | 75 |
| <a id="in-bytes-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>in-bytes-fill | 3.04 MB | 3.04 MB | 3.04 MB | mean | 17 |
| <a id="in-bytes-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>in-bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="in-bytes-later-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>in-bytes-later | 347 kB | 347 kB | 347 kB | mean | 75 |
| <a id="in-bytes-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>in-bytes-offline | 335 kB | 335 kB | 335 kB | mean | 75 |
| <a id="in-bytes-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>in-bytes-online | 12 kB | 12 kB | 12 kB | mean | 75 |
| <a id="nonces-used-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>nonces-used | 1.59 | 1.59 | 1.59 | mean | 75 |
| <a id="rounds-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>rounds-fill | 34 | 34 | 34 | mean | 17 |
| <a id="rounds-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>rounds-keygen | 11 | 11 | 11 | mean | 1 |
| <a id="rounds-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>rounds-offline | 34 | 34 | 34 | mean | 17 |
| <a id="rounds-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>rounds-online | 18 | 18 | 18 | mean | 75 |
| <a id="rounds-online-p90-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>rounds-online-p90 | 34 | 14 | 68 | p90 | 75 |
| <a id="store-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>store | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="store-pool-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>store-pool | 18.6 MB | 18.6 MB | 18.6 MB | mean | 1 |
| <a id="verify-bytes-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>wall | 41.7 s | 41.7 s | 41.7 s | median | 75 |
| <a id="wall-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>wall-fill | 337 s | 333 s | 339 s | median | 17 |
| <a id="wall-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>wall-keygen | 110 s | 110 s | 110 s | median | 1 |
| <a id="wall-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>wall-offline | 41.7 s | 41.7 s | 41.7 s | median | 75 |
| <a id="wall-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>wall-online | 2.81 ms | 2.81 ms | 2.81 ms | median | 75 |
| <a id="wall-online-p90-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>wall-online-p90 | 5.25 ms | 2.17 ms | 9.95 ms | p90 | 75 |

<a id="t9-n25-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>

## t = 9, n = 25, f = 8, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, slots = 9, approve = 17

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n25-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>bytes-first | 49 kB | 49 kB | 49 kB | mean | 1 |
| <a id="wall-first-t9-n25-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots9-approve17"></a>wall-first | 86.1 s | 86.1 s | 86.1 s | median | 1 |

<a id="t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>

## t = 9, n = 25, f = 8, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, slots = 9, guards = yes

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>accept | 0.211 | 0.211 | 0.211 | mean | 266 |
| <a id="attempts-used-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>attempts-used | 5.71 | 5.71 | 5.71 | mean | 56 |
| <a id="bytes-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>bytes-fill | 291 kB | 291 kB | 291 kB | mean | 1 |
| <a id="bytes-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>bytes-keygen | 21.4 MB | 21.4 MB | 21.4 MB | mean | 1 |
| <a id="bytes-later-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>bytes-later | 59.7 kB | 59.7 kB | 59.7 kB | mean | 56 |
| <a id="bytes-later-helper-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>bytes-later-helper | 28.3 kB | 28.3 kB | 28.3 kB | mean | 56 |
| <a id="bytes-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>bytes-offline | 31.2 kB | 31.2 kB | 31.2 kB | mean | 56 |
| <a id="bytes-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>bytes-online | 28.5 kB | 28.5 kB | 28.5 kB | mean | 56 |
| <a id="coordinator-bytes-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>coordinator-bytes-fill | 74.4 MB | 74.4 MB | 74.4 MB | mean | 1 |
| <a id="coordinator-bytes-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>coordinator-bytes-keygen | 529 MB | 529 MB | 529 MB | mean | 1 |
| <a id="coordinator-bytes-later-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>coordinator-bytes-later | 7.12 MB | 7.12 MB | 7.12 MB | mean | 56 |
| <a id="coordinator-bytes-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>coordinator-bytes-offline | 6.95 MB | 6.95 MB | 6.95 MB | mean | 56 |
| <a id="coordinator-bytes-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>coordinator-bytes-online | 169 kB | 169 kB | 169 kB | mean | 56 |
| <a id="cores-used-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cores-used | 3.5 | 3.5 | 3.5 | mean | 56 |
| <a id="cpu-coordinator-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-coordinator | 13.6 ms | 13.6 ms | 13.6 ms | median | 56 |
| <a id="cpu-coordinator-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-coordinator-fill | 97.5 ms | 97.5 ms | 97.5 ms | median | 1 |
| <a id="cpu-coordinator-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-coordinator-keygen | 645 ms | 645 ms | 645 ms | median | 1 |
| <a id="cpu-coordinator-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-coordinator-offline | 12.9 ms | 12.9 ms | 12.9 ms | median | 56 |
| <a id="cpu-coordinator-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-coordinator-online | 700 µs | 700 µs | 700 µs | median | 56 |
| <a id="cpu-party-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-party | 34.4 s | 34.4 s | 34.4 s | median | 56 |
| <a id="cpu-party-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-party-fill | 340 s | 340 s | 340 s | median | 1 |
| <a id="cpu-party-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-party-keygen | 110 s | 110 s | 110 s | median | 1 |
| <a id="cpu-party-mean-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-party-mean | 33.7 s | 33.7 s | 33.7 s | median | 56 |
| <a id="cpu-party-mean-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-party-mean-keygen | 109 s | 109 s | 109 s | median | 1 |
| <a id="cpu-party-mean-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-party-mean-offline | 33.7 s | 33.7 s | 33.7 s | median | 56 |
| <a id="cpu-party-mean-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-party-mean-online | 1.36 ms | 1.36 ms | 1.36 ms | median | 56 |
| <a id="cpu-party-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-party-offline | 34.4 s | 34.4 s | 34.4 s | median | 56 |
| <a id="cpu-party-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>cpu-party-online | 1.54 ms | 1.54 ms | 1.54 ms | median | 56 |
| <a id="in-bytes-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>in-bytes-fill | 3.04 MB | 3.04 MB | 3.04 MB | mean | 1 |
| <a id="in-bytes-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>in-bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="in-bytes-later-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>in-bytes-later | 303 kB | 303 kB | 303 kB | mean | 56 |
| <a id="in-bytes-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>in-bytes-offline | 284 kB | 284 kB | 284 kB | mean | 56 |
| <a id="in-bytes-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>in-bytes-online | 18.8 kB | 18.8 kB | 18.8 kB | mean | 56 |
| <a id="nonces-used-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>nonces-used | 1.68 | 1.68 | 1.68 | mean | 56 |
| <a id="rounds-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>rounds-fill | 34 | 34 | 34 | mean | 1 |
| <a id="rounds-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>rounds-keygen | 11 | 11 | 11 | mean | 1 |
| <a id="rounds-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>rounds-offline | 34 | 34 | 34 | mean | 10 |
| <a id="rounds-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>rounds-online | 14.3 | 14.3 | 14.3 | mean | 56 |
| <a id="rounds-online-p90-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>rounds-online-p90 | 27 | 12.5 | 37 | p90 | 56 |
| <a id="store-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>store | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="store-pool-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>store-pool | 1.25 MB | 1.25 MB | 1.25 MB | mean | 1 |
| <a id="verify-bytes-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>wall | 35.1 s | 35.1 s | 35.1 s | median | 56 |
| <a id="wall-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>wall-fill | 340 s | 340 s | 340 s | median | 1 |
| <a id="wall-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>wall-keygen | 111 s | 111 s | 111 s | median | 1 |
| <a id="wall-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>wall-offline | 35.1 s | 35.1 s | 35.1 s | median | 56 |
| <a id="wall-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>wall-online | 2.46 ms | 2.46 ms | 2.46 ms | median | 56 |
| <a id="wall-online-p90-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>wall-online-p90 | 4.61 ms | 2.02 ms | 12.4 ms | p90 | 56 |

<a id="t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>

## t = 9, n = 25, f = 8, stages = 3, batch = 32, streams = aes, keygen = run, ahead = yes, slots = 9

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>accept | 0.204 | 0.204 | 0.204 | mean | 535 |
| <a id="attempts-used-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>attempts-used | 5.87 | 5.87 | 5.87 | mean | 109 |
| <a id="bytes-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-fill | 291 kB | 291 kB | 291 kB | mean | 1 |
| <a id="bytes-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-keygen | 21.4 MB | 21.4 MB | 21.4 MB | mean | 1 |
| <a id="bytes-later-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-later | 56.3 kB | 56.3 kB | 56.3 kB | mean | 109 |
| <a id="bytes-later-helper-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-later-helper | 28.6 kB | 28.6 kB | 28.6 kB | mean | 109 |
| <a id="bytes-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-offline | 28.6 kB | 28.6 kB | 28.6 kB | mean | 109 |
| <a id="bytes-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-online | 28.7 kB | 28.7 kB | 28.7 kB | mean | 109 |
| <a id="coordinator-bytes-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>coordinator-bytes-fill | 74.4 MB | 74.4 MB | 74.4 MB | mean | 1 |
| <a id="coordinator-bytes-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>coordinator-bytes-keygen | 529 MB | 529 MB | 529 MB | mean | 1 |
| <a id="coordinator-bytes-later-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>coordinator-bytes-later | 7.19 MB | 7.19 MB | 7.19 MB | mean | 109 |
| <a id="coordinator-bytes-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>coordinator-bytes-offline | 7.02 MB | 7.02 MB | 7.02 MB | mean | 109 |
| <a id="coordinator-bytes-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>coordinator-bytes-online | 169 kB | 169 kB | 169 kB | mean | 109 |
| <a id="cores-used-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cores-used | 3.56 | 3.56 | 3.56 | mean | 109 |
| <a id="cpu-coordinator-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-coordinator | 11.3 ms | 11.3 ms | 11.3 ms | median | 109 |
| <a id="cpu-coordinator-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-coordinator-fill | 72.4 ms | 72.4 ms | 72.4 ms | median | 1 |
| <a id="cpu-coordinator-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-coordinator-keygen | 645 ms | 645 ms | 645 ms | median | 1 |
| <a id="cpu-coordinator-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-coordinator-offline | 10.6 ms | 10.6 ms | 10.6 ms | median | 109 |
| <a id="cpu-coordinator-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-coordinator-online | 720 µs | 720 µs | 720 µs | median | 109 |
| <a id="cpu-party-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party | 34.9 s | 34.9 s | 34.9 s | median | 109 |
| <a id="cpu-party-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-fill | 334 s | 334 s | 334 s | median | 1 |
| <a id="cpu-party-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-keygen | 108 s | 108 s | 108 s | median | 1 |
| <a id="cpu-party-mean-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-mean | 34.5 s | 34.5 s | 34.5 s | median | 109 |
| <a id="cpu-party-mean-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-mean-keygen | 107 s | 107 s | 107 s | median | 1 |
| <a id="cpu-party-mean-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-mean-offline | 34.5 s | 34.5 s | 34.5 s | median | 109 |
| <a id="cpu-party-mean-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-mean-online | 1.34 ms | 1.34 ms | 1.34 ms | median | 109 |
| <a id="cpu-party-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-offline | 34.9 s | 34.9 s | 34.9 s | median | 109 |
| <a id="cpu-party-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-online | 1.42 ms | 1.42 ms | 1.42 ms | median | 109 |
| <a id="in-bytes-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>in-bytes-fill | 3.04 MB | 3.04 MB | 3.04 MB | mean | 1 |
| <a id="in-bytes-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>in-bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="in-bytes-later-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>in-bytes-later | 306 kB | 306 kB | 306 kB | mean | 109 |
| <a id="in-bytes-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>in-bytes-offline | 287 kB | 287 kB | 287 kB | mean | 109 |
| <a id="in-bytes-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>in-bytes-online | 18.7 kB | 18.7 kB | 18.7 kB | mean | 109 |
| <a id="nonces-used-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>nonces-used | 1.64 | 1.64 | 1.64 | mean | 109 |
| <a id="rounds-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-fill | 34 | 34 | 34 | mean | 1 |
| <a id="rounds-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-keygen | 11 | 11 | 11 | mean | 1 |
| <a id="rounds-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-offline | 34 | 34 | 34 | mean | 20 |
| <a id="rounds-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-online | 14.4 | 14.4 | 14.4 | mean | 109 |
| <a id="rounds-online-p90-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-online-p90 | 27.6 | 12 | 42 | p90 | 109 |
| <a id="store-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>store | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="store-pool-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>store-pool | 1.25 MB | 1.25 MB | 1.25 MB | mean | 1 |
| <a id="verify-bytes-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="wall-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>wall | 35.1 s | 35.1 s | 35.1 s | median | 109 |
| <a id="wall-fill-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-fill | 335 s | 335 s | 335 s | median | 1 |
| <a id="wall-keygen-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-keygen | 109 s | 109 s | 109 s | median | 1 |
| <a id="wall-offline-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-offline | 35.1 s | 35.1 s | 35.1 s | median | 109 |
| <a id="wall-online-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-online | 2.26 ms | 2.26 ms | 2.26 ms | median | 109 |
| <a id="wall-online-p90-t9-n25-f8-stages3-batch32-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-online-p90 | 4.43 ms | 1.87 ms | 5.94 ms | p90 | 109 |

<a id="t9-n25-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>

## t = 9, n = 25, f = 8, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, slots = 9, guards = yes

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n25-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>bytes-first | 141 kB | 135 kB | 147 kB | mean | 2 |
| <a id="wall-first-t9-n25-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots9-guards-yes"></a>wall-first | 161 s | 160 s | 162 s | median | 2 |

<a id="t9-n25-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots9"></a>

## t = 9, n = 25, f = 8, stages = 3, batch = 4, streams = aes, keygen = run, ahead = yes, slots = 9

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n25-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-first | 99.1 kB | 83.3 kB | 115 kB | mean | 2 |
| <a id="wall-first-t9-n25-f8-stages3-batch4-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-first | 187 s | 172 s | 203 s | median | 2 |
