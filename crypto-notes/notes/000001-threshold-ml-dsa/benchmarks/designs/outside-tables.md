# Measured costs: Frazil for outside signers

Rows count the steady state over whole batches, with one set of signers. The default rows take the busiest machine, which before the message is a helper. Rows with a role count the busiest signer or the mean over helpers, and their store omits the pool, which has the row store-pool. The store without a role is the greater of a helper's store and a signer's store with its pool. First signatures run batches of three on short circuits at width 3, whatever width the command names, each after an enrolment, which also has its own rows. For helpers, the store is the largest one. See the [page](../../ideas/test-hidden/outside-tables.md), [specification](../../specs/outside-tables.md), [outside-tables](../../code/outside-tables).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *helpers*: parties that prepare and hold the key; *h*: the most corrupt helpers; *width*: positions that one step masks and opens, or 0 for a pipeline; *early*: a response goes with each answer; *length*: positions of a list; *slots*: gates that one message carries; *circuits*: deep ones send less, short ones take fewer rounds; *streams*: the generator of long streams; *role*: the party that the row counts.

Costs of this design: *store-pool*: the most that a signer has in memory after a batch, packed; *bytes-enrol*: bytes that the busiest helper sends to enrol a set of signers; *rounds-enrol*: its rounds; *cpu-party-enrol*: its work at a helper; *cpu-coordinator-enrol*: its work at the coordinator.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh outside-tables` | measured, 8 | `d47821a12cd4` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh outside-tables helpers=10 h=3 batches=6 runs=12` | measured, 8 | `d47821a12cd4` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh outside-tables 17-of-25 helpers=5 h=2 width=2 batches=3 firsts=1` | measured, 8 | `d47821a12cd4` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh outside-tables 17-of-25 helpers=13 h=6 width=2 batches=3 firsts=1` | measured, 8 | `d47821a12cd4` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh outside-tables 17-of-25 helpers=19 h=6 width=2 batches=3 firsts=1` | measured, 8 | `d47821a12cd4` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh outside-tables 17-of-25 helpers=17 h=8 width=2 batches=3 firsts=1` | measured, 8 | `d47821a12cd4` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh outside-tables 17-of-25 helpers=25 h=8 width=2 firsts=0` | measured, 8 | `d47821a12cd4` |

<a id="t3-n5-f2-helpers3-h1-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 3, h = 1, width = 3, early = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-helpers3-h1-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 289 kB | 289 kB | 289 kB | mean | 8 |
| <a id="wall-first-t3-n5-f2-helpers3-h1-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 194 ms | 187 ms | 203 ms | median | 8 |

<a id="t3-n5-f2-helpers4-h1-width3-early0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 4, h = 1, width = 3, early = 0, length = 3, batch = 3, slots = 2, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-helpers4-h1-width3-early0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run"></a>bytes-first | 183 kB | 162 kB | 307 kB | mean | 8 |
| <a id="wall-first-t3-n5-f2-helpers4-h1-width3-early0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run"></a>wall-first | 56 ms | 55.4 ms | 59.3 ms | median | 8 |

<a id="t3-n5-f2-helpers7-h2-width3-early0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 7, h = 2, width = 3, early = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-helpers7-h2-width3-early0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>bytes-first | 105 kB | 101 kB | 108 kB | mean | 8 |
| <a id="wall-first-t3-n5-f2-helpers7-h2-width3-early0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>wall-first | 73.2 ms | 72.7 ms | 73.8 ms | median | 8 |

<a id="t3-n5-f2-helpers10-h3-width3-early0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 10, h = 3, width = 3, early = 0, length = 3, batch = 3, slots = 4, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-helpers10-h3-width3-early0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run"></a>bytes-first | 109 kB | 99.9 kB | 193 kB | mean | 48 |
| <a id="wall-first-t3-n5-f2-helpers10-h3-width3-early0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run"></a>wall-first | 97.8 ms | 95.6 ms | 103 ms | median | 48 |

<a id="t3-n5-f2-helpers13-h4-width3-early0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 13, h = 4, width = 3, early = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-helpers13-h4-width3-early0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>bytes-first | 105 kB | 102 kB | 106 kB | mean | 8 |
| <a id="wall-first-t3-n5-f2-helpers13-h4-width3-early0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>wall-first | 195 ms | 195 ms | 199 ms | median | 8 |

<a id="t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 3, n = 5, f = 2, helpers = 13, h = 4, width = 2, early = 0, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 17.1 kB | 17.1 kB | 17.1 kB | mean | 420 |
| <a id="bytes-later-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 30.1 kB | 28.8 kB | 31.5 kB | mean | 239 |
| <a id="cpu-party-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 31.8 ms | 31.2 ms | 32.4 ms | median | 239 |
| <a id="in-bytes-later-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 93.2 kB | 89.1 kB | 97.7 kB | mean | 239 |
| <a id="store-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 270 kB | 270 kB | 270 kB | mean | 1 |

<a id="t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 3, n = 5, f = 2, helpers = 13, h = 4, width = 2, early = 0, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 5.06 kB | 4.97 kB | 5.15 kB | mean | 239 |
| <a id="cpu-party-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 7.95 ms | 7.82 ms | 8.09 ms | median | 239 |
| <a id="in-bytes-later-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 6.52 kB | 6.25 kB | 6.82 kB | mean | 239 |
| <a id="store-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.51 kB | 5.51 kB | 5.51 kB | mean | 1 |
| <a id="store-pool-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 171 kB | 155 kB | 186 kB | mean | 2 |

<a id="t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 13, h = 4, width = 2, early = 0, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>accept | 0.566 | 0.538 | 0.595 | mean | 422 |
| <a id="attempts-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.77 | 1.68 | 1.86 | mean | 239 |
| <a id="attempts-used-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.77 | 1.68 | 1.86 | mean | 239 |
| <a id="bytes-enrol-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 124 kB | 124 kB | 124 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 30.1 kB | 28.8 kB | 31.6 kB | mean | 239 |
| <a id="bytes-offline-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 30.1 kB | 28.8 kB | 31.6 kB | mean | 239 |
| <a id="bytes-online-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.05 kB | 4.97 kB | 5.15 kB | mean | 239 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 2.23 MB | 2.23 MB | 2.23 MB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.23 MB | 1.18 MB | 1.29 MB | mean | 239 |
| <a id="coordinator-bytes-offline-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.23 MB | 1.17 MB | 1.29 MB | mean | 239 |
| <a id="coordinator-bytes-online-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.51 kB | 2.43 kB | 2.59 kB | mean | 239 |
| <a id="cpu-coordinator-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 10 ms | 9.88 ms | 10.2 ms | median | 239 |
| <a id="cpu-coordinator-enrol-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 116 µs | 115 µs | 117 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 3.48 ms | 3.39 ms | 3.56 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.54 ms | 3.49 ms | 3.59 ms | median | 239 |
| <a id="cpu-coordinator-online-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.49 ms | 6.39 ms | 6.58 ms | median | 239 |
| <a id="cpu-party-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 33.1 ms | 32.5 ms | 33.7 ms | median | 239 |
| <a id="cpu-party-enrol-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 103 µs | 99.7 µs | 106 µs | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 49.4 ms | 49.2 ms | 49.5 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 27.3 ms | 26.8 ms | 27.8 ms | median | 239 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 37 ms | 36.8 ms | 37.1 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 25.8 ms | 25.3 ms | 26.3 ms | median | 239 |
| <a id="cpu-party-mean-online-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 7.88 ms | 7.74 ms | 8.02 ms | median | 239 |
| <a id="cpu-party-offline-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 33.1 ms | 32.5 ms | 33.7 ms | median | 239 |
| <a id="cpu-party-online-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 7.92 ms | 7.79 ms | 8.05 ms | median | 239 |
| <a id="format-rate-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.96 | 0.95 | 0.969 | mean | 249 |
| <a id="in-bytes-keygen-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 159 kB | 159 kB | 159 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 93.2 kB | 89.1 kB | 97.7 kB | mean | 239 |
| <a id="in-bytes-offline-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 93.2 kB | 89.1 kB | 97.7 kB | mean | 239 |
| <a id="in-bytes-online-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 835 B | 809 B | 865 B | mean | 239 |
| <a id="kits-used-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.53 | 2.43 | 2.63 | mean | 239 |
| <a id="lists-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>lists | 1.04 | 1.03 | 1.05 | mean | 239 |
| <a id="rounds-enrol-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 12 |
| <a id="rounds-online-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.38 | 6.18 | 6.6 | mean | 239 |
| <a id="rounds-online-p90-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 9.2 | 5 | 20 | p90 | 239 |
| <a id="store-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store | 270 kB | 270 kB | 270 kB | mean | 2 |
| <a id="test-rate-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.59 | 0.566 | 0.614 | mean | 422 |
| <a id="verify-bytes-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall | 53 ms | 52.2 ms | 53.8 ms | median | 239 |
| <a id="wall-keygen-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 54.4 ms | 54.4 ms | 54.4 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 38.6 ms | 38 ms | 39.2 ms | median | 239 |
| <a id="wall-online-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online | 14.4 ms | 14.2 ms | 14.7 ms | median | 239 |
| <a id="wall-online-p90-t3-n5-f2-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 22.3 ms | 11.5 ms | 44.4 ms | p90 | 239 |

<a id="t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 3, n = 5, f = 2, helpers = 13, h = 4, width = 0, early = 1, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 17.9 kB | 17.8 kB | 18 kB | mean | 420 |
| <a id="bytes-later-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 31.7 kB | 30.7 kB | 32.9 kB | mean | 237 |
| <a id="cpu-party-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 31.6 ms | 31.1 ms | 32.1 ms | median | 237 |
| <a id="in-bytes-later-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 94.1 kB | 90.7 kB | 97.8 kB | mean | 237 |
| <a id="store-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 270 kB | 270 kB | 270 kB | mean | 1 |

<a id="t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 3, n = 5, f = 2, helpers = 13, h = 4, width = 0, early = 1, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 7.77 kB | 7.53 kB | 8.03 kB | mean | 237 |
| <a id="cpu-party-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 11.3 ms | 11.3 ms | 11.3 ms | median | 237 |
| <a id="in-bytes-later-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 6.6 kB | 6.39 kB | 6.82 kB | mean | 237 |
| <a id="store-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.51 kB | 5.51 kB | 5.51 kB | mean | 1 |
| <a id="store-pool-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 165 kB | 162 kB | 168 kB | mean | 2 |

<a id="t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 13, h = 4, width = 0, early = 1, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>accept | 0.564 | 0.545 | 0.583 | mean | 420 |
| <a id="attempts-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.77 | 1.72 | 1.83 | mean | 237 |
| <a id="attempts-used-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.77 | 1.72 | 1.83 | mean | 237 |
| <a id="bytes-enrol-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 124 kB | 124 kB | 124 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 31.8 kB | 30.8 kB | 32.9 kB | mean | 237 |
| <a id="bytes-offline-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 31.8 kB | 30.8 kB | 32.9 kB | mean | 237 |
| <a id="bytes-online-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 7.77 kB | 7.53 kB | 8.02 kB | mean | 237 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 2.23 MB | 2.23 MB | 2.23 MB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.24 MB | 1.2 MB | 1.29 MB | mean | 237 |
| <a id="coordinator-bytes-offline-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.24 MB | 1.2 MB | 1.29 MB | mean | 237 |
| <a id="coordinator-bytes-online-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.59 kB | 2.55 kB | 2.63 kB | mean | 237 |
| <a id="cpu-coordinator-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 12.9 ms | 12.9 ms | 13 ms | median | 237 |
| <a id="cpu-coordinator-enrol-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 129 µs | 128 µs | 130 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 3.29 ms | 3.29 ms | 3.3 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.54 ms | 3.48 ms | 3.6 ms | median | 237 |
| <a id="cpu-coordinator-online-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 9.41 ms | 9.39 ms | 9.44 ms | median | 237 |
| <a id="cpu-party-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 32.8 ms | 32.3 ms | 33.4 ms | median | 237 |
| <a id="cpu-party-enrol-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 109 µs | 103 µs | 114 µs | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 51.7 ms | 50.8 ms | 52.6 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 27.8 ms | 27.3 ms | 28.2 ms | median | 237 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 37 ms | 36.9 ms | 37.1 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 25.7 ms | 25.2 ms | 26.1 ms | median | 237 |
| <a id="cpu-party-mean-online-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 11.3 ms | 11.2 ms | 11.3 ms | median | 237 |
| <a id="cpu-party-offline-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 32.8 ms | 32.3 ms | 33.4 ms | median | 237 |
| <a id="cpu-party-online-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 11.3 ms | 11.2 ms | 11.3 ms | median | 237 |
| <a id="format-rate-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.971 | 0.961 | 0.983 | mean | 244 |
| <a id="in-bytes-keygen-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 159 kB | 159 kB | 159 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 94.1 kB | 90.7 kB | 97.8 kB | mean | 237 |
| <a id="in-bytes-offline-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 94.1 kB | 90.7 kB | 97.8 kB | mean | 237 |
| <a id="in-bytes-online-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 863 B | 850 B | 877 B | mean | 237 |
| <a id="kits-used-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>kits-used | 3.81 | 3.79 | 3.82 | mean | 237 |
| <a id="lists-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.03 | 1.04 | mean | 237 |
| <a id="rounds-enrol-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 12 |
| <a id="rounds-online-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 4.87 | 4.84 | 4.91 | mean | 237 |
| <a id="rounds-online-p90-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 7 | 4 | 14 | p90 | 237 |
| <a id="store-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store | 270 kB | 270 kB | 270 kB | mean | 2 |
| <a id="test-rate-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.581 | 0.555 | 0.607 | mean | 420 |
| <a id="verify-bytes-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall | 58.7 ms | 58 ms | 59.3 ms | median | 237 |
| <a id="wall-keygen-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 56.1 ms | 55.2 ms | 57 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 38 ms | 37.4 ms | 38.6 ms | median | 237 |
| <a id="wall-online-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online | 20.7 ms | 20.6 ms | 20.8 ms | median | 237 |
| <a id="wall-online-p90-t3-n5-f2-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 32.3 ms | 16.4 ms | 55.2 ms | p90 | 237 |

<a id="t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 3, n = 5, f = 2, helpers = 3, h = 1, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 72.8 kB | 72.7 kB | 72.9 kB | mean | 288 |
| <a id="bytes-later-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 129 kB | 128 kB | 130 kB | mean | 163 |
| <a id="cpu-party-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 54 ms | 53.8 ms | 54.2 ms | median | 163 |
| <a id="in-bytes-later-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 96.2 kB | 95.6 kB | 96.8 kB | mean | 163 |
| <a id="store-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 25.8 kB | 25.8 kB | 25.8 kB | mean | 1 |

<a id="t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 3, n = 5, f = 2, helpers = 3, h = 1, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 4.33 kB | 4.3 kB | 4.36 kB | mean | 163 |
| <a id="cpu-party-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 6.59 ms | 6.57 ms | 6.61 ms | median | 163 |
| <a id="in-bytes-later-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 5.69 kB | 5.67 kB | 5.72 kB | mean | 163 |
| <a id="store-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.2 kB | 5.2 kB | 5.2 kB | mean | 1 |
| <a id="store-pool-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 147 kB | 145 kB | 150 kB | mean | 2 |

<a id="t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 3, h = 1, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.568 | 0.562 | 0.574 | mean | 287 |
| <a id="attempts-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.76 | 1.74 | 1.78 | mean | 163 |
| <a id="attempts-used-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.76 | 1.74 | 1.78 | mean | 163 |
| <a id="bytes-enrol-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 105 kB | 105 kB | 105 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 129 kB | 128 kB | 130 kB | mean | 163 |
| <a id="bytes-offline-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 129 kB | 128 kB | 130 kB | mean | 163 |
| <a id="bytes-online-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.33 kB | 4.3 kB | 4.35 kB | mean | 163 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 421 kB | 421 kB | 421 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 306 kB | 304 kB | 308 kB | mean | 163 |
| <a id="coordinator-bytes-offline-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 304 kB | 302 kB | 306 kB | mean | 163 |
| <a id="coordinator-bytes-online-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.67 kB | 1.66 kB | 1.69 kB | mean | 163 |
| <a id="cpu-coordinator-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 7.35 ms | 7.34 ms | 7.36 ms | median | 163 |
| <a id="cpu-coordinator-enrol-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 42.5 µs | 42.4 µs | 42.6 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.73 ms | 1.69 ms | 1.77 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.11 ms | 1.1 ms | 1.12 ms | median | 163 |
| <a id="cpu-coordinator-online-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.24 ms | 6.23 ms | 6.24 ms | median | 163 |
| <a id="cpu-party-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 54.4 ms | 54.2 ms | 54.6 ms | median | 163 |
| <a id="cpu-party-enrol-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 97.6 µs | 94.6 µs | 101 µs | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 19.7 ms | 19.5 ms | 19.9 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 30.3 ms | 30.2 ms | 30.4 ms | median | 163 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 9.04 ms | 8.97 ms | 9.11 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 27 ms | 26.9 ms | 27.1 ms | median | 163 |
| <a id="cpu-party-mean-online-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 6.5 ms | 6.5 ms | 6.5 ms | median | 163 |
| <a id="cpu-party-offline-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 54.4 ms | 54.2 ms | 54.6 ms | median | 163 |
| <a id="cpu-party-online-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 6.56 ms | 6.54 ms | 6.58 ms | median | 163 |
| <a id="format-rate-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.982 | 0.976 | 0.988 | mean | 166 |
| <a id="in-bytes-keygen-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 96.2 kB | 95.6 kB | 96.8 kB | mean | 163 |
| <a id="in-bytes-offline-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 96.2 kB | 95.6 kB | 96.8 kB | mean | 163 |
| <a id="in-bytes-online-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 558 B | 554 B | 562 B | mean | 163 |
| <a id="kits-used-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.47 | 2.46 | 2.47 | mean | 163 |
| <a id="lists-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.01 | 1.02 | mean | 163 |
| <a id="rounds-enrol-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 32 | 32 | 32 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.26 | 6.23 | 6.29 | mean | 163 |
| <a id="rounds-online-p90-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 9 | 5 | 20 | p90 | 163 |
| <a id="store-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 153 kB | 150 kB | 155 kB | mean | 2 |
| <a id="test-rate-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.578 | 0.575 | 0.582 | mean | 287 |
| <a id="verify-bytes-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 104 µs | median | 1984 |
| <a id="wall-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 69 ms | 68.9 ms | 69.2 ms | median | 163 |
| <a id="wall-keygen-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 22 ms | 21.7 ms | 22.3 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 56.2 ms | 56 ms | 56.4 ms | median | 163 |
| <a id="wall-online-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 12.8 ms | 12.8 ms | 12.8 ms | median | 163 |
| <a id="wall-online-p90-t3-n5-f2-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 20.3 ms | 10.5 ms | 40.5 ms | p90 | 163 |

<a id="t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 3, n = 5, f = 2, helpers = 4, h = 1, width = 2, early = 0, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 37.1 kB | 37 kB | 37.2 kB | mean | 432 |
| <a id="bytes-later-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 61.7 kB | 60.5 kB | 62.9 kB | mean | 260 |
| <a id="cpu-party-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 6.92 ms | 6.8 ms | 7.03 ms | median | 260 |
| <a id="in-bytes-later-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 88 kB | 86.1 kB | 90.1 kB | mean | 260 |
| <a id="store-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 58.4 kB | 58.4 kB | 58.4 kB | mean | 1 |

<a id="t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 3, n = 5, f = 2, helpers = 4, h = 1, width = 2, early = 0, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 4.35 kB | 4.32 kB | 4.37 kB | mean | 260 |
| <a id="cpu-party-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 6.39 ms | 6.33 ms | 6.45 ms | median | 260 |
| <a id="in-bytes-later-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 5.38 kB | 5.28 kB | 5.49 kB | mean | 260 |
| <a id="store-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.23 kB | 5.23 kB | 5.23 kB | mean | 1 |
| <a id="store-pool-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 150 kB | 148 kB | 152 kB | mean | 2 |

<a id="t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 4, h = 1, width = 2, early = 0, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>accept | 0.612 | 0.605 | 0.619 | mean | 425 |
| <a id="attempts-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.63 | 1.62 | 1.65 | mean | 260 |
| <a id="attempts-used-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.63 | 1.62 | 1.65 | mean | 260 |
| <a id="bytes-enrol-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 84.9 kB | 84.9 kB | 84.9 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 61.7 kB | 60.5 kB | 62.9 kB | mean | 260 |
| <a id="bytes-offline-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 61.7 kB | 60.5 kB | 62.9 kB | mean | 260 |
| <a id="bytes-online-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.34 kB | 4.32 kB | 4.37 kB | mean | 260 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 546 kB | 546 kB | 546 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 368 kB | 360 kB | 377 kB | mean | 260 |
| <a id="coordinator-bytes-offline-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 367 kB | 358 kB | 375 kB | mean | 260 |
| <a id="coordinator-bytes-online-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.63 kB | 1.62 kB | 1.63 kB | mean | 260 |
| <a id="cpu-coordinator-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 7.39 ms | 7.35 ms | 7.42 ms | median | 260 |
| <a id="cpu-coordinator-enrol-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 44.1 µs | 42.7 µs | 45.6 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.53 ms | 1.53 ms | 1.54 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.3 ms | 1.28 ms | 1.31 ms | median | 260 |
| <a id="cpu-coordinator-online-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.09 ms | 6.04 ms | 6.14 ms | median | 260 |
| <a id="cpu-party-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 7.02 ms | 6.91 ms | 7.13 ms | median | 260 |
| <a id="cpu-party-enrol-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 108 µs | 103 µs | 113 µs | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 13.1 ms | 13.1 ms | 13.2 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 6.68 ms | 6.64 ms | 6.72 ms | median | 260 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 7.48 ms | 7.45 ms | 7.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 3.96 ms | 3.9 ms | 4.03 ms | median | 260 |
| <a id="cpu-party-mean-online-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 6.34 ms | 6.29 ms | 6.4 ms | median | 260 |
| <a id="cpu-party-offline-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 7.02 ms | 6.91 ms | 7.13 ms | median | 260 |
| <a id="cpu-party-online-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 6.37 ms | 6.31 ms | 6.42 ms | median | 260 |
| <a id="format-rate-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.97 | 0.964 | 0.977 | mean | 268 |
| <a id="in-bytes-keygen-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 114 kB | 114 kB | 114 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 88 kB | 86.1 kB | 90.1 kB | mean | 260 |
| <a id="in-bytes-offline-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 88 kB | 86.1 kB | 90.1 kB | mean | 260 |
| <a id="in-bytes-online-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 542 B | 540 B | 543 B | mean | 260 |
| <a id="kits-used-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.41 | 2.36 | 2.45 | mean | 260 |
| <a id="lists-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>lists | 1.04 | 1.02 | 1.05 | mean | 260 |
| <a id="rounds-enrol-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 12 |
| <a id="rounds-online-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.11 | 6.06 | 6.16 | mean | 260 |
| <a id="rounds-online-p90-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 9 | 5 | 19 | p90 | 260 |
| <a id="store-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>store | 155 kB | 153 kB | 157 kB | mean | 2 |
| <a id="test-rate-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.631 | 0.619 | 0.642 | mean | 425 |
| <a id="verify-bytes-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall | 21 ms | 20.9 ms | 21 ms | median | 260 |
| <a id="wall-keygen-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 15 ms | 14.9 ms | 15 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 8.49 ms | 8.33 ms | 8.65 ms | median | 260 |
| <a id="wall-online-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online | 12.5 ms | 12.4 ms | 12.6 ms | median | 260 |
| <a id="wall-online-p90-t3-n5-f2-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 20.3 ms | 10.4 ms | 40.3 ms | p90 | 260 |

<a id="t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 3, n = 5, f = 2, helpers = 7, h = 2, width = 2, early = 0, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 25.4 kB | 25.4 kB | 25.5 kB | mean | 432 |
| <a id="bytes-later-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 45.6 kB | 45 kB | 46.2 kB | mean | 241 |
| <a id="cpu-party-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 8.59 ms | 8.55 ms | 8.62 ms | median | 241 |
| <a id="in-bytes-later-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 95 kB | 93.8 kB | 96.2 kB | mean | 241 |
| <a id="store-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 83.2 kB | 83.2 kB | 83.2 kB | mean | 1 |

<a id="t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 3, n = 5, f = 2, helpers = 7, h = 2, width = 2, early = 0, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 4.68 kB | 4.6 kB | 4.75 kB | mean | 241 |
| <a id="cpu-party-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 7.13 ms | 7.07 ms | 7.18 ms | median | 241 |
| <a id="in-bytes-later-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 6.08 kB | 6 kB | 6.16 kB | mean | 241 |
| <a id="store-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.32 kB | 5.32 kB | 5.32 kB | mean | 1 |
| <a id="store-pool-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 157 kB | 157 kB | 158 kB | mean | 2 |

<a id="t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 7, h = 2, width = 2, early = 0, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>accept | 0.557 | 0.548 | 0.565 | mean | 433 |
| <a id="attempts-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.8 | 1.77 | 1.82 | mean | 241 |
| <a id="attempts-used-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.8 | 1.77 | 1.82 | mean | 241 |
| <a id="bytes-enrol-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 91.5 kB | 91.5 kB | 91.5 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 45.6 kB | 45 kB | 46.2 kB | mean | 241 |
| <a id="bytes-offline-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 45.6 kB | 45 kB | 46.2 kB | mean | 241 |
| <a id="bytes-online-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.67 kB | 4.6 kB | 4.75 kB | mean | 241 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 987 kB | 987 kB | 987 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 683 kB | 675 kB | 692 kB | mean | 241 |
| <a id="coordinator-bytes-offline-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 681 kB | 673 kB | 690 kB | mean | 241 |
| <a id="coordinator-bytes-online-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.99 kB | 1.96 kB | 2.02 kB | mean | 241 |
| <a id="cpu-coordinator-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 8.59 ms | 8.46 ms | 8.73 ms | median | 241 |
| <a id="cpu-coordinator-enrol-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 63.9 µs | 62.1 µs | 65.7 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.04 ms | 2.03 ms | 2.04 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.12 ms | 2.04 ms | 2.2 ms | median | 241 |
| <a id="cpu-coordinator-online-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.47 ms | 6.41 ms | 6.53 ms | median | 241 |
| <a id="cpu-party-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 8.89 ms | 8.81 ms | 8.97 ms | median | 241 |
| <a id="cpu-party-enrol-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 102 µs | 102 µs | 102 µs | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 17 ms | 17 ms | 17 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 8.14 ms | 8.09 ms | 8.18 ms | median | 241 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 11.5 ms | 11.5 ms | 11.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 6.02 ms | 5.99 ms | 6.04 ms | median | 241 |
| <a id="cpu-party-mean-online-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 7.06 ms | 7 ms | 7.13 ms | median | 241 |
| <a id="cpu-party-offline-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 8.89 ms | 8.81 ms | 8.97 ms | median | 241 |
| <a id="cpu-party-online-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 7.1 ms | 7.04 ms | 7.16 ms | median | 241 |
| <a id="format-rate-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.953 | 0.937 | 0.968 | mean | 253 |
| <a id="in-bytes-keygen-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 125 kB | 125 kB | 125 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 95 kB | 93.8 kB | 96.2 kB | mean | 241 |
| <a id="in-bytes-offline-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 95 kB | 93.8 kB | 96.2 kB | mean | 241 |
| <a id="in-bytes-online-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 664 B | 654 B | 675 B | mean | 241 |
| <a id="kits-used-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.56 | 2.51 | 2.6 | mean | 241 |
| <a id="lists-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>lists | 1.05 | 1.03 | 1.07 | mean | 241 |
| <a id="rounds-enrol-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 12 |
| <a id="rounds-online-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.45 | 6.34 | 6.56 | mean | 241 |
| <a id="rounds-online-p90-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 10 | 5 | 15 | p90 | 241 |
| <a id="store-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store | 163 kB | 162 kB | 163 kB | mean | 2 |
| <a id="test-rate-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.584 | 0.583 | 0.585 | mean | 433 |
| <a id="verify-bytes-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall | 25.1 ms | 24.8 ms | 25.3 ms | median | 241 |
| <a id="wall-keygen-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 19.6 ms | 19.6 ms | 19.6 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 11.5 ms | 11.4 ms | 11.6 ms | median | 241 |
| <a id="wall-online-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online | 13.6 ms | 13.5 ms | 13.7 ms | median | 241 |
| <a id="wall-online-p90-t3-n5-f2-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 20.9 ms | 10.8 ms | 31.6 ms | p90 | 241 |

<a id="t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 3, n = 5, f = 2, helpers = 10, h = 3, width = 2, early = 0, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, role = helper

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 20.3 kB | 20.2 kB | 20.3 kB | mean | 2592 |
| <a id="bytes-later-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 36 kB | 33 kB | 39.6 kB | mean | 1459 |
| <a id="cpu-party-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 11.7 ms | 11.1 ms | 12.3 ms | median | 1459 |
| <a id="in-bytes-later-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 94.2 kB | 86.1 kB | 104 kB | mean | 1459 |
| <a id="store-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 110 kB | 110 kB | 110 kB | mean | 1 |

<a id="t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 3, n = 5, f = 2, helpers = 10, h = 3, width = 2, early = 0, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, role = signer

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 4.82 kB | 4.7 kB | 4.99 kB | mean | 1459 |
| <a id="cpu-party-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 7.38 ms | 7.16 ms | 7.56 ms | median | 1459 |
| <a id="in-bytes-later-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 6.29 kB | 5.79 kB | 6.9 kB | mean | 1459 |
| <a id="store-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.42 kB | 5.42 kB | 5.42 kB | mean | 1 |
| <a id="store-pool-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 160 kB | 151 kB | 169 kB | mean | 12 |

<a id="t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 10, h = 3, width = 2, early = 0, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>accept | 0.564 | 0.505 | 0.624 | mean | 2585 |
| <a id="attempts-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.77 | 1.6 | 1.98 | mean | 1459 |
| <a id="attempts-used-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.77 | 1.6 | 1.98 | mean | 1459 |
| <a id="bytes-enrol-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 12 |
| <a id="bytes-keygen-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 102 kB | 102 kB | 102 kB | mean | 12 |
| <a id="bytes-later-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 36.1 kB | 33.1 kB | 39.7 kB | mean | 1459 |
| <a id="bytes-offline-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 36.1 kB | 33.1 kB | 39.7 kB | mean | 1459 |
| <a id="bytes-online-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.82 kB | 4.69 kB | 4.99 kB | mean | 1459 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.51 MB | 1.51 MB | 1.51 MB | mean | 12 |
| <a id="coordinator-bytes-later-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 960 kB | 878 kB | 1.06 MB | mean | 1459 |
| <a id="coordinator-bytes-offline-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 958 kB | 876 kB | 1.06 MB | mean | 1459 |
| <a id="coordinator-bytes-online-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.23 kB | 2.1 kB | 2.37 kB | mean | 1459 |
| <a id="cpu-coordinator-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 8.76 ms | 8.45 ms | 9.03 ms | median | 1459 |
| <a id="cpu-coordinator-enrol-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 95 µs | 90.7 µs | 110 µs | median | 12 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.61 ms | 2.6 ms | 2.66 ms | median | 12 |
| <a id="cpu-coordinator-offline-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.37 ms | 2.27 ms | 2.47 ms | median | 1459 |
| <a id="cpu-coordinator-online-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.39 ms | 6.19 ms | 6.55 ms | median | 1459 |
| <a id="cpu-party-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 12.1 ms | 11.5 ms | 12.6 ms | median | 1459 |
| <a id="cpu-party-enrol-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 104 µs | 102 µs | 106 µs | median | 12 |
| <a id="cpu-party-keygen-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 23.2 ms | 23.1 ms | 23.3 ms | median | 12 |
| <a id="cpu-party-mean-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 10.7 ms | 10.2 ms | 11.2 ms | median | 1459 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 17 ms | 16.9 ms | 17 ms | median | 12 |
| <a id="cpu-party-mean-offline-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 9.01 ms | 8.58 ms | 9.48 ms | median | 1459 |
| <a id="cpu-party-mean-online-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 7.32 ms | 7.09 ms | 7.49 ms | median | 1459 |
| <a id="cpu-party-offline-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 12.1 ms | 11.5 ms | 12.6 ms | median | 1459 |
| <a id="cpu-party-online-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 7.35 ms | 7.13 ms | 7.53 ms | median | 1459 |
| <a id="format-rate-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.966 | 0.929 | 0.985 | mean | 1510 |
| <a id="in-bytes-keygen-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 137 kB | 137 kB | 137 kB | mean | 12 |
| <a id="in-bytes-later-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 94.2 kB | 86.1 kB | 104 kB | mean | 1459 |
| <a id="in-bytes-offline-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 94.2 kB | 86.1 kB | 104 kB | mean | 1459 |
| <a id="in-bytes-online-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 745 B | 701 B | 791 B | mean | 1459 |
| <a id="kits-used-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.51 | 2.37 | 2.62 | mean | 1459 |
| <a id="lists-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>lists | 1.04 | 1.02 | 1.08 | mean | 1459 |
| <a id="rounds-enrol-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 12 |
| <a id="rounds-keygen-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 12 |
| <a id="rounds-offline-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 72 |
| <a id="rounds-online-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.35 | 6.04 | 6.66 | mean | 1459 |
| <a id="rounds-online-p90-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 10 | 5 | 32 | p90 | 1459 |
| <a id="store-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>store | 166 kB | 156 kB | 175 kB | mean | 12 |
| <a id="test-rate-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.584 | 0.518 | 0.638 | mean | 2585 |
| <a id="verify-bytes-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.7 µs | 99.5 µs | 99.8 µs | median | 1984 |
| <a id="wall-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall | 29.3 ms | 28 ms | 30.3 ms | median | 1459 |
| <a id="wall-keygen-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 26.6 ms | 26.5 ms | 26.9 ms | median | 12 |
| <a id="wall-offline-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 15.6 ms | 14.8 ms | 16.2 ms | median | 1459 |
| <a id="wall-online-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online | 13.8 ms | 13.3 ms | 14.1 ms | median | 1459 |
| <a id="wall-online-p90-t3-n5-f2-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 21.4 ms | 11 ms | 74.3 ms | p90 | 1459 |

<a id="t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 3, n = 5, f = 2, helpers = 3, h = 1, width = 0, early = 1, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 76.5 kB | 76.5 kB | 76.5 kB | mean | 288 |
| <a id="bytes-later-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 131 kB | 128 kB | 134 kB | mean | 168 |
| <a id="cpu-party-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 52.3 ms | 51.9 ms | 52.8 ms | median | 168 |
| <a id="in-bytes-later-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 93.5 kB | 91.4 kB | 95.8 kB | mean | 168 |
| <a id="store-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 25.8 kB | 25.8 kB | 25.8 kB | mean | 1 |

<a id="t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 3, n = 5, f = 2, helpers = 3, h = 1, width = 0, early = 1, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 6.86 kB | 6.61 kB | 7.12 kB | mean | 168 |
| <a id="cpu-party-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 9.7 ms | 9.58 ms | 9.83 ms | median | 168 |
| <a id="in-bytes-later-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 5.57 kB | 5.44 kB | 5.71 kB | mean | 168 |
| <a id="store-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.2 kB | 5.2 kB | 5.2 kB | mean | 1 |
| <a id="store-pool-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 148 kB | 145 kB | 150 kB | mean | 2 |

<a id="t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 3, h = 1, width = 0, early = 1, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.587 | 0.566 | 0.61 | mean | 286 |
| <a id="attempts-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.7 | 1.64 | 1.77 | mean | 168 |
| <a id="attempts-used-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.7 | 1.64 | 1.77 | mean | 168 |
| <a id="bytes-enrol-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 105 kB | 105 kB | 105 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 131 kB | 128 kB | 134 kB | mean | 168 |
| <a id="bytes-offline-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 131 kB | 128 kB | 134 kB | mean | 168 |
| <a id="bytes-online-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 6.86 kB | 6.61 kB | 7.12 kB | mean | 168 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 421 kB | 421 kB | 421 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 297 kB | 290 kB | 305 kB | mean | 168 |
| <a id="coordinator-bytes-offline-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 296 kB | 289 kB | 303 kB | mean | 168 |
| <a id="coordinator-bytes-online-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.75 kB | 1.7 kB | 1.8 kB | mean | 168 |
| <a id="cpu-coordinator-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 10.3 ms | 10.1 ms | 10.4 ms | median | 168 |
| <a id="cpu-coordinator-enrol-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 44.4 µs | 43.3 µs | 45.4 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.61 ms | 1.59 ms | 1.62 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.05 ms | 1.03 ms | 1.07 ms | median | 168 |
| <a id="cpu-coordinator-online-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 9.23 ms | 9.11 ms | 9.35 ms | median | 168 |
| <a id="cpu-party-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 52.5 ms | 52.1 ms | 52.9 ms | median | 168 |
| <a id="cpu-party-enrol-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 93.5 µs | 93.4 µs | 93.7 µs | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 19.4 ms | 19.4 ms | 19.4 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 31 ms | 30.7 ms | 31.3 ms | median | 168 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 8.9 ms | 8.89 ms | 8.91 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 26.2 ms | 26 ms | 26.4 ms | median | 168 |
| <a id="cpu-party-mean-online-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 9.66 ms | 9.53 ms | 9.78 ms | median | 168 |
| <a id="cpu-party-offline-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 52.5 ms | 52.1 ms | 52.9 ms | median | 168 |
| <a id="cpu-party-online-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 9.68 ms | 9.55 ms | 9.8 ms | median | 168 |
| <a id="format-rate-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.966 | 0.953 | 0.977 | mean | 174 |
| <a id="in-bytes-keygen-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 93.5 kB | 91.4 kB | 95.8 kB | mean | 168 |
| <a id="in-bytes-offline-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 93.5 kB | 91.4 kB | 95.8 kB | mean | 168 |
| <a id="in-bytes-online-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 583 B | 567 B | 599 B | mean | 168 |
| <a id="kits-used-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 3.74 | 3.65 | 3.84 | mean | 168 |
| <a id="lists-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.04 | 1.02 | 1.06 | mean | 168 |
| <a id="rounds-enrol-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 32 | 32 | 32 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 4.83 | 4.71 | 4.95 | mean | 168 |
| <a id="rounds-online-p90-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 7 | 4 | 13 | p90 | 168 |
| <a id="store-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 153 kB | 151 kB | 156 kB | mean | 2 |
| <a id="test-rate-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.608 | 0.593 | 0.624 | mean | 286 |
| <a id="verify-bytes-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 73.3 ms | 72.5 ms | 74.1 ms | median | 168 |
| <a id="wall-keygen-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 21.4 ms | 21.4 ms | 21.4 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 54.4 ms | 53.8 ms | 54.9 ms | median | 168 |
| <a id="wall-online-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 18.9 ms | 18.7 ms | 19.2 ms | median | 168 |
| <a id="wall-online-p90-t3-n5-f2-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 30 ms | 15.3 ms | 45.7 ms | p90 | 168 |

<a id="t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 3, n = 5, f = 2, helpers = 4, h = 1, width = 0, early = 1, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 38.7 kB | 38.6 kB | 38.7 kB | mean | 432 |
| <a id="bytes-later-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 69.3 kB | 66.9 kB | 71.9 kB | mean | 241 |
| <a id="cpu-party-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 7.44 ms | 7.29 ms | 7.6 ms | median | 241 |
| <a id="in-bytes-later-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 95.2 kB | 91.7 kB | 98.8 kB | mean | 241 |
| <a id="store-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 58.4 kB | 58.4 kB | 58.4 kB | mean | 1 |

<a id="t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 3, n = 5, f = 2, helpers = 4, h = 1, width = 0, early = 1, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 7.25 kB | 6.99 kB | 7.52 kB | mean | 241 |
| <a id="cpu-party-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 9.87 ms | 9.74 ms | 10 ms | median | 241 |
| <a id="in-bytes-later-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 5.81 kB | 5.61 kB | 6.03 kB | mean | 241 |
| <a id="store-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.23 kB | 5.23 kB | 5.23 kB | mean | 1 |
| <a id="store-pool-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 145 kB | 143 kB | 146 kB | mean | 2 |

<a id="t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 4, h = 1, width = 0, early = 1, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>accept | 0.555 | 0.535 | 0.576 | mean | 434 |
| <a id="attempts-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.8 | 1.74 | 1.87 | mean | 241 |
| <a id="attempts-used-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.8 | 1.74 | 1.87 | mean | 241 |
| <a id="bytes-enrol-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 84.9 kB | 84.9 kB | 84.9 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 69.3 kB | 66.9 kB | 71.9 kB | mean | 241 |
| <a id="bytes-offline-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 69.3 kB | 66.9 kB | 71.9 kB | mean | 241 |
| <a id="bytes-online-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 7.24 kB | 6.99 kB | 7.52 kB | mean | 241 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 546 kB | 546 kB | 546 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 398 kB | 384 kB | 413 kB | mean | 241 |
| <a id="coordinator-bytes-offline-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 396 kB | 382 kB | 412 kB | mean | 241 |
| <a id="coordinator-bytes-online-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 1.79 kB | 1.74 kB | 1.84 kB | mean | 241 |
| <a id="cpu-coordinator-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 10.8 ms | 10.6 ms | 10.9 ms | median | 241 |
| <a id="cpu-coordinator-enrol-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 46.7 µs | 46.5 µs | 47 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 1.54 ms | 1.53 ms | 1.55 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.41 ms | 1.38 ms | 1.44 ms | median | 241 |
| <a id="cpu-coordinator-online-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 9.34 ms | 9.22 ms | 9.47 ms | median | 241 |
| <a id="cpu-party-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 9.87 ms | 9.74 ms | 10 ms | median | 241 |
| <a id="cpu-party-enrol-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 108 µs | 104 µs | 112 µs | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 13.2 ms | 13.2 ms | 13.2 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 8.48 ms | 8.33 ms | 8.62 ms | median | 241 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 7.49 ms | 7.49 ms | 7.49 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 4.26 ms | 4.18 ms | 4.35 ms | median | 241 |
| <a id="cpu-party-mean-online-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 9.83 ms | 9.7 ms | 9.96 ms | median | 241 |
| <a id="cpu-party-offline-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 7.52 ms | 7.35 ms | 7.69 ms | median | 241 |
| <a id="cpu-party-online-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 9.85 ms | 9.71 ms | 9.98 ms | median | 241 |
| <a id="format-rate-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.984 | 0.967 | 1 | mean | 245 |
| <a id="in-bytes-keygen-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 114 kB | 114 kB | 114 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 95.2 kB | 91.7 kB | 98.8 kB | mean | 241 |
| <a id="in-bytes-offline-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 95.2 kB | 91.7 kB | 98.8 kB | mean | 241 |
| <a id="in-bytes-online-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 597 B | 580 B | 614 B | mean | 241 |
| <a id="kits-used-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>kits-used | 3.79 | 3.7 | 3.9 | mean | 241 |
| <a id="lists-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.01 | 1.04 | mean | 241 |
| <a id="rounds-enrol-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 12 |
| <a id="rounds-online-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 4.88 | 4.76 | 5 | mean | 241 |
| <a id="rounds-online-p90-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 6 | 4 | 14 | p90 | 241 |
| <a id="store-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>store | 150 kB | 149 kB | 151 kB | mean | 2 |
| <a id="test-rate-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.565 | 0.553 | 0.576 | mean | 434 |
| <a id="verify-bytes-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall | 28.3 ms | 27.8 ms | 28.7 ms | median | 241 |
| <a id="wall-keygen-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 15 ms | 15 ms | 15.1 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 9.09 ms | 8.9 ms | 9.28 ms | median | 241 |
| <a id="wall-online-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online | 19.2 ms | 18.9 ms | 19.5 ms | median | 241 |
| <a id="wall-online-p90-t3-n5-f2-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 25.4 ms | 15.4 ms | 56 ms | p90 | 241 |

<a id="t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 3, n = 5, f = 2, helpers = 7, h = 2, width = 0, early = 1, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 26.7 kB | 26.6 kB | 26.7 kB | mean | 432 |
| <a id="bytes-later-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 46.3 kB | 45.1 kB | 47.5 kB | mean | 249 |
| <a id="cpu-party-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 8.31 ms | 8.21 ms | 8.41 ms | median | 249 |
| <a id="in-bytes-later-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 92.1 kB | 89.6 kB | 94.8 kB | mean | 249 |
| <a id="store-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 83.2 kB | 83.2 kB | 83.2 kB | mean | 1 |

<a id="t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 3, n = 5, f = 2, helpers = 7, h = 2, width = 0, early = 1, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 7.21 kB | 7.04 kB | 7.4 kB | mean | 249 |
| <a id="cpu-party-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 10.2 ms | 10.2 ms | 10.2 ms | median | 249 |
| <a id="in-bytes-later-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 5.92 kB | 5.77 kB | 6.07 kB | mean | 249 |
| <a id="store-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.32 kB | 5.32 kB | 5.32 kB | mean | 1 |
| <a id="store-pool-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 157 kB | 152 kB | 163 kB | mean | 2 |

<a id="t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 7, h = 2, width = 0, early = 1, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>accept | 0.575 | 0.56 | 0.59 | mean | 433 |
| <a id="attempts-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.74 | 1.7 | 1.79 | mean | 249 |
| <a id="attempts-used-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.74 | 1.7 | 1.79 | mean | 249 |
| <a id="bytes-enrol-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 91.5 kB | 91.5 kB | 91.5 kB | mean | 2 |
| <a id="bytes-later-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 46.3 kB | 45.2 kB | 47.5 kB | mean | 249 |
| <a id="bytes-offline-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 46.3 kB | 45.2 kB | 47.5 kB | mean | 249 |
| <a id="bytes-online-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 7.21 kB | 7.03 kB | 7.4 kB | mean | 249 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 987 kB | 987 kB | 987 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 663 kB | 645 kB | 682 kB | mean | 249 |
| <a id="coordinator-bytes-offline-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 661 kB | 643 kB | 680 kB | mean | 249 |
| <a id="coordinator-bytes-online-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.03 kB | 2.01 kB | 2.06 kB | mean | 249 |
| <a id="cpu-coordinator-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 11.5 ms | 11.4 ms | 11.5 ms | median | 249 |
| <a id="cpu-coordinator-enrol-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 69.8 µs | 69.7 µs | 69.9 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.07 ms | 2.04 ms | 2.09 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.13 ms | 2.1 ms | 2.15 ms | median | 249 |
| <a id="cpu-coordinator-online-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 9.33 ms | 9.29 ms | 9.36 ms | median | 249 |
| <a id="cpu-party-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 10.2 ms | 10.2 ms | 10.2 ms | median | 249 |
| <a id="cpu-party-enrol-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 103 µs | 102 µs | 104 µs | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 17.1 ms | 17 ms | 17.1 ms | median | 2 |
| <a id="cpu-party-mean-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 8.87 ms | 8.79 ms | 8.95 ms | median | 249 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 11.5 ms | 11.4 ms | 11.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 5.82 ms | 5.75 ms | 5.89 ms | median | 249 |
| <a id="cpu-party-mean-online-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 10.2 ms | 10.1 ms | 10.2 ms | median | 249 |
| <a id="cpu-party-offline-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 8.63 ms | 8.55 ms | 8.71 ms | median | 249 |
| <a id="cpu-party-online-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 10.2 ms | 10.1 ms | 10.2 ms | median | 249 |
| <a id="format-rate-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.965 | 0.962 | 0.968 | mean | 258 |
| <a id="in-bytes-keygen-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 125 kB | 125 kB | 125 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 92.1 kB | 89.6 kB | 94.8 kB | mean | 249 |
| <a id="in-bytes-offline-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 92.1 kB | 89.6 kB | 94.8 kB | mean | 249 |
| <a id="in-bytes-online-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 678 B | 670 B | 687 B | mean | 249 |
| <a id="kits-used-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>kits-used | 3.79 | 3.76 | 3.82 | mean | 249 |
| <a id="lists-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>lists | 1.04 | 1.03 | 1.05 | mean | 249 |
| <a id="rounds-enrol-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-offline-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 12 |
| <a id="rounds-online-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 4.86 | 4.84 | 4.88 | mean | 249 |
| <a id="rounds-online-p90-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 6 | 4 | 13 | p90 | 249 |
| <a id="store-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store | 163 kB | 157 kB | 168 kB | mean | 2 |
| <a id="test-rate-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.596 | 0.579 | 0.613 | mean | 433 |
| <a id="verify-bytes-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall | 30.7 ms | 30.5 ms | 30.9 ms | median | 249 |
| <a id="wall-keygen-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 19.6 ms | 19.6 ms | 19.7 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 11.2 ms | 11.1 ms | 11.3 ms | median | 249 |
| <a id="wall-online-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online | 19.5 ms | 19.4 ms | 19.6 ms | median | 249 |
| <a id="wall-online-p90-t3-n5-f2-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 25.9 ms | 15.5 ms | 46.7 ms | p90 | 249 |

<a id="t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 3, n = 5, f = 2, helpers = 10, h = 3, width = 0, early = 1, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, role = helper

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 21.2 kB | 21 kB | 21.4 kB | mean | 2592 |
| <a id="bytes-later-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 38.5 kB | 35.3 kB | 44 kB | mean | 1424 |
| <a id="cpu-party-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 11.7 ms | 11.3 ms | 12.4 ms | median | 1424 |
| <a id="in-bytes-later-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 96.7 kB | 87.6 kB | 111 kB | mean | 1424 |
| <a id="store-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 110 kB | 110 kB | 110 kB | mean | 1 |

<a id="t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 3, n = 5, f = 2, helpers = 10, h = 3, width = 0, early = 1, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, role = signer

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 7.77 kB | 7.15 kB | 8.95 kB | mean | 1424 |
| <a id="cpu-party-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 10.8 ms | 10.7 ms | 11.1 ms | median | 1424 |
| <a id="in-bytes-later-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 6.47 kB | 5.95 kB | 7.38 kB | mean | 1424 |
| <a id="store-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.42 kB | 5.42 kB | 5.42 kB | mean | 1 |
| <a id="store-pool-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 161 kB | 153 kB | 171 kB | mean | 12 |

<a id="t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>

## t = 3, n = 5, f = 2, helpers = 10, h = 3, width = 0, early = 1, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>accept | 0.549 | 0.475 | 0.598 | mean | 2594 |
| <a id="attempts-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.82 | 1.67 | 2.11 | mean | 1424 |
| <a id="attempts-used-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.82 | 1.67 | 2.11 | mean | 1424 |
| <a id="bytes-enrol-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 12 |
| <a id="bytes-keygen-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 102 kB | 102 kB | 102 kB | mean | 12 |
| <a id="bytes-later-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 38.6 kB | 35.4 kB | 44.1 kB | mean | 1424 |
| <a id="bytes-offline-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 38.6 kB | 35.4 kB | 44.1 kB | mean | 1424 |
| <a id="bytes-online-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 7.76 kB | 7.15 kB | 8.95 kB | mean | 1424 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.51 MB | 1.51 MB | 1.51 MB | mean | 12 |
| <a id="coordinator-bytes-later-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 986 kB | 894 kB | 1.14 MB | mean | 1424 |
| <a id="coordinator-bytes-offline-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 984 kB | 892 kB | 1.13 MB | mean | 1424 |
| <a id="coordinator-bytes-online-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 2.37 kB | 2.28 kB | 2.6 kB | mean | 1424 |
| <a id="cpu-coordinator-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 11.9 ms | 11.7 ms | 12.3 ms | median | 1424 |
| <a id="cpu-coordinator-enrol-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 88 µs | 84.8 µs | 88.6 µs | median | 12 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.58 ms | 2.53 ms | 2.62 ms | median | 12 |
| <a id="cpu-coordinator-offline-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.43 ms | 2.35 ms | 2.55 ms | median | 1424 |
| <a id="cpu-coordinator-online-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 9.5 ms | 9.41 ms | 9.7 ms | median | 1424 |
| <a id="cpu-party-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 12.1 ms | 11.7 ms | 12.7 ms | median | 1424 |
| <a id="cpu-party-enrol-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 103 µs | 100 µs | 109 µs | median | 12 |
| <a id="cpu-party-keygen-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 23.5 ms | 23.2 ms | 23.6 ms | median | 12 |
| <a id="cpu-party-mean-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 11.5 ms | 11.1 ms | 12.1 ms | median | 1424 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 17 ms | 16.9 ms | 17 ms | median | 12 |
| <a id="cpu-party-mean-offline-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 9.04 ms | 8.66 ms | 9.51 ms | median | 1424 |
| <a id="cpu-party-mean-online-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 10.8 ms | 10.7 ms | 11 ms | median | 1424 |
| <a id="cpu-party-offline-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 12.1 ms | 11.7 ms | 12.7 ms | median | 1424 |
| <a id="cpu-party-online-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 10.8 ms | 10.7 ms | 11 ms | median | 1424 |
| <a id="format-rate-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.955 | 0.923 | 0.982 | mean | 1491 |
| <a id="in-bytes-keygen-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 137 kB | 137 kB | 137 kB | mean | 12 |
| <a id="in-bytes-later-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 96.7 kB | 87.6 kB | 111 kB | mean | 1424 |
| <a id="in-bytes-offline-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 96.7 kB | 87.6 kB | 111 kB | mean | 1424 |
| <a id="in-bytes-online-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 792 B | 761 B | 868 B | mean | 1424 |
| <a id="kits-used-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>kits-used | 3.88 | 3.74 | 4.14 | mean | 1424 |
| <a id="lists-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>lists | 1.05 | 1.02 | 1.08 | mean | 1424 |
| <a id="rounds-enrol-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 12 |
| <a id="rounds-keygen-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 12 |
| <a id="rounds-offline-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 72 |
| <a id="rounds-online-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 4.98 | 4.82 | 5.34 | mean | 1424 |
| <a id="rounds-online-p90-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 7 | 4 | 20 | p90 | 1424 |
| <a id="store-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>store | 167 kB | 159 kB | 176 kB | mean | 12 |
| <a id="test-rate-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.575 | 0.502 | 0.648 | mean | 2594 |
| <a id="verify-bytes-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall | 35.8 ms | 35 ms | 37.2 ms | median | 1424 |
| <a id="wall-keygen-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 26.8 ms | 26.5 ms | 27 ms | median | 12 |
| <a id="wall-offline-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 15.6 ms | 14.9 ms | 16.3 ms | median | 1424 |
| <a id="wall-online-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online | 20.3 ms | 20.1 ms | 20.7 ms | median | 1424 |
| <a id="wall-online-p90-t3-n5-f2-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 31.5 ms | 15.9 ms | 80.3 ms | p90 | 1424 |

<a id="t17-n25-f16-helpers3-h1-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 3, h = 1, width = 3, early = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-helpers3-h1-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 355 kB | 289 kB | 553 kB | mean | 8 |
| <a id="wall-first-t17-n25-f16-helpers3-h1-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 195 ms | 194 ms | 242 ms | median | 8 |

<a id="t17-n25-f16-helpers4-h1-width3-early0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 4, h = 1, width = 3, early = 0, length = 3, batch = 3, slots = 2, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-helpers4-h1-width3-early0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run"></a>bytes-first | 184 kB | 163 kB | 308 kB | mean | 8 |
| <a id="wall-first-t17-n25-f16-helpers4-h1-width3-early0-length3-batch3-slots2-circuits-short-streams-aes-keygen-run"></a>wall-first | 59.9 ms | 59.2 ms | 61.3 ms | median | 8 |

<a id="t17-n25-f16-helpers5-h2-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 5, h = 2, width = 3, early = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-helpers5-h2-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 426 kB | 295 kB | 557 kB | mean | 2 |
| <a id="wall-first-t17-n25-f16-helpers5-h2-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 354 ms | 296 ms | 412 ms | median | 2 |

<a id="t17-n25-f16-helpers7-h2-width3-early0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 7, h = 2, width = 3, early = 0, length = 3, batch = 3, slots = 3, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-helpers7-h2-width3-early0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>bytes-first | 136 kB | 101 kB | 272 kB | mean | 8 |
| <a id="wall-first-t17-n25-f16-helpers7-h2-width3-early0-length3-batch3-slots3-circuits-short-streams-aes-keygen-run"></a>wall-first | 75.7 ms | 74.6 ms | 96.1 ms | median | 8 |

<a id="t17-n25-f16-helpers10-h3-width3-early0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 10, h = 3, width = 3, early = 0, length = 3, batch = 3, slots = 4, circuits = short, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-helpers10-h3-width3-early0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run"></a>bytes-first | 112 kB | 100 kB | 194 kB | mean | 48 |
| <a id="wall-first-t17-n25-f16-helpers10-h3-width3-early0-length3-batch3-slots4-circuits-short-streams-aes-keygen-run"></a>wall-first | 98.4 ms | 97.1 ms | 103 ms | median | 48 |

<a id="t17-n25-f16-helpers13-h4-width3-early0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 13, h = 4, width = 3, early = 0, length = 3, batch = 3, slots = 5, circuits = short, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-helpers13-h4-width3-early0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>bytes-first | 106 kB | 102 kB | 107 kB | mean | 8 |
| <a id="wall-first-t17-n25-f16-helpers13-h4-width3-early0-length3-batch3-slots5-circuits-short-streams-aes-keygen-run"></a>wall-first | 195 ms | 193 ms | 197 ms | median | 8 |

<a id="t17-n25-f16-helpers13-h6-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 13, h = 6, width = 3, early = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-helpers13-h6-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 442 kB | 305 kB | 580 kB | mean | 2 |
| <a id="wall-first-t17-n25-f16-helpers13-h6-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 470 ms | 397 ms | 543 ms | median | 2 |

<a id="t17-n25-f16-helpers19-h6-width3-early0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 19, h = 6, width = 3, early = 0, length = 3, batch = 3, slots = 7, circuits = short, streams = aes, keygen = run

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-helpers19-h6-width3-early0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>bytes-first | 103 kB | 103 kB | 103 kB | mean | 1 |
| <a id="wall-first-t17-n25-f16-helpers19-h6-width3-early0-length3-batch3-slots7-circuits-short-streams-aes-keygen-run"></a>wall-first | 1.69 s | 1.69 s | 1.69 s | median | 1 |

<a id="t17-n25-f16-helpers17-h8-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 17, h = 8, width = 3, early = 0, length = 3, batch = 3, slots = 1, circuits = short, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f16-helpers17-h8-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>bytes-first | 314 kB | 314 kB | 314 kB | mean | 1 |
| <a id="wall-first-t17-n25-f16-helpers17-h8-width3-early0-length3-batch3-slots1-circuits-short-streams-aes-keygen-run"></a>wall-first | 1.41 s | 1.41 s | 1.41 s | median | 1 |

<a id="t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 13, h = 4, width = 2, early = 0, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 17.1 kB | 17.1 kB | 17.1 kB | mean | 420 |
| <a id="bytes-later-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 30.7 kB | 29.4 kB | 32.1 kB | mean | 234 |
| <a id="cpu-party-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 32.6 ms | 31.8 ms | 33.3 ms | median | 234 |
| <a id="in-bytes-later-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 95.3 kB | 91.4 kB | 99.5 kB | mean | 234 |
| <a id="store-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 270 kB | 270 kB | 270 kB | mean | 1 |

<a id="t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 13, h = 4, width = 2, early = 0, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 5.02 kB | 4.92 kB | 5.13 kB | mean | 234 |
| <a id="cpu-party-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 8.13 ms | 7.88 ms | 8.38 ms | median | 234 |
| <a id="in-bytes-later-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 6.68 kB | 6.42 kB | 6.96 kB | mean | 234 |
| <a id="store-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 6.16 kB | 6.16 kB | 6.16 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 159 kB | 159 kB | 160 kB | mean | 2 |

<a id="t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 13, h = 4, width = 2, early = 0, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>accept | 0.56 | 0.536 | 0.584 | mean | 418 |
| <a id="attempts-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.79 | 1.71 | 1.87 | mean | 234 |
| <a id="attempts-used-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.79 | 1.71 | 1.87 | mean | 234 |
| <a id="bytes-enrol-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 157 kB | 157 kB | 157 kB | mean | 2 |
| <a id="bytes-later-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 30.7 kB | 29.5 kB | 32.1 kB | mean | 234 |
| <a id="bytes-offline-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 30.7 kB | 29.5 kB | 32.1 kB | mean | 234 |
| <a id="bytes-online-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.02 kB | 4.92 kB | 5.12 kB | mean | 234 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 4.15 MB | 4.15 MB | 4.15 MB | mean | 2 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.35 MB | 1.3 MB | 1.41 MB | mean | 234 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.34 MB | 1.28 MB | 1.4 MB | mean | 234 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 14.2 kB | 13.7 kB | 14.7 kB | mean | 234 |
| <a id="cpu-coordinator-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 10.1 ms | 9.87 ms | 10.3 ms | median | 234 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 127 µs | 126 µs | 128 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 4.17 ms | 4.14 ms | 4.21 ms | median | 2 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.69 ms | 3.65 ms | 3.73 ms | median | 234 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.41 ms | 6.22 ms | 6.61 ms | median | 234 |
| <a id="cpu-party-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 34 ms | 33.2 ms | 34.7 ms | median | 234 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 457 µs | 454 µs | 459 µs | median | 2 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 64 ms | 60.6 ms | 67.3 ms | median | 2 |
| <a id="cpu-party-mean-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 18.7 ms | 18.2 ms | 19.1 ms | median | 234 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 28 ms | 27.9 ms | 28.1 ms | median | 2 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 14.1 ms | 13.8 ms | 14.4 ms | median | 234 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 8 ms | 7.76 ms | 8.25 ms | median | 234 |
| <a id="cpu-party-offline-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 34 ms | 33.2 ms | 34.7 ms | median | 234 |
| <a id="cpu-party-online-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 8.1 ms | 7.85 ms | 8.35 ms | median | 234 |
| <a id="format-rate-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.971 | 0.957 | 0.984 | mean | 241 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 192 kB | 192 kB | 192 kB | mean | 2 |
| <a id="in-bytes-later-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 95.3 kB | 91.4 kB | 99.5 kB | mean | 234 |
| <a id="in-bytes-offline-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 95.3 kB | 91.4 kB | 99.5 kB | mean | 234 |
| <a id="in-bytes-online-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 836 B | 809 B | 867 B | mean | 234 |
| <a id="kits-used-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.48 | 2.33 | 2.64 | mean | 234 |
| <a id="lists-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>lists | 1.04 | 1.02 | 1.06 | mean | 234 |
| <a id="rounds-enrol-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-offline-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 12 |
| <a id="rounds-online-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.33 | 6.07 | 6.62 | mean | 234 |
| <a id="rounds-online-p90-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 10 | 5 | 19 | p90 | 234 |
| <a id="store-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store | 270 kB | 270 kB | 270 kB | mean | 2 |
| <a id="test-rate-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.577 | 0.56 | 0.593 | mean | 418 |
| <a id="verify-bytes-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall | 54.2 ms | 52.9 ms | 55.5 ms | median | 234 |
| <a id="wall-keygen-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 69.3 ms | 65.8 ms | 72.8 ms | median | 2 |
| <a id="wall-offline-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 39.6 ms | 38.7 ms | 40.4 ms | median | 234 |
| <a id="wall-online-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online | 14.6 ms | 14.1 ms | 15.1 ms | median | 234 |
| <a id="wall-online-p90-t17-n25-f16-helpers13-h4-width2-early0-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 22.9 ms | 11.9 ms | 48 ms | p90 | 234 |

<a id="t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 19, h = 6, width = 2, early = 0, length = 6, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run, role = helper

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 13.7 kB | 13.7 kB | 13.7 kB | mean | 105 |
| <a id="bytes-later-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 22.8 kB | 22.8 kB | 22.8 kB | mean | 63 |
| <a id="cpu-party-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 436 ms | 436 ms | 436 ms | median | 63 |
| <a id="in-bytes-later-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 88.5 kB | 88.5 kB | 88.5 kB | mean | 63 |
| <a id="store-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 968 kB | 968 kB | 968 kB | mean | 1 |

<a id="t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 19, h = 6, width = 2, early = 0, length = 6, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run, role = signer

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 5.27 kB | 5.27 kB | 5.27 kB | mean | 63 |
| <a id="cpu-party-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 8.99 ms | 8.99 ms | 8.99 ms | median | 63 |
| <a id="in-bytes-later-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 6.75 kB | 6.75 kB | 6.75 kB | mean | 63 |
| <a id="store-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 6.35 kB | 6.35 kB | 6.35 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 178 kB | 178 kB | 178 kB | mean | 1 |

<a id="t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 19, h = 6, width = 2, early = 0, length = 6, batch = 35, slots = 7, circuits = deep, streams = aes, keygen = run

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>accept | 0.618 | 0.618 | 0.618 | mean | 102 |
| <a id="attempts-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.62 | 1.62 | 1.62 | mean | 63 |
| <a id="attempts-used-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.62 | 1.62 | 1.62 | mean | 63 |
| <a id="bytes-enrol-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 1 |
| <a id="bytes-keygen-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 701 kB | 701 kB | 701 kB | mean | 1 |
| <a id="bytes-later-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 23.2 kB | 23.2 kB | 23.2 kB | mean | 63 |
| <a id="bytes-offline-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 23.2 kB | 23.2 kB | 23.2 kB | mean | 63 |
| <a id="bytes-online-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.26 kB | 5.26 kB | 5.26 kB | mean | 63 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 15.5 MB | 15.5 MB | 15.5 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.8 MB | 1.8 MB | 1.8 MB | mean | 63 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.78 MB | 1.78 MB | 1.78 MB | mean | 63 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 16.3 kB | 16.3 kB | 16.3 kB | mean | 63 |
| <a id="cpu-coordinator-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 11.1 ms | 11.1 ms | 11.1 ms | median | 63 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 191 µs | 191 µs | 191 µs | median | 1 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 16.9 ms | 16.9 ms | 16.9 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 4.85 ms | 4.85 ms | 4.85 ms | median | 63 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.23 ms | 6.23 ms | 6.23 ms | median | 63 |
| <a id="cpu-party-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 447 ms | 447 ms | 447 ms | median | 63 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 451 µs | 451 µs | 451 µs | median | 1 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 886 ms | 886 ms | 886 ms | median | 1 |
| <a id="cpu-party-mean-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 234 ms | 234 ms | 234 ms | median | 63 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 381 ms | 381 ms | 381 ms | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 230 ms | 230 ms | 230 ms | median | 63 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 8.81 ms | 8.81 ms | 8.81 ms | median | 63 |
| <a id="cpu-party-offline-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 447 ms | 447 ms | 447 ms | median | 63 |
| <a id="cpu-party-online-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 8.97 ms | 8.97 ms | 8.97 ms | median | 63 |
| <a id="format-rate-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.984 | 0.984 | 0.984 | mean | 64 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 721 kB | 721 kB | 721 kB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 88.5 kB | 88.5 kB | 88.5 kB | mean | 63 |
| <a id="in-bytes-offline-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 88.5 kB | 88.5 kB | 88.5 kB | mean | 63 |
| <a id="in-bytes-online-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 957 B | 957 B | 957 B | mean | 63 |
| <a id="kits-used-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.41 | 2.41 | 2.41 | mean | 63 |
| <a id="lists-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.02 | 1.02 | mean | 63 |
| <a id="rounds-enrol-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-keygen-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 1 |
| <a id="rounds-offline-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 3 |
| <a id="rounds-online-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.06 | 6.06 | 6.06 | mean | 63 |
| <a id="rounds-online-p90-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 9 | 5 | 13 | p90 | 63 |
| <a id="store-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>store | 968 kB | 968 kB | 968 kB | mean | 1 |
| <a id="test-rate-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.627 | 0.627 | 0.627 | mean | 102 |
| <a id="verify-bytes-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.8 µs | 99.7 µs | 100 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall | 471 ms | 471 ms | 471 ms | median | 63 |
| <a id="wall-keygen-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 906 ms | 906 ms | 906 ms | median | 1 |
| <a id="wall-offline-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 456 ms | 456 ms | 456 ms | median | 63 |
| <a id="wall-online-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-online | 15.3 ms | 15.3 ms | 15.3 ms | median | 63 |
| <a id="wall-online-p90-t17-n25-f16-helpers19-h6-width2-early0-length6-batch35-slots7-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 24.3 ms | 12.8 ms | 36.4 ms | p90 | 63 |

<a id="t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 13, h = 4, width = 0, early = 1, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 17.9 kB | 17.9 kB | 18 kB | mean | 420 |
| <a id="bytes-later-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 31.4 kB | 30.5 kB | 32.3 kB | mean | 240 |
| <a id="cpu-party-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 32.1 ms | 31.5 ms | 32.6 ms | median | 240 |
| <a id="in-bytes-later-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 93 kB | 90 kB | 96.2 kB | mean | 240 |
| <a id="store-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 270 kB | 270 kB | 270 kB | mean | 1 |

<a id="t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 13, h = 4, width = 0, early = 1, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 7.68 kB | 7.51 kB | 7.86 kB | mean | 240 |
| <a id="cpu-party-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 11.8 ms | 11.8 ms | 11.9 ms | median | 240 |
| <a id="in-bytes-later-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 6.56 kB | 6.39 kB | 6.75 kB | mean | 240 |
| <a id="store-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 6.16 kB | 6.16 kB | 6.16 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 159 kB | 157 kB | 161 kB | mean | 2 |

<a id="t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 13, h = 4, width = 0, early = 1, length = 6, batch = 35, slots = 5, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>accept | 0.571 | 0.558 | 0.585 | mean | 420 |
| <a id="attempts-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.75 | 1.71 | 1.79 | mean | 240 |
| <a id="attempts-used-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.75 | 1.71 | 1.79 | mean | 240 |
| <a id="bytes-enrol-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 157 kB | 157 kB | 157 kB | mean | 2 |
| <a id="bytes-later-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 31.4 kB | 30.5 kB | 32.4 kB | mean | 240 |
| <a id="bytes-offline-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 31.4 kB | 30.5 kB | 32.4 kB | mean | 240 |
| <a id="bytes-online-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 7.67 kB | 7.5 kB | 7.85 kB | mean | 240 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 4.15 MB | 4.15 MB | 4.15 MB | mean | 2 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.32 MB | 1.28 MB | 1.36 MB | mean | 240 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.31 MB | 1.26 MB | 1.35 MB | mean | 240 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 14.6 kB | 14.4 kB | 14.7 kB | mean | 240 |
| <a id="cpu-coordinator-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 13.3 ms | 13.2 ms | 13.4 ms | median | 240 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 126 µs | 124 µs | 127 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 4.22 ms | 4.16 ms | 4.27 ms | median | 2 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.68 ms | 3.6 ms | 3.76 ms | median | 240 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 9.58 ms | 9.56 ms | 9.61 ms | median | 240 |
| <a id="cpu-party-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 33.3 ms | 32.7 ms | 33.8 ms | median | 240 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 453 µs | 451 µs | 456 µs | median | 2 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 56.7 ms | 56.5 ms | 56.9 ms | median | 2 |
| <a id="cpu-party-mean-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 20.5 ms | 20.3 ms | 20.8 ms | median | 240 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 27.8 ms | 27.8 ms | 27.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 13.9 ms | 13.7 ms | 14.1 ms | median | 240 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 11.7 ms | 11.7 ms | 11.7 ms | median | 240 |
| <a id="cpu-party-offline-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 33.3 ms | 32.7 ms | 33.8 ms | median | 240 |
| <a id="cpu-party-online-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 11.8 ms | 11.8 ms | 11.8 ms | median | 240 |
| <a id="format-rate-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.968 | 0.961 | 0.975 | mean | 248 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 192 kB | 192 kB | 192 kB | mean | 2 |
| <a id="in-bytes-later-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 93 kB | 90 kB | 96.2 kB | mean | 240 |
| <a id="in-bytes-offline-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 93 kB | 90 kB | 96.2 kB | mean | 240 |
| <a id="in-bytes-online-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 858 B | 849 B | 867 B | mean | 240 |
| <a id="kits-used-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>kits-used | 3.79 | 3.77 | 3.81 | mean | 240 |
| <a id="lists-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.03 | 1.04 | mean | 240 |
| <a id="rounds-enrol-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-offline-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 12 |
| <a id="rounds-online-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 4.85 | 4.83 | 4.87 | mean | 240 |
| <a id="rounds-online-p90-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 6 | 4 | 12 | p90 | 240 |
| <a id="store-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>store | 270 kB | 270 kB | 270 kB | mean | 2 |
| <a id="test-rate-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.59 | 0.572 | 0.608 | mean | 420 |
| <a id="verify-bytes-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall | 60.4 ms | 59.7 ms | 61.1 ms | median | 240 |
| <a id="wall-keygen-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 62.2 ms | 62 ms | 62.4 ms | median | 2 |
| <a id="wall-offline-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 38.9 ms | 38.2 ms | 39.6 ms | median | 240 |
| <a id="wall-online-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online | 21.5 ms | 21.5 ms | 21.5 ms | median | 240 |
| <a id="wall-online-p90-t17-n25-f16-helpers13-h4-width0-early1-length6-batch35-slots5-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 28.8 ms | 17.1 ms | 58 ms | p90 | 240 |

<a id="t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 3, h = 1, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 72.8 kB | 72.7 kB | 72.9 kB | mean | 288 |
| <a id="bytes-later-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 128 kB | 126 kB | 129 kB | mean | 164 |
| <a id="cpu-party-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 55.2 ms | 54.9 ms | 55.5 ms | median | 164 |
| <a id="in-bytes-later-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 95.7 kB | 94.5 kB | 96.8 kB | mean | 164 |
| <a id="store-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 26.4 kB | 26.4 kB | 26.4 kB | mean | 1 |

<a id="t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 3, h = 1, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 4.3 kB | 4.25 kB | 4.35 kB | mean | 164 |
| <a id="cpu-party-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 6.68 ms | 6.67 ms | 6.69 ms | median | 164 |
| <a id="in-bytes-later-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 5.7 kB | 5.63 kB | 5.77 kB | mean | 164 |
| <a id="store-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.83 kB | 5.83 kB | 5.83 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 150 kB | 149 kB | 151 kB | mean | 2 |

<a id="t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 3, h = 1, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.569 | 0.559 | 0.58 | mean | 288 |
| <a id="attempts-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.76 | 1.72 | 1.79 | mean | 164 |
| <a id="attempts-used-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.76 | 1.72 | 1.79 | mean | 164 |
| <a id="bytes-enrol-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 138 kB | 138 kB | 138 kB | mean | 2 |
| <a id="bytes-later-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 128 kB | 126 kB | 129 kB | mean | 164 |
| <a id="bytes-offline-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 128 kB | 126 kB | 129 kB | mean | 164 |
| <a id="bytes-online-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.3 kB | 4.25 kB | 4.35 kB | mean | 164 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.68 MB | 1.68 MB | 1.68 MB | mean | 2 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 384 kB | 379 kB | 389 kB | mean | 164 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 374 kB | 370 kB | 379 kB | mean | 164 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 9.42 kB | 9.3 kB | 9.55 kB | mean | 164 |
| <a id="cpu-coordinator-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 7.3 ms | 7.3 ms | 7.3 ms | median | 164 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 48.1 µs | 46.9 µs | 49.3 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.12 ms | 2.11 ms | 2.12 ms | median | 2 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.07 ms | 1.07 ms | 1.08 ms | median | 164 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.23 ms | 6.22 ms | 6.23 ms | median | 164 |
| <a id="cpu-party-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 55.5 ms | 55.2 ms | 55.8 ms | median | 164 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 453 µs | 452 µs | 455 µs | median | 2 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 26.2 ms | 26.2 ms | 26.3 ms | median | 2 |
| <a id="cpu-party-mean-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 13.9 ms | 13.9 ms | 13.9 ms | median | 164 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 11.5 ms | 11.5 ms | 11.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 8.3 ms | 8.26 ms | 8.34 ms | median | 164 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 6.58 ms | 6.57 ms | 6.58 ms | median | 164 |
| <a id="cpu-party-offline-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 55.5 ms | 55.2 ms | 55.8 ms | median | 164 |
| <a id="cpu-party-online-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 6.65 ms | 6.65 ms | 6.66 ms | median | 164 |
| <a id="format-rate-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.988 | 0.976 | 1 | mean | 166 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 146 kB | 146 kB | 146 kB | mean | 2 |
| <a id="in-bytes-later-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 95.7 kB | 94.5 kB | 96.8 kB | mean | 164 |
| <a id="in-bytes-offline-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 95.7 kB | 94.5 kB | 96.8 kB | mean | 164 |
| <a id="in-bytes-online-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 554 B | 547 B | 562 B | mean | 164 |
| <a id="kits-used-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.4 | 2.4 | 2.41 | mean | 164 |
| <a id="lists-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.01 | 1 | 1.02 | mean | 164 |
| <a id="rounds-enrol-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 32 | 32 | 32 | mean | 2 |
| <a id="rounds-offline-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.18 | 6.13 | 6.23 | mean | 164 |
| <a id="rounds-online-p90-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 9 | 5 | 18 | p90 | 164 |
| <a id="store-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 156 kB | 155 kB | 157 kB | mean | 2 |
| <a id="test-rate-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.576 | 0.572 | 0.58 | mean | 288 |
| <a id="verify-bytes-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 70.2 ms | 69.9 ms | 70.4 ms | median | 164 |
| <a id="wall-keygen-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 28.9 ms | 28.9 ms | 28.9 ms | median | 2 |
| <a id="wall-offline-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 57.3 ms | 57 ms | 57.5 ms | median | 164 |
| <a id="wall-online-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 12.9 ms | 12.9 ms | 12.9 ms | median | 164 |
| <a id="wall-online-p90-t17-n25-f16-helpers3-h1-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 21 ms | 10.9 ms | 41.8 ms | p90 | 164 |

<a id="t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 4, h = 1, width = 2, early = 0, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 37.1 kB | 37 kB | 37.1 kB | mean | 432 |
| <a id="bytes-later-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 63.5 kB | 62.1 kB | 65 kB | mean | 252 |
| <a id="cpu-party-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 8 ms | 7.93 ms | 8.08 ms | median | 252 |
| <a id="in-bytes-later-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 90.9 kB | 88.7 kB | 93.1 kB | mean | 252 |
| <a id="store-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 59.1 kB | 59.1 kB | 59.1 kB | mean | 1 |

<a id="t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 4, h = 1, width = 2, early = 0, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 4.29 kB | 4.23 kB | 4.35 kB | mean | 252 |
| <a id="cpu-party-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 6.77 ms | 6.68 ms | 6.86 ms | median | 252 |
| <a id="in-bytes-later-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 5.58 kB | 5.44 kB | 5.71 kB | mean | 252 |
| <a id="store-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.87 kB | 5.87 kB | 5.87 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 150 kB | 147 kB | 153 kB | mean | 2 |

<a id="t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 4, h = 1, width = 2, early = 0, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>accept | 0.593 | 0.569 | 0.617 | mean | 425 |
| <a id="attempts-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.69 | 1.62 | 1.76 | mean | 252 |
| <a id="attempts-used-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.69 | 1.62 | 1.76 | mean | 252 |
| <a id="bytes-enrol-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 118 kB | 118 kB | 118 kB | mean | 2 |
| <a id="bytes-later-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 63.5 kB | 62.1 kB | 65.1 kB | mean | 252 |
| <a id="bytes-offline-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 63.5 kB | 62.1 kB | 65.1 kB | mean | 252 |
| <a id="bytes-online-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.28 kB | 4.22 kB | 4.35 kB | mean | 252 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.87 MB | 1.87 MB | 1.87 MB | mean | 2 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 458 kB | 448 kB | 469 kB | mean | 252 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 449 kB | 439 kB | 460 kB | mean | 252 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 9.28 kB | 9.01 kB | 9.55 kB | mean | 252 |
| <a id="cpu-coordinator-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 7.66 ms | 7.56 ms | 7.75 ms | median | 252 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 45.4 µs | 45 µs | 45.8 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.09 ms | 2.08 ms | 2.1 ms | median | 2 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.37 ms | 1.36 ms | 1.39 ms | median | 252 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.28 ms | 6.21 ms | 6.36 ms | median | 252 |
| <a id="cpu-party-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 8.06 ms | 8.02 ms | 8.11 ms | median | 252 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 461 µs | 459 µs | 464 µs | median | 2 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 20.4 ms | 20.4 ms | 20.5 ms | median | 2 |
| <a id="cpu-party-mean-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 6.94 ms | 6.86 ms | 7.02 ms | median | 252 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 11.5 ms | 11.5 ms | 11.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 1.54 ms | 1.53 ms | 1.56 ms | median | 252 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 6.67 ms | 6.58 ms | 6.75 ms | median | 252 |
| <a id="cpu-party-offline-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 8.06 ms | 8.02 ms | 8.11 ms | median | 252 |
| <a id="cpu-party-online-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 6.74 ms | 6.65 ms | 6.83 ms | median | 252 |
| <a id="format-rate-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.988 | 0.976 | 1 | mean | 255 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 147 kB | 147 kB | 147 kB | mean | 2 |
| <a id="in-bytes-later-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 90.9 kB | 88.7 kB | 93.1 kB | mean | 252 |
| <a id="in-bytes-offline-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 90.9 kB | 88.7 kB | 93.1 kB | mean | 252 |
| <a id="in-bytes-online-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 546 B | 530 B | 562 B | mean | 252 |
| <a id="kits-used-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.42 | 2.36 | 2.49 | mean | 252 |
| <a id="lists-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1 | 1.04 | mean | 252 |
| <a id="rounds-enrol-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-offline-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 12 |
| <a id="rounds-online-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.14 | 5.98 | 6.31 | mean | 252 |
| <a id="rounds-online-p90-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 9 | 5 | 19 | p90 | 252 |
| <a id="store-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>store | 156 kB | 153 kB | 159 kB | mean | 2 |
| <a id="test-rate-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.6 | 0.583 | 0.617 | mean | 425 |
| <a id="verify-bytes-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall | 22.7 ms | 22.5 ms | 22.9 ms | median | 252 |
| <a id="wall-keygen-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 22.9 ms | 22.9 ms | 22.9 ms | median | 2 |
| <a id="wall-offline-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 9.59 ms | 9.52 ms | 9.65 ms | median | 252 |
| <a id="wall-online-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online | 13.1 ms | 12.9 ms | 13.3 ms | median | 252 |
| <a id="wall-online-p90-t17-n25-f16-helpers4-h1-width2-early0-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 21.1 ms | 10.9 ms | 41.8 ms | p90 | 252 |

<a id="t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 5, h = 2, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = helper

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 72.9 kB | 72.8 kB | 73 kB | mean | 216 |
| <a id="bytes-later-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 128 kB | 127 kB | 129 kB | mean | 123 |
| <a id="cpu-party-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 65.4 ms | 64.7 ms | 66.2 ms | median | 123 |
| <a id="in-bytes-later-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 95.7 kB | 94.9 kB | 96.4 kB | mean | 123 |
| <a id="store-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 42.2 kB | 42.2 kB | 42.2 kB | mean | 1 |

<a id="t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 5, h = 2, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = signer

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 4.5 kB | 4.49 kB | 4.51 kB | mean | 123 |
| <a id="cpu-party-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 6.94 ms | 6.9 ms | 6.98 ms | median | 123 |
| <a id="in-bytes-later-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 5.96 kB | 5.93 kB | 5.99 kB | mean | 123 |
| <a id="store-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.9 kB | 5.9 kB | 5.9 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 146 kB | 145 kB | 147 kB | mean | 2 |

<a id="t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 5, h = 2, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.594 | 0.585 | 0.604 | mean | 207 |
| <a id="attempts-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.68 | 1.66 | 1.71 | mean | 123 |
| <a id="attempts-used-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.68 | 1.66 | 1.71 | mean | 123 |
| <a id="bytes-enrol-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 143 kB | 143 kB | 143 kB | mean | 2 |
| <a id="bytes-later-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 128 kB | 127 kB | 129 kB | mean | 123 |
| <a id="bytes-offline-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 128 kB | 127 kB | 129 kB | mean | 123 |
| <a id="bytes-online-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.5 kB | 4.49 kB | 4.51 kB | mean | 123 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 2.09 MB | 2.09 MB | 2.09 MB | mean | 2 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 580 kB | 575 kB | 584 kB | mean | 123 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 569 kB | 564 kB | 574 kB | mean | 123 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 10.7 kB | 10.6 kB | 10.8 kB | mean | 123 |
| <a id="cpu-coordinator-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 7.62 ms | 7.61 ms | 7.62 ms | median | 123 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 84.2 µs | 77.3 µs | 91.1 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.7 ms | 2.59 ms | 2.81 ms | median | 2 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.44 ms | 1.4 ms | 1.48 ms | median | 123 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.17 ms | 6.14 ms | 6.21 ms | median | 123 |
| <a id="cpu-party-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 66.3 ms | 65.5 ms | 67.2 ms | median | 123 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 456 µs | 455 µs | 458 µs | median | 2 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 28.5 ms | 28 ms | 29 ms | median | 2 |
| <a id="cpu-party-mean-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 20.2 ms | 20 ms | 20.3 ms | median | 123 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 13.5 ms | 13.4 ms | 13.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 14.9 ms | 14.7 ms | 15.1 ms | median | 123 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 6.85 ms | 6.8 ms | 6.89 ms | median | 123 |
| <a id="cpu-party-offline-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 66.3 ms | 65.5 ms | 67.2 ms | median | 123 |
| <a id="cpu-party-online-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 6.91 ms | 6.87 ms | 6.96 ms | median | 123 |
| <a id="format-rate-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.984 | 0.984 | 0.984 | mean | 125 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 153 kB | 153 kB | 153 kB | mean | 2 |
| <a id="in-bytes-later-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 95.7 kB | 94.9 kB | 96.4 kB | mean | 123 |
| <a id="in-bytes-offline-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 95.7 kB | 94.9 kB | 96.4 kB | mean | 123 |
| <a id="in-bytes-online-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 630 B | 625 B | 636 B | mean | 123 |
| <a id="kits-used-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.39 | 2.36 | 2.42 | mean | 123 |
| <a id="lists-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.02 | 1.02 | 1.02 | mean | 123 |
| <a id="rounds-enrol-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 32 | 32 | 32 | mean | 2 |
| <a id="rounds-offline-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 6 |
| <a id="rounds-online-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.11 | 6.05 | 6.16 | mean | 123 |
| <a id="rounds-online-p90-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 9 | 5 | 14 | p90 | 123 |
| <a id="store-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 152 kB | 151 kB | 153 kB | mean | 2 |
| <a id="test-rate-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.604 | 0.594 | 0.614 | mean | 207 |
| <a id="verify-bytes-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 100 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 82.5 ms | 81.5 ms | 83.6 ms | median | 123 |
| <a id="wall-keygen-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 33.7 ms | 33.4 ms | 34 ms | median | 2 |
| <a id="wall-offline-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 69.3 ms | 68.2 ms | 70.5 ms | median | 123 |
| <a id="wall-online-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 13.2 ms | 13.1 ms | 13.2 ms | median | 123 |
| <a id="wall-online-p90-t17-n25-f16-helpers5-h2-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 21.4 ms | 11.1 ms | 31.7 ms | p90 | 123 |

<a id="t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 7, h = 2, width = 2, early = 0, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 25.4 kB | 25.3 kB | 25.6 kB | mean | 432 |
| <a id="bytes-later-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 45.4 kB | 41.8 kB | 49.6 kB | mean | 242 |
| <a id="cpu-party-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 8.92 ms | 8.51 ms | 9.32 ms | median | 242 |
| <a id="in-bytes-later-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 94.6 kB | 86.8 kB | 104 kB | mean | 242 |
| <a id="store-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 83.9 kB | 83.9 kB | 83.9 kB | mean | 1 |

<a id="t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 7, h = 2, width = 2, early = 0, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 4.55 kB | 4.52 kB | 4.59 kB | mean | 242 |
| <a id="cpu-party-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 7.26 ms | 7.17 ms | 7.35 ms | median | 242 |
| <a id="in-bytes-later-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 6.08 kB | 5.62 kB | 6.62 kB | mean | 242 |
| <a id="store-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.96 kB | 5.96 kB | 5.96 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 157 kB | 152 kB | 162 kB | mean | 2 |

<a id="t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 7, h = 2, width = 2, early = 0, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>accept | 0.565 | 0.524 | 0.606 | mean | 428 |
| <a id="attempts-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.77 | 1.65 | 1.91 | mean | 242 |
| <a id="attempts-used-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.77 | 1.65 | 1.91 | mean | 242 |
| <a id="bytes-enrol-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 124 kB | 124 kB | 124 kB | mean | 2 |
| <a id="bytes-later-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 45.4 kB | 41.8 kB | 49.6 kB | mean | 242 |
| <a id="bytes-offline-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 45.4 kB | 41.8 kB | 49.6 kB | mean | 242 |
| <a id="bytes-online-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.55 kB | 4.52 kB | 4.59 kB | mean | 242 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 2.51 MB | 2.51 MB | 2.51 MB | mean | 2 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 766 kB | 703 kB | 841 kB | mean | 242 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 755 kB | 692 kB | 830 kB | mean | 242 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 11.1 kB | 10.7 kB | 11.5 kB | mean | 242 |
| <a id="cpu-coordinator-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 8.32 ms | 8.15 ms | 8.49 ms | median | 242 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 69.5 µs | 69.5 µs | 69.5 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.56 ms | 2.53 ms | 2.58 ms | median | 2 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.89 ms | 1.8 ms | 1.97 ms | median | 242 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.43 ms | 6.35 ms | 6.51 ms | median | 242 |
| <a id="cpu-party-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 9.06 ms | 8.64 ms | 9.48 ms | median | 242 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 454 µs | 453 µs | 454 µs | median | 2 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 23.9 ms | 23.9 ms | 23.9 ms | median | 2 |
| <a id="cpu-party-mean-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 7.69 ms | 7.51 ms | 7.87 ms | median | 242 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 13.8 ms | 13.8 ms | 13.8 ms | median | 2 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 2.62 ms | 2.5 ms | 2.74 ms | median | 242 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 7.16 ms | 7.08 ms | 7.25 ms | median | 242 |
| <a id="cpu-party-offline-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 9.06 ms | 8.64 ms | 9.48 ms | median | 242 |
| <a id="cpu-party-online-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 7.23 ms | 7.14 ms | 7.32 ms | median | 242 |
| <a id="format-rate-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.98 | 0.978 | 0.982 | mean | 247 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 158 kB | 158 kB | 158 kB | mean | 2 |
| <a id="in-bytes-later-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 94.6 kB | 86.8 kB | 104 kB | mean | 242 |
| <a id="in-bytes-offline-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 94.6 kB | 86.8 kB | 104 kB | mean | 242 |
| <a id="in-bytes-online-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 651 B | 630 B | 677 B | mean | 242 |
| <a id="kits-used-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.5 | 2.44 | 2.56 | mean | 242 |
| <a id="lists-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.02 | 1.04 | mean | 242 |
| <a id="rounds-enrol-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-offline-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 12 |
| <a id="rounds-online-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.31 | 6.15 | 6.51 | mean | 242 |
| <a id="rounds-online-p90-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 9 | 5 | 24 | p90 | 242 |
| <a id="store-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store | 163 kB | 158 kB | 168 kB | mean | 2 |
| <a id="test-rate-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.577 | 0.533 | 0.619 | mean | 428 |
| <a id="verify-bytes-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall | 25 ms | 24.3 ms | 25.7 ms | median | 242 |
| <a id="wall-keygen-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 27.1 ms | 27 ms | 27.2 ms | median | 2 |
| <a id="wall-offline-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 11.2 ms | 10.7 ms | 11.8 ms | median | 242 |
| <a id="wall-online-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online | 13.7 ms | 13.5 ms | 13.9 ms | median | 242 |
| <a id="wall-online-p90-t17-n25-f16-helpers7-h2-width2-early0-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 21.4 ms | 11.1 ms | 53.1 ms | p90 | 242 |

<a id="t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 10, h = 3, width = 2, early = 0, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, role = helper

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 20.3 kB | 20.2 kB | 20.4 kB | mean | 2592 |
| <a id="bytes-later-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 36.5 kB | 33.6 kB | 41.1 kB | mean | 1438 |
| <a id="cpu-party-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 12 ms | 11.7 ms | 12.6 ms | median | 1438 |
| <a id="in-bytes-later-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 95.6 kB | 87.4 kB | 108 kB | mean | 1438 |
| <a id="store-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 111 kB | 111 kB | 111 kB | mean | 1 |

<a id="t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 10, h = 3, width = 2, early = 0, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, role = signer

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 4.89 kB | 4.76 kB | 5.08 kB | mean | 1438 |
| <a id="cpu-party-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 7.7 ms | 7.58 ms | 7.98 ms | median | 1438 |
| <a id="in-bytes-later-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 6.43 kB | 5.94 kB | 7.21 kB | mean | 1438 |
| <a id="store-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 6.06 kB | 6.06 kB | 6.06 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 157 kB | 150 kB | 165 kB | mean | 12 |

<a id="t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 10, h = 3, width = 2, early = 0, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>accept | 0.555 | 0.493 | 0.607 | mean | 2593 |
| <a id="attempts-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.8 | 1.65 | 2.03 | mean | 1438 |
| <a id="attempts-used-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.8 | 1.65 | 2.03 | mean | 1438 |
| <a id="bytes-enrol-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 12 |
| <a id="bytes-keygen-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 140 kB | 135 kB | 195 kB | mean | 12 |
| <a id="bytes-later-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 36.6 kB | 33.7 kB | 41.2 kB | mean | 1438 |
| <a id="bytes-offline-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 36.6 kB | 33.7 kB | 41.2 kB | mean | 1438 |
| <a id="bytes-online-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 4.89 kB | 4.75 kB | 5.07 kB | mean | 1438 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 3.31 MB | 3.23 MB | 4.15 MB | mean | 12 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.07 MB | 975 kB | 1.2 MB | mean | 1438 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.05 MB | 963 kB | 1.19 MB | mean | 1438 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 12.9 kB | 12.2 kB | 13.9 kB | mean | 1438 |
| <a id="cpu-coordinator-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 8.86 ms | 8.63 ms | 9.16 ms | median | 1438 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 94.1 µs | 93 µs | 95.3 µs | median | 12 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 3.38 ms | 3.36 ms | 3.43 ms | median | 12 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.39 ms | 2.34 ms | 2.49 ms | median | 1438 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.47 ms | 6.33 ms | 6.69 ms | median | 1438 |
| <a id="cpu-party-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 12.4 ms | 12 ms | 12.9 ms | median | 1438 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 454 µs | 451 µs | 456 µs | median | 12 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 30.3 ms | 30.1 ms | 30.5 ms | median | 12 |
| <a id="cpu-party-mean-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 9.23 ms | 9.02 ms | 9.57 ms | median | 1438 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 17.2 ms | 17.1 ms | 17.2 ms | median | 12 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 4.47 ms | 4.36 ms | 4.69 ms | median | 1438 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 7.57 ms | 7.45 ms | 7.85 ms | median | 1438 |
| <a id="cpu-party-offline-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 12.4 ms | 12 ms | 12.9 ms | median | 1438 |
| <a id="cpu-party-online-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 7.67 ms | 7.56 ms | 7.95 ms | median | 1438 |
| <a id="format-rate-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.952 | 0.926 | 0.976 | mean | 1510 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 178 kB | 170 kB | 261 kB | mean | 12 |
| <a id="in-bytes-later-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 95.6 kB | 87.4 kB | 108 kB | mean | 1438 |
| <a id="in-bytes-offline-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 95.6 kB | 87.4 kB | 108 kB | mean | 1438 |
| <a id="in-bytes-online-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 757 B | 717 B | 816 B | mean | 1438 |
| <a id="kits-used-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.53 | 2.34 | 2.72 | mean | 1438 |
| <a id="lists-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>lists | 1.06 | 1.02 | 1.09 | mean | 1438 |
| <a id="rounds-enrol-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 12 |
| <a id="rounds-keygen-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 27.3 | 26 | 42 | mean | 12 |
| <a id="rounds-offline-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 72 |
| <a id="rounds-online-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.44 | 6.09 | 6.9 | mean | 1438 |
| <a id="rounds-online-p90-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 10 | 5 | 22 | p90 | 1438 |
| <a id="store-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>store | 163 kB | 156 kB | 171 kB | mean | 12 |
| <a id="test-rate-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.582 | 0.526 | 0.636 | mean | 2593 |
| <a id="verify-bytes-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-time | 100 µs | 99.7 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall | 30 ms | 29.3 ms | 31.2 ms | median | 1438 |
| <a id="wall-keygen-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 34.6 ms | 34.2 ms | 35 ms | median | 12 |
| <a id="wall-offline-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 15.8 ms | 15.4 ms | 16.5 ms | median | 1438 |
| <a id="wall-online-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online | 14.2 ms | 13.9 ms | 14.7 ms | median | 1438 |
| <a id="wall-online-p90-t17-n25-f16-helpers10-h3-width2-early0-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 22 ms | 11.4 ms | 53.6 ms | p90 | 1438 |

<a id="t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 13, h = 6, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = helper

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 74.4 kB | 74.2 kB | 74.5 kB | mean | 216 |
| <a id="bytes-later-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 147 kB | 134 kB | 164 kB | mean | 109 |
| <a id="cpu-party-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 105 ms | 99.8 ms | 110 ms | median | 109 |
| <a id="in-bytes-later-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 108 kB | 98.1 kB | 120 kB | mean | 109 |
| <a id="store-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 72.1 kB | 72.1 kB | 72.1 kB | mean | 1 |

<a id="t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 13, h = 6, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = signer

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 5.6 kB | 5.51 kB | 5.72 kB | mean | 109 |
| <a id="cpu-party-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 9.5 ms | 9.26 ms | 9.74 ms | median | 109 |
| <a id="in-bytes-later-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 7.92 kB | 7.27 kB | 8.73 kB | mean | 109 |
| <a id="store-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 6.16 kB | 6.16 kB | 6.16 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 167 kB | 164 kB | 170 kB | mean | 2 |

<a id="t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 13, h = 6, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.5 | 0.458 | 0.541 | mean | 218 |
| <a id="attempts-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 2 | 1.85 | 2.18 | mean | 109 |
| <a id="attempts-used-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 2 | 1.85 | 2.18 | mean | 109 |
| <a id="bytes-enrol-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 189 kB | 189 kB | 189 kB | mean | 2 |
| <a id="bytes-later-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 147 kB | 134 kB | 164 kB | mean | 109 |
| <a id="bytes-offline-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 147 kB | 134 kB | 164 kB | mean | 109 |
| <a id="bytes-online-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.6 kB | 5.5 kB | 5.71 kB | mean | 109 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 4.27 MB | 4.27 MB | 4.27 MB | mean | 2 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.54 MB | 1.4 MB | 1.71 MB | mean | 109 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.52 MB | 1.38 MB | 1.69 MB | mean | 109 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 18.5 kB | 17.7 kB | 19.5 kB | mean | 109 |
| <a id="cpu-coordinator-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 10.6 ms | 10.4 ms | 10.8 ms | median | 109 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 178 µs | 176 µs | 181 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 5.28 ms | 5.11 ms | 5.44 ms | median | 2 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 3.55 ms | 3.51 ms | 3.58 ms | median | 109 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 7.04 ms | 6.88 ms | 7.2 ms | median | 109 |
| <a id="cpu-party-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 106 ms | 101 ms | 111 ms | median | 109 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 461 µs | 457 µs | 466 µs | median | 2 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 68.3 ms | 67.8 ms | 68.7 ms | median | 2 |
| <a id="cpu-party-mean-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 50.7 ms | 48.4 ms | 53 ms | median | 109 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 31.8 ms | 31.7 ms | 31.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 45.5 ms | 43.3 ms | 47.7 ms | median | 109 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 9.15 ms | 8.95 ms | 9.35 ms | median | 109 |
| <a id="cpu-party-offline-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 106 ms | 101 ms | 111 ms | median | 109 |
| <a id="cpu-party-online-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 9.47 ms | 9.22 ms | 9.71 ms | median | 109 |
| <a id="format-rate-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.973 | 0.968 | 0.98 | mean | 112 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 201 kB | 201 kB | 201 kB | mean | 2 |
| <a id="in-bytes-later-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 108 kB | 98.1 kB | 120 kB | mean | 109 |
| <a id="in-bytes-offline-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 108 kB | 98.1 kB | 120 kB | mean | 109 |
| <a id="in-bytes-online-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 1.09 kB | 1.04 kB | 1.15 kB | mean | 109 |
| <a id="kits-used-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.68 | 2.57 | 2.82 | mean | 109 |
| <a id="lists-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.05 | 1.03 | 1.06 | mean | 109 |
| <a id="rounds-enrol-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 32 | 32 | 32 | mean | 2 |
| <a id="rounds-offline-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 6 |
| <a id="rounds-online-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.75 | 6.48 | 7.08 | mean | 109 |
| <a id="rounds-online-p90-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 10 | 6 | 18 | p90 | 109 |
| <a id="store-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 173 kB | 171 kB | 176 kB | mean | 2 |
| <a id="test-rate-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.514 | 0.467 | 0.559 | mean | 218 |
| <a id="verify-bytes-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 102 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 129 ms | 124 ms | 135 ms | median | 109 |
| <a id="wall-keygen-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 75.4 ms | 75 ms | 75.7 ms | median | 2 |
| <a id="wall-offline-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 112 ms | 107 ms | 118 ms | median | 109 |
| <a id="wall-online-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 16.8 ms | 16.5 ms | 17.1 ms | median | 109 |
| <a id="wall-online-p90-t17-n25-f16-helpers13-h6-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 24 ms | 12.5 ms | 47.1 ms | p90 | 109 |

<a id="t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 17, h = 8, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = helper

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 74.9 kB | 74.9 kB | 74.9 kB | mean | 108 |
| <a id="bytes-later-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 140 kB | 140 kB | 140 kB | mean | 58 |
| <a id="cpu-party-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 548 ms | 548 ms | 548 ms | median | 58 |
| <a id="in-bytes-later-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 101 kB | 101 kB | 101 kB | mean | 58 |
| <a id="store-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 486 kB | 486 kB | 486 kB | mean | 1 |

<a id="t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 17, h = 8, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = signer

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 5.82 kB | 5.82 kB | 5.82 kB | mean | 58 |
| <a id="cpu-party-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 9.41 ms | 9.41 ms | 9.41 ms | median | 58 |
| <a id="in-bytes-later-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 7.99 kB | 7.99 kB | 7.99 kB | mean | 58 |
| <a id="store-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 6.28 kB | 6.28 kB | 6.28 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 178 kB | 178 kB | 178 kB | mean | 1 |

<a id="t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 17, h = 8, width = 2, early = 0, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.537 | 0.537 | 0.537 | mean | 108 |
| <a id="attempts-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.86 | 1.86 | 1.86 | mean | 58 |
| <a id="attempts-used-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.86 | 1.86 | 1.86 | mean | 58 |
| <a id="bytes-enrol-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 1 |
| <a id="bytes-keygen-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 502 kB | 502 kB | 502 kB | mean | 1 |
| <a id="bytes-later-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 140 kB | 140 kB | 140 kB | mean | 58 |
| <a id="bytes-offline-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 140 kB | 140 kB | 140 kB | mean | 58 |
| <a id="bytes-online-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.82 kB | 5.82 kB | 5.82 kB | mean | 58 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 10.6 MB | 10.6 MB | 10.6 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.86 MB | 1.86 MB | 1.86 MB | mean | 58 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.84 MB | 1.84 MB | 1.84 MB | mean | 58 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 20.6 kB | 20.6 kB | 20.6 kB | mean | 58 |
| <a id="cpu-coordinator-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 11.4 ms | 11.4 ms | 11.4 ms | median | 58 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 224 µs | 224 µs | 224 µs | median | 1 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 13.7 ms | 13.7 ms | 13.7 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 4.79 ms | 4.79 ms | 4.79 ms | median | 58 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.59 ms | 6.59 ms | 6.59 ms | median | 58 |
| <a id="cpu-party-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 560 ms | 560 ms | 560 ms | median | 58 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 461 µs | 461 µs | 461 µs | median | 1 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 478 ms | 478 ms | 478 ms | median | 1 |
| <a id="cpu-party-mean-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 278 ms | 278 ms | 278 ms | median | 58 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 200 ms | 200 ms | 200 ms | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 274 ms | 274 ms | 274 ms | median | 58 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 9.28 ms | 9.28 ms | 9.28 ms | median | 58 |
| <a id="cpu-party-offline-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 560 ms | 560 ms | 560 ms | median | 58 |
| <a id="cpu-party-online-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 9.37 ms | 9.37 ms | 9.37 ms | median | 58 |
| <a id="format-rate-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 1 | 1 | 1 | mean | 58 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 514 kB | 514 kB | 514 kB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 101 kB | 101 kB | 101 kB | mean | 58 |
| <a id="in-bytes-offline-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 101 kB | 101 kB | 101 kB | mean | 58 |
| <a id="in-bytes-online-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 1.21 kB | 1.21 kB | 1.21 kB | mean | 58 |
| <a id="kits-used-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.52 | 2.52 | 2.52 | mean | 58 |
| <a id="lists-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1 | 1 | 1 | mean | 58 |
| <a id="rounds-enrol-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-keygen-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 32 | 32 | 32 | mean | 1 |
| <a id="rounds-offline-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 3 |
| <a id="rounds-online-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.38 | 6.38 | 6.38 | mean | 58 |
| <a id="rounds-online-p90-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 10 | 5 | 14 | p90 | 58 |
| <a id="store-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 486 kB | 486 kB | 486 kB | mean | 1 |
| <a id="test-rate-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.537 | 0.537 | 0.537 | mean | 108 |
| <a id="verify-bytes-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.7 µs | 99.6 µs | 99.9 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 593 ms | 593 ms | 593 ms | median | 58 |
| <a id="wall-keygen-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 497 ms | 497 ms | 497 ms | median | 1 |
| <a id="wall-offline-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 577 ms | 577 ms | 577 ms | median | 58 |
| <a id="wall-online-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 16.2 ms | 16.2 ms | 16.2 ms | median | 58 |
| <a id="wall-online-p90-t17-n25-f16-helpers17-h8-width2-early0-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 24.7 ms | 13 ms | 37 ms | p90 | 58 |

<a id="t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 25, h = 8, width = 2, early = 0, length = 6, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run, role = helper

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 11.6 kB | 11.6 kB | 11.6 kB | mean | 36 |
| <a id="bytes-later-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 19 kB | 19 kB | 19 kB | mean | 22 |
| <a id="cpu-party-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 16.6 s | 16.6 s | 16.6 s | median | 22 |
| <a id="in-bytes-later-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 86.9 kB | 86.9 kB | 86.9 kB | mean | 22 |
| <a id="store-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |

<a id="t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 25, h = 8, width = 2, early = 0, length = 6, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run, role = signer

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 5.84 kB | 5.84 kB | 5.84 kB | mean | 22 |
| <a id="cpu-party-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 11.3 ms | 11.3 ms | 11.3 ms | median | 22 |
| <a id="in-bytes-later-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 7.24 kB | 7.24 kB | 7.24 kB | mean | 22 |
| <a id="store-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 6.54 kB | 6.54 kB | 6.54 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 167 kB | 167 kB | 167 kB | mean | 1 |

<a id="t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 25, h = 8, width = 2, early = 0, length = 6, batch = 36, slots = 9, circuits = deep, streams = aes, keygen = run

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>accept | 0.595 | 0.595 | 0.595 | mean | 37 |
| <a id="attempts-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.68 | 1.68 | 1.68 | mean | 22 |
| <a id="attempts-used-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.68 | 1.68 | 1.68 | mean | 22 |
| <a id="bytes-enrol-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 1 |
| <a id="bytes-keygen-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 21.3 MB | 21.3 MB | 21.3 MB | mean | 1 |
| <a id="bytes-later-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 20.5 kB | 20.5 kB | 20.5 kB | mean | 22 |
| <a id="bytes-offline-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 20.5 kB | 20.5 kB | 20.5 kB | mean | 22 |
| <a id="bytes-online-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 5.84 kB | 5.84 kB | 5.84 kB | mean | 22 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 530 MB | 530 MB | 530 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 2.29 MB | 2.29 MB | 2.29 MB | mean | 22 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 2.27 MB | 2.27 MB | 2.27 MB | mean | 22 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 19.8 kB | 19.8 kB | 19.8 kB | mean | 22 |
| <a id="cpu-coordinator-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 14.2 ms | 14.2 ms | 14.2 ms | median | 22 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 231 µs | 231 µs | 231 µs | median | 1 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 700 ms | 700 ms | 700 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 7.48 ms | 7.48 ms | 7.48 ms | median | 22 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 6.71 ms | 6.71 ms | 6.71 ms | median | 22 |
| <a id="cpu-party-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 17.2 s | 17.2 s | 17.2 s | median | 22 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 492 µs | 492 µs | 492 µs | median | 1 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 39.4 s | 39.4 s | 39.4 s | median | 1 |
| <a id="cpu-party-mean-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 9.87 s | 9.87 s | 9.87 s | median | 22 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 19.3 s | 19.3 s | 19.3 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 9.87 s | 9.87 s | 9.87 s | median | 22 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 10.9 ms | 10.9 ms | 10.9 ms | median | 22 |
| <a id="cpu-party-offline-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 17.2 s | 17.2 s | 17.2 s | median | 22 |
| <a id="cpu-party-online-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 11.2 ms | 11.2 ms | 11.2 ms | median | 22 |
| <a id="format-rate-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.957 | 0.957 | 0.957 | mean | 23 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 21.1 MB | 21.1 MB | 21.1 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 86.9 kB | 86.9 kB | 86.9 kB | mean | 22 |
| <a id="in-bytes-offline-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 86.9 kB | 86.9 kB | 86.9 kB | mean | 22 |
| <a id="in-bytes-online-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 1.17 kB | 1.17 kB | 1.17 kB | mean | 22 |
| <a id="kits-used-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>kits-used | 2.55 | 2.55 | 2.55 | mean | 22 |
| <a id="lists-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>lists | 1.05 | 1.05 | 1.05 | mean | 22 |
| <a id="rounds-enrol-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 1 |
| <a id="rounds-keygen-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 1 |
| <a id="rounds-offline-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 1 |
| <a id="rounds-online-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 6.32 | 6.32 | 6.32 | mean | 22 |
| <a id="store-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>store | 24.2 MB | 24.2 MB | 24.2 MB | mean | 1 |
| <a id="test-rate-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.622 | 0.622 | 0.622 | mean | 37 |
| <a id="verify-bytes-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.6 µs | 99.5 µs | 99.8 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall | 17.3 s | 17.3 s | 17.3 s | median | 22 |
| <a id="wall-keygen-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 40.6 s | 40.6 s | 40.6 s | median | 1 |
| <a id="wall-offline-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 17.2 s | 17.2 s | 17.2 s | median | 22 |
| <a id="wall-online-t17-n25-f16-helpers25-h8-width2-early0-length6-batch36-slots9-circuits-deep-streams-aes-keygen-run"></a>wall-online | 18.4 ms | 18.4 ms | 18.4 ms | median | 22 |

<a id="t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 3, h = 1, width = 0, early = 1, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 76.8 kB | 76.7 kB | 76.9 kB | mean | 288 |
| <a id="bytes-later-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 132 kB | 123 kB | 143 kB | mean | 167 |
| <a id="cpu-party-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 54.9 ms | 52.9 ms | 57 ms | median | 167 |
| <a id="in-bytes-later-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 94.2 kB | 87.4 kB | 102 kB | mean | 167 |
| <a id="store-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 26.4 kB | 26.4 kB | 26.4 kB | mean | 1 |

<a id="t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 3, h = 1, width = 0, early = 1, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 6.9 kB | 6.41 kB | 7.47 kB | mean | 167 |
| <a id="cpu-party-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 10.3 ms | 10.1 ms | 10.5 ms | median | 167 |
| <a id="in-bytes-later-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 5.65 kB | 5.26 kB | 6.11 kB | mean | 167 |
| <a id="store-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.83 kB | 5.83 kB | 5.83 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 152 kB | 149 kB | 154 kB | mean | 2 |

<a id="t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 3, h = 1, width = 0, early = 1, length = 6, batch = 36, slots = 1, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>accept | 0.584 | 0.538 | 0.629 | mean | 286 |
| <a id="attempts-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.71 | 1.59 | 1.86 | mean | 167 |
| <a id="attempts-used-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.71 | 1.59 | 1.86 | mean | 167 |
| <a id="bytes-enrol-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 138 kB | 138 kB | 138 kB | mean | 2 |
| <a id="bytes-later-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 132 kB | 123 kB | 143 kB | mean | 167 |
| <a id="bytes-offline-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 132 kB | 123 kB | 143 kB | mean | 167 |
| <a id="bytes-online-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 6.9 kB | 6.41 kB | 7.47 kB | mean | 167 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.68 MB | 1.68 MB | 1.68 MB | mean | 2 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 379 kB | 352 kB | 410 kB | mean | 167 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 369 kB | 342 kB | 400 kB | mean | 167 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 9.96 kB | 9.5 kB | 10.5 kB | mean | 167 |
| <a id="cpu-coordinator-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 10.6 ms | 10.4 ms | 10.9 ms | median | 167 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 45.9 µs | 45.5 µs | 46.2 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.13 ms | 2.11 ms | 2.15 ms | median | 2 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.08 ms | 1.04 ms | 1.13 ms | median | 167 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 9.55 ms | 9.33 ms | 9.78 ms | median | 167 |
| <a id="cpu-party-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 55.3 ms | 53.2 ms | 57.4 ms | median | 167 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 458 µs | 455 µs | 462 µs | median | 2 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 26.3 ms | 26.3 ms | 26.4 ms | median | 2 |
| <a id="cpu-party-mean-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 16.9 ms | 16.4 ms | 17.4 ms | median | 167 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 11.5 ms | 11.5 ms | 11.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 8.26 ms | 7.95 ms | 8.56 ms | median | 167 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 10.2 ms | 9.91 ms | 10.4 ms | median | 167 |
| <a id="cpu-party-offline-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 55.3 ms | 53.2 ms | 57.4 ms | median | 167 |
| <a id="cpu-party-online-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 10.3 ms | 10 ms | 10.5 ms | median | 167 |
| <a id="format-rate-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.96 | 0.951 | 0.968 | mean | 174 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 146 kB | 146 kB | 146 kB | mean | 2 |
| <a id="in-bytes-later-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 94.2 kB | 87.4 kB | 102 kB | mean | 167 |
| <a id="in-bytes-offline-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 94.2 kB | 87.4 kB | 102 kB | mean | 167 |
| <a id="in-bytes-online-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 586 B | 559 B | 618 B | mean | 167 |
| <a id="kits-used-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>kits-used | 3.76 | 3.59 | 3.96 | mean | 167 |
| <a id="lists-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>lists | 1.05 | 1.03 | 1.06 | mean | 167 |
| <a id="rounds-enrol-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 32 | 32 | 32 | mean | 2 |
| <a id="rounds-offline-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 73 | 73 | 73 | mean | 8 |
| <a id="rounds-online-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 4.86 | 4.69 | 5.05 | mean | 167 |
| <a id="rounds-online-p90-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 7 | 4 | 13 | p90 | 167 |
| <a id="store-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>store | 158 kB | 155 kB | 160 kB | mean | 2 |
| <a id="test-rate-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.608 | 0.566 | 0.65 | mean | 286 |
| <a id="verify-bytes-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 104 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall | 76.8 ms | 74.2 ms | 79.4 ms | median | 167 |
| <a id="wall-keygen-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 28.9 ms | 28.9 ms | 28.9 ms | median | 2 |
| <a id="wall-offline-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 56.9 ms | 54.8 ms | 59 ms | median | 167 |
| <a id="wall-online-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online | 19.9 ms | 19.4 ms | 20.3 ms | median | 167 |
| <a id="wall-online-p90-t17-n25-f16-helpers3-h1-width0-early1-length6-batch36-slots1-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 31.4 ms | 15.8 ms | 48.3 ms | p90 | 167 |

<a id="t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 4, h = 1, width = 0, early = 1, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 38.8 kB | 38.8 kB | 38.8 kB | mean | 432 |
| <a id="bytes-later-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 68.4 kB | 66.5 kB | 70.4 kB | mean | 245 |
| <a id="cpu-party-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 8.32 ms | 8.23 ms | 8.41 ms | median | 245 |
| <a id="in-bytes-later-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 93.6 kB | 91.1 kB | 96.4 kB | mean | 245 |
| <a id="store-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 59.1 kB | 59.1 kB | 59.1 kB | mean | 1 |

<a id="t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 4, h = 1, width = 0, early = 1, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 7.05 kB | 6.78 kB | 7.34 kB | mean | 245 |
| <a id="cpu-party-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 10.3 ms | 10.2 ms | 10.4 ms | median | 245 |
| <a id="in-bytes-later-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 5.76 kB | 5.61 kB | 5.93 kB | mean | 245 |
| <a id="store-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.87 kB | 5.87 kB | 5.87 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 149 kB | 144 kB | 154 kB | mean | 2 |

<a id="t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 4, h = 1, width = 0, early = 1, length = 6, batch = 36, slots = 2, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>accept | 0.571 | 0.548 | 0.594 | mean | 429 |
| <a id="attempts-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.75 | 1.68 | 1.82 | mean | 245 |
| <a id="attempts-used-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.75 | 1.68 | 1.82 | mean | 245 |
| <a id="bytes-enrol-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 118 kB | 118 kB | 118 kB | mean | 2 |
| <a id="bytes-later-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 68.4 kB | 66.5 kB | 70.4 kB | mean | 245 |
| <a id="bytes-offline-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 68.4 kB | 66.5 kB | 70.4 kB | mean | 245 |
| <a id="bytes-online-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 7.05 kB | 6.78 kB | 7.33 kB | mean | 245 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 1.87 MB | 1.87 MB | 1.87 MB | mean | 2 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 473 kB | 460 kB | 486 kB | mean | 245 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 463 kB | 450 kB | 476 kB | mean | 245 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 10 kB | 9.78 kB | 10.3 kB | mean | 245 |
| <a id="cpu-coordinator-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 10.9 ms | 10.9 ms | 11 ms | median | 245 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 49 µs | 48.7 µs | 49.2 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.39 ms | 2.25 ms | 2.53 ms | median | 2 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.44 ms | 1.41 ms | 1.46 ms | median | 245 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 9.51 ms | 9.44 ms | 9.59 ms | median | 245 |
| <a id="cpu-party-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 10.3 ms | 10.2 ms | 10.4 ms | median | 245 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 467 µs | 466 µs | 468 µs | median | 2 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 20.4 ms | 20.4 ms | 20.4 ms | median | 2 |
| <a id="cpu-party-mean-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 9.85 ms | 9.76 ms | 9.94 ms | median | 245 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 11.5 ms | 11.5 ms | 11.5 ms | median | 2 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 1.6 ms | 1.59 ms | 1.62 ms | median | 245 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 10.2 ms | 10.1 ms | 10.3 ms | median | 245 |
| <a id="cpu-party-offline-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 8.34 ms | 8.25 ms | 8.43 ms | median | 245 |
| <a id="cpu-party-online-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 10.3 ms | 10.2 ms | 10.3 ms | median | 245 |
| <a id="format-rate-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.976 | 0.975 | 0.977 | mean | 251 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 147 kB | 147 kB | 147 kB | mean | 2 |
| <a id="in-bytes-later-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 93.6 kB | 91.1 kB | 96.4 kB | mean | 245 |
| <a id="in-bytes-offline-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 93.6 kB | 91.1 kB | 96.4 kB | mean | 245 |
| <a id="in-bytes-online-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 589 B | 575 B | 605 B | mean | 245 |
| <a id="kits-used-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>kits-used | 3.78 | 3.71 | 3.85 | mean | 245 |
| <a id="lists-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.02 | 1.04 | mean | 245 |
| <a id="rounds-enrol-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-offline-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 12 |
| <a id="rounds-online-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 4.85 | 4.75 | 4.95 | mean | 245 |
| <a id="rounds-online-p90-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 6 | 4 | 14 | p90 | 245 |
| <a id="store-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>store | 155 kB | 150 kB | 160 kB | mean | 2 |
| <a id="test-rate-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.585 | 0.562 | 0.608 | mean | 429 |
| <a id="verify-bytes-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall | 29.8 ms | 29.5 ms | 30 ms | median | 245 |
| <a id="wall-keygen-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 23.2 ms | 23 ms | 23.4 ms | median | 2 |
| <a id="wall-offline-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 9.92 ms | 9.82 ms | 10 ms | median | 245 |
| <a id="wall-online-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online | 19.8 ms | 19.7 ms | 20 ms | median | 245 |
| <a id="wall-online-p90-t17-n25-f16-helpers4-h1-width0-early1-length6-batch36-slots2-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 26.7 ms | 15.7 ms | 57.8 ms | p90 | 245 |

<a id="t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 7, h = 2, width = 0, early = 1, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, role = helper

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 26.6 kB | 26.5 kB | 26.7 kB | mean | 432 |
| <a id="bytes-later-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 48 kB | 46.8 kB | 49.3 kB | mean | 239 |
| <a id="cpu-party-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 9.15 ms | 9.01 ms | 9.29 ms | median | 239 |
| <a id="in-bytes-later-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 96 kB | 93.3 kB | 98.9 kB | mean | 239 |
| <a id="store-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 83.9 kB | 83.9 kB | 83.9 kB | mean | 1 |

<a id="t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 7, h = 2, width = 0, early = 1, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run, role = signer

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 7.51 kB | 7.28 kB | 7.74 kB | mean | 239 |
| <a id="cpu-party-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 10.9 ms | 10.8 ms | 10.9 ms | median | 239 |
| <a id="in-bytes-later-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 6.19 kB | 6.03 kB | 6.35 kB | mean | 239 |
| <a id="store-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 5.96 kB | 5.96 kB | 5.96 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 153 kB | 150 kB | 156 kB | mean | 2 |

<a id="t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 7, h = 2, width = 0, early = 1, length = 6, batch = 36, slots = 3, circuits = deep, streams = aes, keygen = run

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>accept | 0.552 | 0.535 | 0.569 | mean | 433 |
| <a id="attempts-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.81 | 1.76 | 1.87 | mean | 239 |
| <a id="attempts-used-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.81 | 1.76 | 1.87 | mean | 239 |
| <a id="bytes-enrol-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 2 |
| <a id="bytes-keygen-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 124 kB | 124 kB | 124 kB | mean | 2 |
| <a id="bytes-later-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 48 kB | 46.9 kB | 49.3 kB | mean | 239 |
| <a id="bytes-offline-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 48 kB | 46.9 kB | 49.3 kB | mean | 239 |
| <a id="bytes-online-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 7.5 kB | 7.28 kB | 7.74 kB | mean | 239 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 2.51 MB | 2.51 MB | 2.51 MB | mean | 2 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 777 kB | 756 kB | 800 kB | mean | 239 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 766 kB | 744 kB | 788 kB | mean | 239 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 11.8 kB | 11.6 kB | 12 kB | mean | 239 |
| <a id="cpu-coordinator-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 11.6 ms | 11.5 ms | 11.7 ms | median | 239 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 68.2 µs | 66.6 µs | 69.8 µs | median | 2 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 2.59 ms | 2.57 ms | 2.62 ms | median | 2 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 1.93 ms | 1.9 ms | 1.95 ms | median | 239 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 9.66 ms | 9.59 ms | 9.73 ms | median | 239 |
| <a id="cpu-party-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 10.9 ms | 10.8 ms | 10.9 ms | median | 239 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 455 µs | 455 µs | 456 µs | median | 2 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 24 ms | 24 ms | 24.1 ms | median | 2 |
| <a id="cpu-party-mean-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 10.3 ms | 10.2 ms | 10.4 ms | median | 239 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 13.9 ms | 13.9 ms | 13.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 2.69 ms | 2.65 ms | 2.73 ms | median | 239 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 10.8 ms | 10.7 ms | 10.8 ms | median | 239 |
| <a id="cpu-party-offline-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 9.33 ms | 9.2 ms | 9.47 ms | median | 239 |
| <a id="cpu-party-online-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 10.8 ms | 10.7 ms | 10.9 ms | median | 239 |
| <a id="format-rate-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.976 | 0.975 | 0.976 | mean | 245 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 158 kB | 158 kB | 158 kB | mean | 2 |
| <a id="in-bytes-later-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 96 kB | 93.3 kB | 98.9 kB | mean | 239 |
| <a id="in-bytes-offline-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 96 kB | 93.3 kB | 98.9 kB | mean | 239 |
| <a id="in-bytes-online-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 692 B | 681 B | 704 B | mean | 239 |
| <a id="kits-used-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>kits-used | 3.84 | 3.79 | 3.89 | mean | 239 |
| <a id="lists-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>lists | 1.03 | 1.03 | 1.04 | mean | 239 |
| <a id="rounds-enrol-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 2 |
| <a id="rounds-keygen-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 26 | 26 | 26 | mean | 2 |
| <a id="rounds-offline-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 12 |
| <a id="rounds-online-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 4.91 | 4.88 | 4.95 | mean | 239 |
| <a id="rounds-online-p90-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 7 | 4 | 15 | p90 | 239 |
| <a id="store-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>store | 159 kB | 156 kB | 162 kB | mean | 2 |
| <a id="test-rate-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.566 | 0.548 | 0.583 | mean | 433 |
| <a id="verify-bytes-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>verify-time | 101 µs | 101 µs | 101 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall | 32 ms | 31.7 ms | 32.3 ms | median | 239 |
| <a id="wall-keygen-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 27.3 ms | 27.2 ms | 27.5 ms | median | 2 |
| <a id="wall-offline-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 11.5 ms | 11.3 ms | 11.6 ms | median | 239 |
| <a id="wall-online-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online | 20.5 ms | 20.4 ms | 20.7 ms | median | 239 |
| <a id="wall-online-p90-t17-n25-f16-helpers7-h2-width0-early1-length6-batch36-slots3-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 32.2 ms | 16 ms | 59.9 ms | p90 | 239 |

<a id="t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>

## t = 17, n = 25, f = 16, helpers = 10, h = 3, width = 0, early = 1, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, role = helper

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-attempt-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-attempt | 21.2 kB | 21 kB | 21.3 kB | mean | 2592 |
| <a id="bytes-later-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>bytes-later | 39.1 kB | 36.4 kB | 44 kB | mean | 1404 |
| <a id="cpu-party-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>cpu-party | 12.6 ms | 12 ms | 12.9 ms | median | 1404 |
| <a id="in-bytes-later-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>in-bytes-later | 98.1 kB | 91.1 kB | 111 kB | mean | 1404 |
| <a id="store-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-helper"></a>store | 111 kB | 111 kB | 111 kB | mean | 1 |

<a id="t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>

## t = 17, n = 25, f = 16, helpers = 10, h = 3, width = 0, early = 1, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run, role = signer

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-later-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>bytes-later | 7.85 kB | 7.38 kB | 8.83 kB | mean | 1404 |
| <a id="cpu-party-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>cpu-party | 11.6 ms | 11.2 ms | 11.8 ms | median | 1404 |
| <a id="in-bytes-later-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>in-bytes-later | 6.61 kB | 6.17 kB | 7.41 kB | mean | 1404 |
| <a id="store-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>store | 6.06 kB | 6.06 kB | 6.06 kB | mean | 1 |
| <a id="store-pool-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run-role-signer"></a>store-pool | 160 kB | 153 kB | 171 kB | mean | 12 |

<a id="t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>

## t = 17, n = 25, f = 16, helpers = 10, h = 3, width = 0, early = 1, length = 6, batch = 36, slots = 4, circuits = deep, streams = aes, keygen = run

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>accept | 0.543 | 0.481 | 0.578 | mean | 2585 |
| <a id="attempts-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts | 1.84 | 1.73 | 2.08 | mean | 1404 |
| <a id="attempts-used-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>attempts-used | 1.84 | 1.73 | 2.08 | mean | 1404 |
| <a id="bytes-enrol-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-enrol | 7.66 kB | 7.66 kB | 7.66 kB | mean | 12 |
| <a id="bytes-keygen-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-keygen | 140 kB | 135 kB | 195 kB | mean | 12 |
| <a id="bytes-later-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-later | 39.2 kB | 36.5 kB | 44.1 kB | mean | 1404 |
| <a id="bytes-offline-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-offline | 39.2 kB | 36.5 kB | 44.1 kB | mean | 1404 |
| <a id="bytes-online-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>bytes-online | 7.84 kB | 7.38 kB | 8.82 kB | mean | 1404 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-keygen | 3.31 MB | 3.23 MB | 4.15 MB | mean | 12 |
| <a id="coordinator-bytes-later-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-later | 1.09 MB | 1.02 MB | 1.24 MB | mean | 1404 |
| <a id="coordinator-bytes-offline-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-offline | 1.08 MB | 1 MB | 1.23 MB | mean | 1404 |
| <a id="coordinator-bytes-online-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>coordinator-bytes-online | 13.6 kB | 13 kB | 14.5 kB | mean | 1404 |
| <a id="cpu-coordinator-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator | 12.5 ms | 12 ms | 12.6 ms | median | 1404 |
| <a id="cpu-coordinator-enrol-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-enrol | 96.2 µs | 94.4 µs | 101 µs | median | 12 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-keygen | 3.42 ms | 3.4 ms | 3.45 ms | median | 12 |
| <a id="cpu-coordinator-offline-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-offline | 2.5 ms | 2.41 ms | 2.56 ms | median | 1404 |
| <a id="cpu-coordinator-online-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-coordinator-online | 9.9 ms | 9.54 ms | 10.1 ms | median | 1404 |
| <a id="cpu-party-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party | 12.9 ms | 12.4 ms | 13.3 ms | median | 1404 |
| <a id="cpu-party-enrol-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-enrol | 451 µs | 449 µs | 457 µs | median | 12 |
| <a id="cpu-party-keygen-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-keygen | 30.3 ms | 30.2 ms | 30.9 ms | median | 12 |
| <a id="cpu-party-mean-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean | 12 ms | 11.5 ms | 12.1 ms | median | 1404 |
| <a id="cpu-party-mean-keygen-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-keygen | 17.2 ms | 17.2 ms | 17.2 ms | median | 12 |
| <a id="cpu-party-mean-offline-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-offline | 4.67 ms | 4.47 ms | 4.81 ms | median | 1404 |
| <a id="cpu-party-mean-online-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-mean-online | 11.5 ms | 11.1 ms | 11.7 ms | median | 1404 |
| <a id="cpu-party-offline-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-offline | 12.9 ms | 12.4 ms | 13.3 ms | median | 1404 |
| <a id="cpu-party-online-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>cpu-party-online | 11.6 ms | 11.2 ms | 11.8 ms | median | 1404 |
| <a id="format-rate-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>format-rate | 0.953 | 0.907 | 1 | mean | 1474 |
| <a id="in-bytes-keygen-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-keygen | 178 kB | 170 kB | 261 kB | mean | 12 |
| <a id="in-bytes-later-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-later | 98.1 kB | 91.1 kB | 111 kB | mean | 1404 |
| <a id="in-bytes-offline-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-offline | 98.1 kB | 91.1 kB | 111 kB | mean | 1404 |
| <a id="in-bytes-online-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>in-bytes-online | 798 B | 765 B | 852 B | mean | 1404 |
| <a id="kits-used-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>kits-used | 3.92 | 3.78 | 4.12 | mean | 1404 |
| <a id="lists-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>lists | 1.06 | 1.01 | 1.1 | mean | 1404 |
| <a id="rounds-enrol-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-enrol | 1 | 1 | 1 | mean | 12 |
| <a id="rounds-keygen-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-keygen | 27.3 | 26 | 42 | mean | 12 |
| <a id="rounds-offline-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-offline | 64 | 64 | 64 | mean | 72 |
| <a id="rounds-online-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online | 5.01 | 4.83 | 5.19 | mean | 1404 |
| <a id="rounds-online-p90-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>rounds-online-p90 | 7 | 4 | 17 | p90 | 1404 |
| <a id="store-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>store | 166 kB | 159 kB | 177 kB | mean | 12 |
| <a id="test-rate-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>test-rate | 0.57 | 0.495 | 0.606 | mean | 2585 |
| <a id="verify-bytes-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>verify-time | 99.6 µs | 99.5 µs | 99.8 µs | median | 1984 |
| <a id="wall-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall | 38.3 ms | 36.7 ms | 38.6 ms | median | 1404 |
| <a id="wall-keygen-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-keygen | 34.6 ms | 34.3 ms | 35.3 ms | median | 12 |
| <a id="wall-offline-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-offline | 16.4 ms | 15.7 ms | 16.9 ms | median | 1404 |
| <a id="wall-online-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online | 21.6 ms | 20.8 ms | 21.9 ms | median | 1404 |
| <a id="wall-online-p90-t17-n25-f16-helpers10-h3-width0-early1-length6-batch36-slots4-circuits-deep-streams-aes-keygen-run"></a>wall-online-p90 | 32.9 ms | 16.5 ms | 68.3 ms | p90 | 1404 |
