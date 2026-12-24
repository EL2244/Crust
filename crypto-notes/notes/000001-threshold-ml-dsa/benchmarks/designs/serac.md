# Measured costs: Serac

Rows count the steady state, with nonces and kits at the mean price of their batches. With f + 1 signers, kits count by whole pools. The batches that fill the pool have their own rows. Long streams come from AES. Rows are not scaled: bytes, rounds and times per signature vary with the row attempts-used. Rows with guards are those of the sealed form. See the [page](../../ideas/test-hidden/serac.md), [specification](../../specs/serac.md), [serac](../../code/serac).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *guards*: the sealed form; *stages*: parts of a core, opened one at a time; *batch*: attempts of a batch; *nonces*: nonces of a batch; *kits*: kits of a pool; *streams*: the generator of long streams; *ahead*: the next attempt starts one round ahead; *slots*: gates that one message carries.

Costs of this design: *bytes-keygen*: the set-up of seeds and the batch that makes the key; *bytes-key-batch*: this batch alone; *rounds-offline*: rounds of a batch of attempts; *bytes-fill*: a pool of kits, the nonces and one batch of attempts on new cores; *bytes-nonce*: a batch of nonces over its size; *bytes-kit*: a pool over its size; *store-pool*: items and attempts in memory after the fill, packed; *tests-passed*: releases that opened, per signature.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh serac guards=yes 2-of-3 3-of-5 5-of-9 batches=24` | measured, 8 | `fdf10c462083` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh serac 2-of-3 3-of-5 5-of-9 batches=24` | measured, 8 | `fdf10c462083` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh serac guards=yes 5-of-5 5-of-7 7-of-10 9-of-13` | measured, 8 | `fdf10c462083` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh serac 5-of-5 5-of-7 7-of-10 9-of-13` | measured, 8 | `fdf10c462083` |
| <a id="run-5"></a>5 | `taskset -c 0-24 bash code/bench.sh serac 17-of-25 batches=2` | measured, 25 | `fdf10c462083` |

<a id="t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 2, n = 3, f = 1, stages = 2, batch = 128, nonces = 32, kits = 256, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>accept | 0.282 | 0.276 | 0.289 | mean | 4777 |
| <a id="attempts-used-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>attempts-used | 4.55 | 4.48 | 4.63 | mean | 1349 |
| <a id="bytes-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-fill | 7.28 MB | 7.28 MB | 7.28 MB | mean | 2 |
| <a id="bytes-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-key-batch | 92.2 kB | 92.2 kB | 92.2 kB | mean | 2 |
| <a id="bytes-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-keygen | 95.5 kB | 95.5 kB | 95.5 kB | mean | 2 |
| <a id="bytes-kit-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-kit | 2.69 kB | 2.69 kB | 2.69 kB | mean | 3840 |
| <a id="bytes-later-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later | 83.4 kB | 83.3 kB | 83.6 kB | mean | 1349 |
| <a id="bytes-later-helper-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later-helper | 83.4 kB | 83.3 kB | 83.6 kB | mean | 1349 |
| <a id="bytes-nonce-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-nonce | 40.4 kB | 40.4 kB | 40.4 kB | mean | 1760 |
| <a id="bytes-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-offline | 83.4 kB | 83.3 kB | 83.6 kB | mean | 1349 |
| <a id="bytes-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-online | 19.9 kB | 19.6 kB | 20.2 kB | mean | 1349 |
| <a id="coordinator-bytes-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-fill | 16.5 MB | 16.5 MB | 16.5 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-key-batch | 289 kB | 289 kB | 289 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-keygen | 299 kB | 299 kB | 299 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-later | 233 kB | 231 kB | 234 kB | mean | 1349 |
| <a id="coordinator-bytes-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-offline | 213 kB | 212 kB | 214 kB | mean | 1349 |
| <a id="coordinator-bytes-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-online | 19.6 kB | 19.4 kB | 19.8 kB | mean | 1349 |
| <a id="cores-used-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cores-used | 2.72 | 2.67 | 2.77 | mean | 1349 |
| <a id="cpu-coordinator-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator | 956 µs | 955 µs | 957 µs | median | 1349 |
| <a id="cpu-coordinator-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-fill | 49 ms | 48.1 ms | 49.9 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-key-batch | 1.74 ms | 1.69 ms | 1.78 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-keygen | 1.76 ms | 1.72 ms | 1.8 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-offline | 597 µs | 595 µs | 598 µs | median | 1349 |
| <a id="cpu-coordinator-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-online | 360 µs | 359 µs | 360 µs | median | 1349 |
| <a id="cpu-party-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party | 24.8 ms | 24.8 ms | 24.8 ms | median | 1349 |
| <a id="cpu-party-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-fill | 2.26 s | 2.26 s | 2.26 s | median | 2 |
| <a id="cpu-party-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-key-batch | 9.87 ms | 9.82 ms | 9.92 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-keygen | 10.8 ms | 10.7 ms | 10.9 ms | median | 2 |
| <a id="cpu-party-kit-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-kit | 458 µs | 457 µs | 458 µs | median | 3840 |
| <a id="cpu-party-mean-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean | 23.1 ms | 23.1 ms | 23.1 ms | median | 1349 |
| <a id="cpu-party-mean-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-fill | 2.13 s | 2.12 s | 2.13 s | median | 2 |
| <a id="cpu-party-mean-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-key-batch | 9.65 ms | 9.56 ms | 9.74 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-keygen | 10.5 ms | 10.4 ms | 10.6 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-offline | 22.8 ms | 22.8 ms | 22.8 ms | median | 1349 |
| <a id="cpu-party-mean-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-online | 454 µs | 453 µs | 456 µs | median | 1349 |
| <a id="cpu-party-nonce-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-nonce | 13.8 ms | 13.8 ms | 13.9 ms | median | 1760 |
| <a id="cpu-party-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-offline | 24.8 ms | 24.8 ms | 24.8 ms | median | 1349 |
| <a id="cpu-party-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-online | 466 µs | 464 µs | 467 µs | median | 1349 |
| <a id="in-bytes-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-fill | 5.72 MB | 5.72 MB | 5.72 MB | mean | 2 |
| <a id="in-bytes-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-key-batch | 96.2 kB | 96.2 kB | 96.2 kB | mean | 2 |
| <a id="in-bytes-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-keygen | 99.6 kB | 99.6 kB | 99.6 kB | mean | 2 |
| <a id="in-bytes-later-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-later | 85.7 kB | 85.1 kB | 86.3 kB | mean | 1349 |
| <a id="in-bytes-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-offline | 75.8 kB | 75.3 kB | 76.4 kB | mean | 1349 |
| <a id="in-bytes-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-online | 9.81 kB | 9.71 kB | 9.92 kB | mean | 1349 |
| <a id="kits-used-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>kits-used | 2.24 | 2.18 | 2.29 | mean | 1349 |
| <a id="nonces-used-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>nonces-used | 1.1 | 1.09 | 1.11 | mean | 1349 |
| <a id="rounds-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-fill | 450 | 450 | 450 | mean | 2 |
| <a id="rounds-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-key-batch | 25 | 25 | 25 | mean | 2 |
| <a id="rounds-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-keygen | 29 | 29 | 29 | mean | 2 |
| <a id="rounds-kits-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-kits | 103 | 103 | 103 | mean | 15 |
| <a id="rounds-nonces-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-nonces | 78 | 78 | 78 | mean | 55 |
| <a id="rounds-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-offline | 35 | 35 | 35 | mean | 48 |
| <a id="rounds-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online | 8.68 | 8.6 | 8.77 | mean | 1349 |
| <a id="rounds-online-p90-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online-p90 | 15 | 7 | 30 | p90 | 1349 |
| <a id="store-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store | 80.2 kB | 80.2 kB | 80.2 kB | mean | 2 |
| <a id="store-pool-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store-pool | 2.63 MB | 2.63 MB | 2.63 MB | mean | 2 |
| <a id="tests-passed-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>tests-passed | 1.01 | 1.01 | 1.01 | mean | 1349 |
| <a id="verify-bytes-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="wall-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall | 29.8 ms | 29.8 ms | 29.8 ms | median | 1349 |
| <a id="wall-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-fill | 2.48 s | 2.47 s | 2.48 s | median | 2 |
| <a id="wall-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-key-batch | 11.8 ms | 11.7 ms | 12 ms | median | 2 |
| <a id="wall-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-keygen | 12.8 ms | 12.6 ms | 12.9 ms | median | 2 |
| <a id="wall-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-offline | 29 ms | 29 ms | 29 ms | median | 1349 |
| <a id="wall-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online | 832 µs | 830 µs | 834 µs | median | 1349 |
| <a id="wall-online-p90-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online-p90 | 1.38 ms | 682 µs | 2.81 ms | p90 | 1349 |

<a id="t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>

## t = 2, n = 3, f = 1, stages = 2, batch = 128, nonces = 32, kits = 256, streams = aes, keygen = run, ahead = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>accept | 0.28 | 0.275 | 0.284 | mean | 4793 |
| <a id="attempts-used-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>attempts-used | 4.58 | 4.53 | 4.63 | mean | 1341 |
| <a id="bytes-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-fill | 7.28 MB | 7.28 MB | 7.28 MB | mean | 2 |
| <a id="bytes-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-key-batch | 92 kB | 92 kB | 92 kB | mean | 2 |
| <a id="bytes-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-keygen | 95.2 kB | 95.2 kB | 95.2 kB | mean | 2 |
| <a id="bytes-kit-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-kit | 2.7 kB | 2.7 kB | 2.7 kB | mean | 3840 |
| <a id="bytes-later-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-later | 84 kB | 83.8 kB | 84.2 kB | mean | 1341 |
| <a id="bytes-later-helper-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-later-helper | 84 kB | 83.8 kB | 84.2 kB | mean | 1341 |
| <a id="bytes-nonce-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-nonce | 40.4 kB | 40.4 kB | 40.4 kB | mean | 1760 |
| <a id="bytes-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-offline | 84 kB | 83.8 kB | 84.2 kB | mean | 1341 |
| <a id="bytes-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-online | 20.1 kB | 19.9 kB | 20.3 kB | mean | 1341 |
| <a id="coordinator-bytes-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-fill | 16.5 MB | 16.5 MB | 16.5 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-key-batch | 289 kB | 289 kB | 289 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-keygen | 299 kB | 299 kB | 299 kB | mean | 2 |
| <a id="coordinator-bytes-later-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-later | 234 kB | 233 kB | 236 kB | mean | 1341 |
| <a id="coordinator-bytes-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-offline | 214 kB | 213 kB | 216 kB | mean | 1341 |
| <a id="coordinator-bytes-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-online | 19.8 kB | 19.7 kB | 20 kB | mean | 1341 |
| <a id="cores-used-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cores-used | 2.75 | 2.71 | 2.78 | mean | 1341 |
| <a id="cpu-coordinator-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator | 906 µs | 905 µs | 907 µs | median | 1341 |
| <a id="cpu-coordinator-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-fill | 45.9 ms | 45.4 ms | 46.4 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-key-batch | 1.5 ms | 1.48 ms | 1.52 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-keygen | 1.51 ms | 1.49 ms | 1.53 ms | median | 2 |
| <a id="cpu-coordinator-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-offline | 541 µs | 541 µs | 541 µs | median | 1341 |
| <a id="cpu-coordinator-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-online | 365 µs | 364 µs | 366 µs | median | 1341 |
| <a id="cpu-party-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party | 24.9 ms | 24.9 ms | 24.9 ms | median | 1341 |
| <a id="cpu-party-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-fill | 2.29 s | 2.26 s | 2.32 s | median | 2 |
| <a id="cpu-party-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-key-batch | 9.27 ms | 9.21 ms | 9.32 ms | median | 2 |
| <a id="cpu-party-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-keygen | 10.2 ms | 10.1 ms | 10.2 ms | median | 2 |
| <a id="cpu-party-kit-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-kit | 454 µs | 453 µs | 455 µs | median | 3840 |
| <a id="cpu-party-mean-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean | 23.1 ms | 23.1 ms | 23.2 ms | median | 1341 |
| <a id="cpu-party-mean-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-fill | 2.15 s | 2.14 s | 2.17 s | median | 2 |
| <a id="cpu-party-mean-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-key-batch | 9.04 ms | 8.98 ms | 9.1 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-keygen | 9.89 ms | 9.82 ms | 9.95 ms | median | 2 |
| <a id="cpu-party-mean-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-offline | 22.8 ms | 22.8 ms | 22.9 ms | median | 1341 |
| <a id="cpu-party-mean-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-online | 456 µs | 454 µs | 457 µs | median | 1341 |
| <a id="cpu-party-nonce-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-nonce | 13.8 ms | 13.8 ms | 13.8 ms | median | 1760 |
| <a id="cpu-party-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-offline | 24.9 ms | 24.9 ms | 24.9 ms | median | 1341 |
| <a id="cpu-party-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-online | 467 µs | 467 µs | 468 µs | median | 1341 |
| <a id="in-bytes-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-fill | 5.72 MB | 5.72 MB | 5.72 MB | mean | 2 |
| <a id="in-bytes-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-key-batch | 96.2 kB | 96.2 kB | 96.2 kB | mean | 2 |
| <a id="in-bytes-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-keygen | 99.6 kB | 99.6 kB | 99.6 kB | mean | 2 |
| <a id="in-bytes-later-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-later | 86.2 kB | 85.6 kB | 86.8 kB | mean | 1341 |
| <a id="in-bytes-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-offline | 76.3 kB | 75.8 kB | 76.8 kB | mean | 1341 |
| <a id="in-bytes-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-online | 9.92 kB | 9.83 kB | 10 kB | mean | 1341 |
| <a id="kits-used-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>kits-used | 2.29 | 2.2 | 2.37 | mean | 1341 |
| <a id="nonces-used-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>nonces-used | 1.1 | 1.1 | 1.1 | mean | 1341 |
| <a id="rounds-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-fill | 450 | 450 | 450 | mean | 2 |
| <a id="rounds-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-key-batch | 25 | 25 | 25 | mean | 2 |
| <a id="rounds-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-keygen | 29 | 29 | 29 | mean | 2 |
| <a id="rounds-kits-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-kits | 103 | 103 | 103 | mean | 15 |
| <a id="rounds-nonces-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-nonces | 78 | 78 | 78 | mean | 55 |
| <a id="rounds-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-offline | 35 | 35 | 35 | mean | 48 |
| <a id="rounds-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-online | 8.76 | 8.69 | 8.84 | mean | 1341 |
| <a id="rounds-online-p90-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-online-p90 | 15 | 7 | 34 | p90 | 1341 |
| <a id="store-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>store | 80 kB | 80 kB | 80 kB | mean | 2 |
| <a id="store-pool-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>store-pool | 2.63 MB | 2.63 MB | 2.63 MB | mean | 2 |
| <a id="tests-passed-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>tests-passed | 1.01 | 1.01 | 1.01 | mean | 1341 |
| <a id="verify-bytes-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall | 30.2 ms | 30.1 ms | 30.2 ms | median | 1341 |
| <a id="wall-fill-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-fill | 2.52 s | 2.5 s | 2.54 s | median | 2 |
| <a id="wall-key-batch-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-key-batch | 11 ms | 10.9 ms | 11.1 ms | median | 2 |
| <a id="wall-keygen-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-keygen | 11.9 ms | 11.8 ms | 12.1 ms | median | 2 |
| <a id="wall-offline-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-offline | 29.3 ms | 29.3 ms | 29.4 ms | median | 1341 |
| <a id="wall-online-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-online | 839 µs | 836 µs | 841 µs | median | 1341 |
| <a id="wall-online-p90-t2-n3-f1-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-online-p90 | 1.42 ms | 685 µs | 3.06 ms | p90 | 1341 |

<a id="t2-n3-f1-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 2, n = 3, f = 1, stages = 2, batch = 6, nonces = 6, kits = 12, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-first | 481 kB | 451 kB | 883 kB | mean | 16 |
| <a id="wall-first-t2-n3-f1-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-first | 254 ms | 247 ms | 262 ms | median | 16 |

<a id="t2-n3-f1-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes"></a>

## t = 2, n = 3, f = 1, stages = 2, batch = 6, nonces = 6, kits = 12, streams = aes, keygen = run, ahead = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t2-n3-f1-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes"></a>bytes-first | 460 kB | 453 kB | 562 kB | mean | 16 |
| <a id="wall-first-t2-n3-f1-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes"></a>wall-first | 260 ms | 246 ms | 264 ms | median | 16 |

<a id="t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 3, n = 5, f = 2, stages = 2, batch = 128, nonces = 32, kits = 256, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>accept | 0.267 | 0.26 | 0.274 | mean | 4833 |
| <a id="attempts-used-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>attempts-used | 4.76 | 4.65 | 4.87 | mean | 1291 |
| <a id="bytes-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-fill | 7.8 MB | 7.8 MB | 7.8 MB | mean | 2 |
| <a id="bytes-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-key-batch | 108 kB | 108 kB | 108 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-keygen | 115 kB | 115 kB | 115 kB | mean | 2 |
| <a id="bytes-kit-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-kit | 2.77 kB | 2.77 kB | 2.77 kB | mean | 3840 |
| <a id="bytes-later-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later | 98.8 kB | 97.5 kB | 100 kB | mean | 1291 |
| <a id="bytes-later-helper-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later-helper | 98.8 kB | 97.5 kB | 100 kB | mean | 1291 |
| <a id="bytes-nonce-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-nonce | 40.5 kB | 40.5 kB | 40.5 kB | mean | 1760 |
| <a id="bytes-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-offline | 98.8 kB | 97.5 kB | 100 kB | mean | 1291 |
| <a id="bytes-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-online | 21.1 kB | 20.7 kB | 21.6 kB | mean | 1291 |
| <a id="coordinator-bytes-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-fill | 33 MB | 33 MB | 33 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-key-batch | 564 kB | 564 kB | 564 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-keygen | 597 kB | 597 kB | 597 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-later | 528 kB | 519 kB | 537 kB | mean | 1291 |
| <a id="coordinator-bytes-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-offline | 497 kB | 489 kB | 506 kB | mean | 1291 |
| <a id="coordinator-bytes-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-online | 31 kB | 30.4 kB | 31.6 kB | mean | 1291 |
| <a id="cores-used-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cores-used | 2.89 | 2.81 | 2.96 | mean | 1291 |
| <a id="cpu-coordinator-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator | 1.38 ms | 1.37 ms | 1.39 ms | median | 1291 |
| <a id="cpu-coordinator-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-fill | 68.3 ms | 68.3 ms | 68.3 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-key-batch | 2.43 ms | 2.42 ms | 2.44 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-keygen | 2.46 ms | 2.45 ms | 2.47 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-offline | 955 µs | 949 µs | 961 µs | median | 1291 |
| <a id="cpu-coordinator-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-online | 426 µs | 422 µs | 431 µs | median | 1291 |
| <a id="cpu-party-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party | 32.2 ms | 32.2 ms | 32.2 ms | median | 1291 |
| <a id="cpu-party-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-fill | 2.76 s | 2.75 s | 2.78 s | median | 2 |
| <a id="cpu-party-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-key-batch | 10.9 ms | 10.9 ms | 10.9 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-keygen | 12.5 ms | 12.5 ms | 12.5 ms | median | 2 |
| <a id="cpu-party-kit-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-kit | 537 µs | 536 µs | 538 µs | median | 3840 |
| <a id="cpu-party-mean-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean | 30.1 ms | 29.9 ms | 30.3 ms | median | 1291 |
| <a id="cpu-party-mean-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-fill | 2.61 s | 2.59 s | 2.62 s | median | 2 |
| <a id="cpu-party-mean-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-key-batch | 10.6 ms | 10.6 ms | 10.7 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-keygen | 12.2 ms | 12.2 ms | 12.2 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-offline | 29.7 ms | 29.5 ms | 29.9 ms | median | 1291 |
| <a id="cpu-party-mean-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-online | 633 µs | 629 µs | 637 µs | median | 1291 |
| <a id="cpu-party-nonce-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-nonce | 16.5 ms | 16.5 ms | 16.6 ms | median | 1760 |
| <a id="cpu-party-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-offline | 32.2 ms | 32.2 ms | 32.2 ms | median | 1291 |
| <a id="cpu-party-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-online | 654 µs | 650 µs | 659 µs | median | 1291 |
| <a id="in-bytes-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-fill | 6.87 MB | 6.87 MB | 6.87 MB | mean | 2 |
| <a id="in-bytes-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-key-batch | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-keygen | 119 kB | 119 kB | 119 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-later | 116 kB | 114 kB | 118 kB | mean | 1291 |
| <a id="in-bytes-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-offline | 106 kB | 104 kB | 107 kB | mean | 1291 |
| <a id="in-bytes-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-online | 10.3 kB | 10.1 kB | 10.5 kB | mean | 1291 |
| <a id="kits-used-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>kits-used | 2.35 | 2.33 | 2.36 | mean | 1291 |
| <a id="nonces-used-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>nonces-used | 1.13 | 1.13 | 1.13 | mean | 1291 |
| <a id="rounds-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-fill | 450 | 450 | 450 | mean | 2 |
| <a id="rounds-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-key-batch | 25 | 25 | 25 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-keygen | 29 | 29 | 29 | mean | 2 |
| <a id="rounds-kits-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-kits | 103 | 103 | 103 | mean | 15 |
| <a id="rounds-nonces-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-nonces | 78 | 78 | 78 | mean | 55 |
| <a id="rounds-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-offline | 35 | 35 | 35 | mean | 48 |
| <a id="rounds-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online | 9.08 | 8.93 | 9.23 | mean | 1291 |
| <a id="rounds-online-p90-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online-p90 | 16 | 7 | 46 | p90 | 1291 |
| <a id="store-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store | 120 kB | 120 kB | 120 kB | mean | 2 |
| <a id="store-pool-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store-pool | 3.39 MB | 3.39 MB | 3.39 MB | mean | 2 |
| <a id="tests-passed-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>tests-passed | 1.03 | 1.03 | 1.04 | mean | 1291 |
| <a id="verify-bytes-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="wall-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall | 38.9 ms | 38.6 ms | 39.2 ms | median | 1291 |
| <a id="wall-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-fill | 3.05 s | 3.04 s | 3.05 s | median | 2 |
| <a id="wall-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-key-batch | 13.7 ms | 13.7 ms | 13.7 ms | median | 2 |
| <a id="wall-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-keygen | 15.4 ms | 15.4 ms | 15.4 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-offline | 37.8 ms | 37.5 ms | 38.1 ms | median | 1291 |
| <a id="wall-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online | 1.1 ms | 1.09 ms | 1.11 ms | median | 1291 |
| <a id="wall-online-p90-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online-p90 | 1.82 ms | 912 µs | 5.19 ms | p90 | 1291 |

<a id="t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>

## t = 3, n = 5, f = 2, stages = 2, batch = 128, nonces = 32, kits = 256, streams = aes, keygen = run, ahead = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>accept | 0.281 | 0.275 | 0.287 | mean | 4783 |
| <a id="attempts-used-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>attempts-used | 4.57 | 4.5 | 4.64 | mean | 1345 |
| <a id="bytes-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-fill | 7.81 MB | 7.81 MB | 7.81 MB | mean | 2 |
| <a id="bytes-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-key-batch | 108 kB | 108 kB | 108 kB | mean | 2 |
| <a id="bytes-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-keygen | 114 kB | 114 kB | 114 kB | mean | 2 |
| <a id="bytes-kit-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-kit | 2.78 kB | 2.78 kB | 2.78 kB | mean | 3840 |
| <a id="bytes-later-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-later | 95.6 kB | 95 kB | 96.1 kB | mean | 1345 |
| <a id="bytes-later-helper-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-later-helper | 95.6 kB | 95 kB | 96.1 kB | mean | 1345 |
| <a id="bytes-nonce-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-nonce | 40.5 kB | 40.5 kB | 40.5 kB | mean | 1760 |
| <a id="bytes-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-offline | 95.6 kB | 95 kB | 96.1 kB | mean | 1345 |
| <a id="bytes-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-online | 20.2 kB | 19.9 kB | 20.5 kB | mean | 1345 |
| <a id="coordinator-bytes-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-fill | 33 MB | 33 MB | 33 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-key-batch | 564 kB | 564 kB | 564 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-keygen | 597 kB | 597 kB | 597 kB | mean | 2 |
| <a id="coordinator-bytes-later-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-later | 508 kB | 503 kB | 512 kB | mean | 1345 |
| <a id="coordinator-bytes-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-offline | 478 kB | 474 kB | 483 kB | mean | 1345 |
| <a id="coordinator-bytes-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-online | 29.6 kB | 29.2 kB | 29.9 kB | mean | 1345 |
| <a id="cores-used-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cores-used | 2.73 | 2.68 | 2.78 | mean | 1345 |
| <a id="cpu-coordinator-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator | 1.17 ms | 1.17 ms | 1.17 ms | median | 1345 |
| <a id="cpu-coordinator-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-fill | 61.3 ms | 61.1 ms | 61.4 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-key-batch | 1.97 ms | 1.95 ms | 1.99 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-keygen | 1.99 ms | 1.97 ms | 2.01 ms | median | 2 |
| <a id="cpu-coordinator-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-offline | 762 µs | 762 µs | 763 µs | median | 1345 |
| <a id="cpu-coordinator-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-online | 410 µs | 409 µs | 412 µs | median | 1345 |
| <a id="cpu-party-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party | 30.7 ms | 30.6 ms | 30.7 ms | median | 1345 |
| <a id="cpu-party-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-fill | 2.76 s | 2.76 s | 2.77 s | median | 2 |
| <a id="cpu-party-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-key-batch | 10 ms | 10 ms | 10 ms | median | 2 |
| <a id="cpu-party-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-keygen | 11.6 ms | 11.6 ms | 11.6 ms | median | 2 |
| <a id="cpu-party-kit-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-kit | 535 µs | 535 µs | 536 µs | median | 3840 |
| <a id="cpu-party-mean-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean | 29 ms | 29 ms | 29 ms | median | 1345 |
| <a id="cpu-party-mean-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-fill | 2.58 s | 2.57 s | 2.59 s | median | 2 |
| <a id="cpu-party-mean-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-key-batch | 9.74 ms | 9.73 ms | 9.75 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-keygen | 11.2 ms | 11.2 ms | 11.3 ms | median | 2 |
| <a id="cpu-party-mean-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-offline | 28.7 ms | 28.6 ms | 28.7 ms | median | 1345 |
| <a id="cpu-party-mean-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-online | 604 µs | 602 µs | 606 µs | median | 1345 |
| <a id="cpu-party-nonce-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-nonce | 16.2 ms | 16.2 ms | 16.2 ms | median | 1760 |
| <a id="cpu-party-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-offline | 30.7 ms | 30.6 ms | 30.7 ms | median | 1345 |
| <a id="cpu-party-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-online | 625 µs | 623 µs | 627 µs | median | 1345 |
| <a id="in-bytes-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-fill | 6.87 MB | 6.87 MB | 6.87 MB | mean | 2 |
| <a id="in-bytes-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-key-batch | 113 kB | 113 kB | 113 kB | mean | 2 |
| <a id="in-bytes-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-keygen | 119 kB | 119 kB | 119 kB | mean | 2 |
| <a id="in-bytes-later-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-later | 111 kB | 110 kB | 112 kB | mean | 1345 |
| <a id="in-bytes-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-offline | 101 kB | 100 kB | 102 kB | mean | 1345 |
| <a id="in-bytes-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-online | 9.86 kB | 9.75 kB | 9.98 kB | mean | 1345 |
| <a id="kits-used-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>kits-used | 2.31 | 2.3 | 2.31 | mean | 1345 |
| <a id="nonces-used-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>nonces-used | 1.11 | 1.1 | 1.11 | mean | 1345 |
| <a id="rounds-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-fill | 450 | 450 | 450 | mean | 2 |
| <a id="rounds-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-key-batch | 25 | 25 | 25 | mean | 2 |
| <a id="rounds-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-keygen | 29 | 29 | 29 | mean | 2 |
| <a id="rounds-kits-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-kits | 103 | 103 | 103 | mean | 15 |
| <a id="rounds-nonces-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-nonces | 78 | 78 | 78 | mean | 55 |
| <a id="rounds-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-offline | 35 | 35 | 35 | mean | 48 |
| <a id="rounds-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-online | 8.73 | 8.64 | 8.83 | mean | 1345 |
| <a id="rounds-online-p90-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-online-p90 | 15 | 7 | 34 | p90 | 1345 |
| <a id="store-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>store | 120 kB | 120 kB | 120 kB | mean | 2 |
| <a id="store-pool-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>store-pool | 3.39 MB | 3.39 MB | 3.39 MB | mean | 2 |
| <a id="tests-passed-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>tests-passed | 1.01 | 1.01 | 1.02 | mean | 1345 |
| <a id="verify-bytes-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>verify-time | 202 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall | 37.2 ms | 37.2 ms | 37.3 ms | median | 1345 |
| <a id="wall-fill-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-fill | 3.03 s | 3.03 s | 3.03 s | median | 2 |
| <a id="wall-key-batch-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-key-batch | 12.3 ms | 12.3 ms | 12.3 ms | median | 2 |
| <a id="wall-keygen-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-keygen | 13.9 ms | 13.9 ms | 13.9 ms | median | 2 |
| <a id="wall-offline-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-offline | 36.2 ms | 36.1 ms | 36.2 ms | median | 1345 |
| <a id="wall-online-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-online | 1.05 ms | 1.05 ms | 1.06 ms | median | 1345 |
| <a id="wall-online-p90-t3-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-online-p90 | 1.7 ms | 865 µs | 3.94 ms | p90 | 1345 |

<a id="t3-n5-f2-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 3, n = 5, f = 2, stages = 2, batch = 6, nonces = 6, kits = 12, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-first | 489 kB | 479 kB | 562 kB | mean | 16 |
| <a id="wall-first-t3-n5-f2-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-first | 289 ms | 288 ms | 291 ms | median | 16 |

<a id="t3-n5-f2-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes"></a>

## t = 3, n = 5, f = 2, stages = 2, batch = 6, nonces = 6, kits = 12, streams = aes, keygen = run, ahead = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t3-n5-f2-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes"></a>bytes-first | 496 kB | 481 kB | 565 kB | mean | 16 |
| <a id="wall-first-t3-n5-f2-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes"></a>wall-first | 290 ms | 289 ms | 292 ms | median | 16 |

<a id="t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 5, n = 5, f = 2, stages = 2, batch = 128, nonces = 32, kits = 256, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>accept | 0.277 | 0.263 | 0.292 | mean | 1198 |
| <a id="attempts-used-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>attempts-used | 4.63 | 4.44 | 4.84 | mean | 332 |
| <a id="bytes-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-fill | 6.26 MB | 6.26 MB | 6.27 MB | mean | 2 |
| <a id="bytes-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-key-batch | 67.3 kB | 67.3 kB | 67.3 kB | mean | 2 |
| <a id="bytes-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-keygen | 73.8 kB | 73.8 kB | 73.8 kB | mean | 2 |
| <a id="bytes-kit-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-kit | 498 B | 498 B | 498 B | mean | 1024 |
| <a id="bytes-later-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later | 97.6 kB | 95 kB | 100 kB | mean | 332 |
| <a id="bytes-nonce-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-nonce | 31.1 kB | 31.1 kB | 31.1 kB | mean | 640 |
| <a id="bytes-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-offline | 82.2 kB | 80 kB | 84.6 kB | mean | 332 |
| <a id="bytes-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-online | 15.4 kB | 15 kB | 15.9 kB | mean | 332 |
| <a id="coordinator-bytes-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-fill | 33.3 MB | 33.3 MB | 33.3 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-key-batch | 359 kB | 359 kB | 359 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-keygen | 393 kB | 393 kB | 393 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-later | 540 kB | 525 kB | 557 kB | mean | 332 |
| <a id="coordinator-bytes-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-offline | 491 kB | 477 kB | 506 kB | mean | 332 |
| <a id="coordinator-bytes-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-online | 49.5 kB | 48.5 kB | 50.6 kB | mean | 332 |
| <a id="cores-used-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cores-used | 2.8 | 2.7 | 2.92 | mean | 332 |
| <a id="cpu-coordinator-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator | 1.57 ms | 1.56 ms | 1.59 ms | median | 332 |
| <a id="cpu-coordinator-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-fill | 69.8 ms | 68.5 ms | 71.2 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-key-batch | 1.69 ms | 1.65 ms | 1.74 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-keygen | 1.72 ms | 1.68 ms | 1.77 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-offline | 1,000 µs | 989 µs | 1.01 ms | median | 332 |
| <a id="cpu-coordinator-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-online | 575 µs | 567 µs | 582 µs | median | 332 |
| <a id="cpu-party-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party | 31.1 ms | 30.7 ms | 31.5 ms | median | 332 |
| <a id="cpu-party-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-fill | 2.77 s | 2.75 s | 2.79 s | median | 2 |
| <a id="cpu-party-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-key-batch | 8.46 ms | 8.34 ms | 8.57 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-keygen | 10.1 ms | 9.96 ms | 10.2 ms | median | 2 |
| <a id="cpu-party-kit-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-kit | 503 µs | 502 µs | 505 µs | median | 1024 |
| <a id="cpu-party-mean-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean | 30.5 ms | 30.1 ms | 30.8 ms | median | 332 |
| <a id="cpu-party-mean-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-fill | 2.6 s | 2.59 s | 2.62 s | median | 2 |
| <a id="cpu-party-mean-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-key-batch | 8.2 ms | 8.1 ms | 8.3 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-keygen | 9.75 ms | 9.64 ms | 9.85 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-offline | 29.9 ms | 29.5 ms | 30.2 ms | median | 332 |
| <a id="cpu-party-mean-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-online | 612 µs | 602 µs | 622 µs | median | 332 |
| <a id="cpu-party-nonce-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-nonce | 15.9 ms | 15.9 ms | 16 ms | median | 640 |
| <a id="cpu-party-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-offline | 30.5 ms | 30.1 ms | 30.9 ms | median | 332 |
| <a id="cpu-party-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-online | 656 µs | 646 µs | 666 µs | median | 332 |
| <a id="in-bytes-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-fill | 6.91 MB | 6.91 MB | 6.91 MB | mean | 2 |
| <a id="in-bytes-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-key-batch | 71.7 kB | 71.7 kB | 71.7 kB | mean | 2 |
| <a id="in-bytes-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-keygen | 78.5 kB | 78.5 kB | 78.5 kB | mean | 2 |
| <a id="in-bytes-later-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-later | 109 kB | 106 kB | 112 kB | mean | 332 |
| <a id="in-bytes-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-offline | 99.2 kB | 96.4 kB | 102 kB | mean | 332 |
| <a id="in-bytes-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-online | 9.9 kB | 9.7 kB | 10.1 kB | mean | 332 |
| <a id="kits-used-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>kits-used | 2.01 | 2 | 2.03 | mean | 332 |
| <a id="nonces-used-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>nonces-used | 1.11 | 1.1 | 1.13 | mean | 332 |
| <a id="rounds-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-fill | 445 | 445 | 445 | mean | 2 |
| <a id="rounds-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-key-batch | 25 | 25 | 25 | mean | 2 |
| <a id="rounds-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-keygen | 29 | 29 | 29 | mean | 2 |
| <a id="rounds-kits-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-kits | 102 | 102 | 102 | mean | 4 |
| <a id="rounds-nonces-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-nonces | 77 | 77 | 77 | mean | 20 |
| <a id="rounds-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-offline | 35 | 35 | 35 | mean | 12 |
| <a id="rounds-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online | 7.73 | 7.54 | 7.95 | mean | 332 |
| <a id="rounds-online-p90-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online-p90 | 14 | 6 | 33 | p90 | 332 |
| <a id="store-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store | 25.6 kB | 25.6 kB | 25.6 kB | mean | 2 |
| <a id="store-pool-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store-pool | 3.51 MB | 3.51 MB | 3.51 MB | mean | 2 |
| <a id="tests-passed-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>tests-passed | 1.02 | 1.01 | 1.03 | mean | 332 |
| <a id="verify-bytes-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall | 37.2 ms | 36.7 ms | 37.7 ms | median | 332 |
| <a id="wall-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-fill | 2.99 s | 2.98 s | 2.99 s | median | 2 |
| <a id="wall-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-key-batch | 10.4 ms | 10.1 ms | 10.6 ms | median | 2 |
| <a id="wall-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-keygen | 12.1 ms | 11.8 ms | 12.3 ms | median | 2 |
| <a id="wall-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-offline | 36 ms | 35.5 ms | 36.4 ms | median | 332 |
| <a id="wall-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online | 1.25 ms | 1.24 ms | 1.27 ms | median | 332 |
| <a id="wall-online-p90-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online-p90 | 2.27 ms | 965 µs | 5.16 ms | p90 | 332 |

<a id="t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>

## t = 5, n = 5, f = 2, stages = 2, batch = 128, nonces = 32, kits = 256, streams = aes, keygen = run, ahead = yes

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>accept | 0.264 | 0.257 | 0.272 | mean | 1214 |
| <a id="attempts-used-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>attempts-used | 4.78 | 4.68 | 4.89 | mean | 321 |
| <a id="bytes-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-fill | 6.26 MB | 6.26 MB | 6.26 MB | mean | 2 |
| <a id="bytes-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-key-batch | 66.8 kB | 66.8 kB | 66.8 kB | mean | 2 |
| <a id="bytes-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-keygen | 73.4 kB | 73.4 kB | 73.4 kB | mean | 2 |
| <a id="bytes-kit-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-kit | 498 B | 498 B | 498 B | mean | 1024 |
| <a id="bytes-later-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-later | 97.2 kB | 95.8 kB | 98.6 kB | mean | 321 |
| <a id="bytes-nonce-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-nonce | 31.1 kB | 31.1 kB | 31.1 kB | mean | 640 |
| <a id="bytes-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-offline | 82.9 kB | 81.7 kB | 84 kB | mean | 321 |
| <a id="bytes-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-online | 14.3 kB | 14.1 kB | 14.6 kB | mean | 321 |
| <a id="coordinator-bytes-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-fill | 33.3 MB | 33.3 MB | 33.3 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-key-batch | 359 kB | 359 kB | 359 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-keygen | 393 kB | 393 kB | 393 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-later | 547 kB | 539 kB | 556 kB | mean | 321 |
| <a id="coordinator-bytes-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-offline | 497 kB | 489 kB | 505 kB | mean | 321 |
| <a id="coordinator-bytes-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-online | 50.2 kB | 49.4 kB | 51.1 kB | mean | 321 |
| <a id="cores-used-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cores-used | 2.89 | 2.83 | 2.96 | mean | 321 |
| <a id="cpu-coordinator-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator | 1.17 ms | 1.17 ms | 1.18 ms | median | 321 |
| <a id="cpu-coordinator-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-fill | 58.9 ms | 58.6 ms | 59.2 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-key-batch | 1.53 ms | 1.51 ms | 1.55 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-keygen | 1.56 ms | 1.54 ms | 1.58 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-offline | 749 µs | 745 µs | 753 µs | median | 321 |
| <a id="cpu-coordinator-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-online | 425 µs | 421 µs | 429 µs | median | 321 |
| <a id="cpu-party-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party | 31.1 ms | 31 ms | 31.1 ms | median | 321 |
| <a id="cpu-party-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-fill | 2.8 s | 2.8 s | 2.8 s | median | 2 |
| <a id="cpu-party-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-key-batch | 8.14 ms | 8.04 ms | 8.23 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-keygen | 9.74 ms | 9.63 ms | 9.85 ms | median | 2 |
| <a id="cpu-party-kit-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-kit | 518 µs | 515 µs | 522 µs | median | 1024 |
| <a id="cpu-party-mean-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean | 30.3 ms | 30.2 ms | 30.4 ms | median | 321 |
| <a id="cpu-party-mean-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-fill | 2.62 s | 2.61 s | 2.63 s | median | 2 |
| <a id="cpu-party-mean-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-key-batch | 7.77 ms | 7.72 ms | 7.83 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-keygen | 9.27 ms | 9.21 ms | 9.33 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-offline | 29.8 ms | 29.6 ms | 29.9 ms | median | 321 |
| <a id="cpu-party-mean-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-online | 515 µs | 515 µs | 516 µs | median | 321 |
| <a id="cpu-party-nonce-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-nonce | 15.9 ms | 15.8 ms | 15.9 ms | median | 640 |
| <a id="cpu-party-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-offline | 30.6 ms | 30.5 ms | 30.6 ms | median | 321 |
| <a id="cpu-party-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-online | 555 µs | 553 µs | 557 µs | median | 321 |
| <a id="in-bytes-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-fill | 6.91 MB | 6.91 MB | 6.91 MB | mean | 2 |
| <a id="in-bytes-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-key-batch | 71.7 kB | 71.7 kB | 71.7 kB | mean | 2 |
| <a id="in-bytes-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-keygen | 78.5 kB | 78.5 kB | 78.5 kB | mean | 2 |
| <a id="in-bytes-later-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-later | 111 kB | 109 kB | 112 kB | mean | 321 |
| <a id="in-bytes-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-offline | 101 kB | 99 kB | 102 kB | mean | 321 |
| <a id="in-bytes-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-online | 10 kB | 9.88 kB | 10.2 kB | mean | 321 |
| <a id="kits-used-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>kits-used | 2.04 | 2.01 | 2.08 | mean | 321 |
| <a id="nonces-used-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>nonces-used | 1.08 | 1.08 | 1.09 | mean | 321 |
| <a id="rounds-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-fill | 445 | 445 | 445 | mean | 2 |
| <a id="rounds-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-key-batch | 25 | 25 | 25 | mean | 2 |
| <a id="rounds-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-keygen | 29 | 29 | 29 | mean | 2 |
| <a id="rounds-kits-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-kits | 102 | 102 | 102 | mean | 4 |
| <a id="rounds-nonces-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-nonces | 77 | 77 | 77 | mean | 20 |
| <a id="rounds-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-offline | 35 | 35 | 35 | mean | 12 |
| <a id="rounds-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-online | 7.93 | 7.79 | 8.07 | mean | 321 |
| <a id="rounds-online-p90-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-online-p90 | 14 | 7 | 26 | p90 | 321 |
| <a id="store-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>store | 25.2 kB | 25.2 kB | 25.2 kB | mean | 2 |
| <a id="store-pool-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>store-pool | 3.5 MB | 3.49 MB | 3.51 MB | mean | 2 |
| <a id="tests-passed-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>tests-passed | 1.02 | 1.01 | 1.02 | mean | 321 |
| <a id="verify-bytes-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>verify-time | 201 µs | 200 µs | 202 µs | median | 992 |
| <a id="wall-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall | 36.9 ms | 36.7 ms | 37.1 ms | median | 321 |
| <a id="wall-fill-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-fill | 3.05 s | 3.04 s | 3.06 s | median | 2 |
| <a id="wall-key-batch-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-key-batch | 9.76 ms | 9.63 ms | 9.88 ms | median | 2 |
| <a id="wall-keygen-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-keygen | 11.4 ms | 11.3 ms | 11.5 ms | median | 2 |
| <a id="wall-offline-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-offline | 35.9 ms | 35.7 ms | 36.1 ms | median | 321 |
| <a id="wall-online-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-online | 1.03 ms | 1.02 ms | 1.04 ms | median | 321 |
| <a id="wall-online-p90-t5-n5-f2-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-online-p90 | 1.64 ms | 851 µs | 14.1 ms | p90 | 321 |

<a id="t5-n5-f2-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 5, n = 5, f = 2, stages = 2, batch = 6, nonces = 6, kits = 4, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n5-f2-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-first | 490 kB | 411 kB | 828 kB | mean | 16 |
| <a id="wall-first-t5-n5-f2-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-first | 302 ms | 298 ms | 316 ms | median | 16 |

<a id="t5-n5-f2-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes"></a>

## t = 5, n = 5, f = 2, stages = 2, batch = 6, nonces = 6, kits = 4, streams = aes, keygen = run, ahead = yes

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n5-f2-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes"></a>bytes-first | 418 kB | 408 kB | 473 kB | mean | 16 |
| <a id="wall-first-t5-n5-f2-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes"></a>wall-first | 304 ms | 287 ms | 305 ms | median | 16 |

<a id="t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>

## t = 5, n = 7, f = 2, stages = 2, batch = 128, nonces = 36, kits = 256, streams = aes, keygen = run, ahead = yes, guards = yes, slots = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>accept | 0.281 | 0.264 | 0.299 | mean | 1597 |
| <a id="attempts-used-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>attempts-used | 4.56 | 4.34 | 4.81 | mean | 449 |
| <a id="bytes-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>bytes-fill | 2.55 MB | 2.55 MB | 2.55 MB | mean | 2 |
| <a id="bytes-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>bytes-key-batch | 48.4 kB | 48.4 kB | 48.4 kB | mean | 2 |
| <a id="bytes-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>bytes-keygen | 58.5 kB | 58.5 kB | 58.5 kB | mean | 2 |
| <a id="bytes-kit-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>bytes-kit | 174 B | 174 B | 174 B | mean | 1024 |
| <a id="bytes-later-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>bytes-later | 45.5 kB | 44 kB | 47.3 kB | mean | 449 |
| <a id="bytes-later-helper-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>bytes-later-helper | 35.2 kB | 33.9 kB | 36.7 kB | mean | 449 |
| <a id="bytes-nonce-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>bytes-nonce | 10.4 kB | 10.4 kB | 10.4 kB | mean | 792 |
| <a id="bytes-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>bytes-offline | 35.2 kB | 33.9 kB | 36.7 kB | mean | 449 |
| <a id="bytes-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>bytes-online | 15.1 kB | 14.5 kB | 15.7 kB | mean | 449 |
| <a id="coordinator-bytes-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>coordinator-bytes-fill | 48.9 MB | 48.9 MB | 48.9 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>coordinator-bytes-key-batch | 475 kB | 475 kB | 475 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>coordinator-bytes-keygen | 548 kB | 548 kB | 548 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>coordinator-bytes-later | 718 kB | 693 kB | 747 kB | mean | 449 |
| <a id="coordinator-bytes-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>coordinator-bytes-offline | 670 kB | 646 kB | 697 kB | mean | 449 |
| <a id="coordinator-bytes-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>coordinator-bytes-online | 48 kB | 46.3 kB | 50 kB | mean | 449 |
| <a id="cores-used-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cores-used | 2.72 | 2.58 | 2.89 | mean | 449 |
| <a id="cpu-coordinator-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-coordinator | 1.89 ms | 1.86 ms | 1.93 ms | median | 449 |
| <a id="cpu-coordinator-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-coordinator-fill | 104 ms | 104 ms | 105 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-coordinator-key-batch | 1.98 ms | 1.95 ms | 2 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-coordinator-keygen | 2.04 ms | 2.01 ms | 2.07 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-coordinator-offline | 1.33 ms | 1.31 ms | 1.35 ms | median | 449 |
| <a id="cpu-coordinator-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-coordinator-online | 564 µs | 551 µs | 578 µs | median | 449 |
| <a id="cpu-party-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party | 11.8 ms | 11.5 ms | 12.1 ms | median | 449 |
| <a id="cpu-party-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-fill | 746 ms | 744 ms | 749 ms | median | 2 |
| <a id="cpu-party-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-key-batch | 6.97 ms | 6.97 ms | 6.97 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-keygen | 9.38 ms | 9.36 ms | 9.4 ms | median | 2 |
| <a id="cpu-party-kit-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-kit | 113 µs | 113 µs | 114 µs | median | 1024 |
| <a id="cpu-party-mean-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-mean | 10.2 ms | 10 ms | 10.4 ms | median | 449 |
| <a id="cpu-party-mean-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-mean-fill | 602 ms | 601 ms | 602 ms | median | 2 |
| <a id="cpu-party-mean-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-mean-key-batch | 6.69 ms | 6.67 ms | 6.7 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-mean-keygen | 8.97 ms | 8.96 ms | 8.98 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-mean-offline | 9.78 ms | 9.56 ms | 9.99 ms | median | 449 |
| <a id="cpu-party-mean-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-mean-online | 620 µs | 608 µs | 632 µs | median | 449 |
| <a id="cpu-party-nonce-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-nonce | 1.89 ms | 1.89 ms | 1.89 ms | median | 792 |
| <a id="cpu-party-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-offline | 11.8 ms | 11.5 ms | 12.1 ms | median | 449 |
| <a id="cpu-party-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>cpu-party-online | 666 µs | 652 µs | 679 µs | median | 449 |
| <a id="in-bytes-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>in-bytes-fill | 7.17 MB | 7.17 MB | 7.17 MB | mean | 2 |
| <a id="in-bytes-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>in-bytes-key-batch | 67.8 kB | 67.8 kB | 67.8 kB | mean | 2 |
| <a id="in-bytes-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>in-bytes-keygen | 78.3 kB | 78.3 kB | 78.3 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>in-bytes-later | 109 kB | 105 kB | 114 kB | mean | 449 |
| <a id="in-bytes-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>in-bytes-offline | 99.8 kB | 96.2 kB | 104 kB | mean | 449 |
| <a id="in-bytes-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>in-bytes-online | 9.61 kB | 9.26 kB | 10 kB | mean | 449 |
| <a id="kits-used-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>kits-used | 1.92 | 1.84 | 2.01 | mean | 449 |
| <a id="nonces-used-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>nonces-used | 1.09 | 1.09 | 1.1 | mean | 449 |
| <a id="rounds-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>rounds-fill | 393 | 393 | 393 | mean | 2 |
| <a id="rounds-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>rounds-key-batch | 19 | 19 | 19 | mean | 2 |
| <a id="rounds-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>rounds-keygen | 23 | 23 | 23 | mean | 2 |
| <a id="rounds-kits-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>rounds-kits | 95 | 95 | 95 | mean | 4 |
| <a id="rounds-nonces-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>rounds-nonces | 68 | 68 | 68 | mean | 22 |
| <a id="rounds-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>rounds-offline | 26 | 26 | 26 | mean | 16 |
| <a id="rounds-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>rounds-online | 7.59 | 7.29 | 7.91 | mean | 449 |
| <a id="rounds-online-p90-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>rounds-online-p90 | 13.2 | 6 | 37 | p90 | 449 |
| <a id="store-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>store | 48.2 kB | 48.2 kB | 48.2 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>store-pool | 3.58 MB | 3.58 MB | 3.58 MB | mean | 2 |
| <a id="tests-passed-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>tests-passed | 1.01 | 1.01 | 1.01 | mean | 449 |
| <a id="verify-bytes-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="wall-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>wall | 18 ms | 17.6 ms | 18.4 ms | median | 449 |
| <a id="wall-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>wall-fill | 979 ms | 976 ms | 981 ms | median | 2 |
| <a id="wall-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>wall-key-batch | 9.12 ms | 9.1 ms | 9.14 ms | median | 2 |
| <a id="wall-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>wall-keygen | 11.6 ms | 11.6 ms | 11.6 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>wall-offline | 16.7 ms | 16.3 ms | 17.1 ms | median | 449 |
| <a id="wall-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>wall-online | 1.25 ms | 1.23 ms | 1.28 ms | median | 449 |
| <a id="wall-online-p90-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>wall-online-p90 | 2.18 ms | 1.03 ms | 5.73 ms | p90 | 449 |

<a id="t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>

## t = 5, n = 7, f = 2, stages = 2, batch = 128, nonces = 36, kits = 256, streams = aes, keygen = run, ahead = yes, slots = 3

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>accept | 0.283 | 0.283 | 0.283 | mean | 1589 |
| <a id="attempts-used-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>attempts-used | 4.55 | 4.55 | 4.55 | mean | 450 |
| <a id="bytes-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-fill | 2.55 MB | 2.55 MB | 2.55 MB | mean | 2 |
| <a id="bytes-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-key-batch | 46.3 kB | 46.3 kB | 46.3 kB | mean | 2 |
| <a id="bytes-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-keygen | 56.4 kB | 56.4 kB | 56.4 kB | mean | 2 |
| <a id="bytes-kit-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-kit | 106 B | 106 B | 106 B | mean | 1024 |
| <a id="bytes-later-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-later | 43.4 kB | 43.4 kB | 43.5 kB | mean | 450 |
| <a id="bytes-later-helper-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-later-helper | 35 kB | 35 kB | 35 kB | mean | 450 |
| <a id="bytes-nonce-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-nonce | 10 kB | 10 kB | 10 kB | mean | 792 |
| <a id="bytes-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-offline | 35 kB | 35 kB | 35 kB | mean | 450 |
| <a id="bytes-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-online | 13.7 kB | 13.7 kB | 13.7 kB | mean | 450 |
| <a id="coordinator-bytes-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>coordinator-bytes-fill | 48.9 MB | 48.9 MB | 48.9 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>coordinator-bytes-key-batch | 475 kB | 475 kB | 475 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>coordinator-bytes-keygen | 548 kB | 548 kB | 548 kB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>coordinator-bytes-later | 714 kB | 714 kB | 714 kB | mean | 450 |
| <a id="coordinator-bytes-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>coordinator-bytes-offline | 667 kB | 667 kB | 667 kB | mean | 450 |
| <a id="coordinator-bytes-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>coordinator-bytes-online | 47.7 kB | 47.6 kB | 47.7 kB | mean | 450 |
| <a id="cores-used-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cores-used | 2.69 | 2.68 | 2.7 | mean | 450 |
| <a id="cpu-coordinator-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-coordinator | 1.36 ms | 1.36 ms | 1.36 ms | median | 450 |
| <a id="cpu-coordinator-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-coordinator-fill | 79.4 ms | 79.4 ms | 79.5 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-coordinator-key-batch | 1.37 ms | 1.35 ms | 1.38 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-coordinator-keygen | 1.42 ms | 1.41 ms | 1.43 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-coordinator-offline | 954 µs | 951 µs | 956 µs | median | 450 |
| <a id="cpu-coordinator-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-coordinator-online | 409 µs | 408 µs | 409 µs | median | 450 |
| <a id="cpu-party-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party | 11.5 ms | 11.5 ms | 11.5 ms | median | 450 |
| <a id="cpu-party-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-fill | 750 ms | 750 ms | 751 ms | median | 2 |
| <a id="cpu-party-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-key-batch | 6.29 ms | 6.27 ms | 6.32 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-keygen | 8.58 ms | 8.55 ms | 8.61 ms | median | 2 |
| <a id="cpu-party-kit-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-kit | 110 µs | 109 µs | 111 µs | median | 1024 |
| <a id="cpu-party-mean-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-mean | 9.97 ms | 9.97 ms | 9.97 ms | median | 450 |
| <a id="cpu-party-mean-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-mean-fill | 596 ms | 595 ms | 597 ms | median | 2 |
| <a id="cpu-party-mean-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-mean-key-batch | 6.03 ms | 6.01 ms | 6.06 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-mean-keygen | 8.23 ms | 8.2 ms | 8.26 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-mean-offline | 9.61 ms | 9.6 ms | 9.61 ms | median | 450 |
| <a id="cpu-party-mean-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-mean-online | 506 µs | 506 µs | 506 µs | median | 450 |
| <a id="cpu-party-nonce-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-nonce | 1.86 ms | 1.86 ms | 1.86 ms | median | 792 |
| <a id="cpu-party-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-offline | 11.5 ms | 11.5 ms | 11.5 ms | median | 450 |
| <a id="cpu-party-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>cpu-party-online | 548 µs | 548 µs | 548 µs | median | 450 |
| <a id="in-bytes-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>in-bytes-fill | 7.17 MB | 7.17 MB | 7.17 MB | mean | 2 |
| <a id="in-bytes-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>in-bytes-key-batch | 67.8 kB | 67.8 kB | 67.8 kB | mean | 2 |
| <a id="in-bytes-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>in-bytes-keygen | 78.3 kB | 78.3 kB | 78.3 kB | mean | 2 |
| <a id="in-bytes-later-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>in-bytes-later | 109 kB | 109 kB | 109 kB | mean | 450 |
| <a id="in-bytes-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>in-bytes-offline | 99.2 kB | 99.2 kB | 99.2 kB | mean | 450 |
| <a id="in-bytes-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>in-bytes-online | 9.53 kB | 9.52 kB | 9.54 kB | mean | 450 |
| <a id="kits-used-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>kits-used | 1.9 | 1.89 | 1.9 | mean | 450 |
| <a id="nonces-used-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>nonces-used | 1.1 | 1.09 | 1.1 | mean | 450 |
| <a id="rounds-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-fill | 393 | 393 | 393 | mean | 2 |
| <a id="rounds-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-key-batch | 19 | 19 | 19 | mean | 2 |
| <a id="rounds-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-keygen | 23 | 23 | 23 | mean | 2 |
| <a id="rounds-kits-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-kits | 95 | 95 | 95 | mean | 4 |
| <a id="rounds-nonces-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-nonces | 68 | 68 | 68 | mean | 22 |
| <a id="rounds-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-offline | 26 | 26 | 26 | mean | 16 |
| <a id="rounds-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-online | 7.52 | 7.51 | 7.54 | mean | 450 |
| <a id="rounds-online-p90-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>rounds-online-p90 | 13 | 6 | 38 | p90 | 450 |
| <a id="store-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>store | 47.7 kB | 47.7 kB | 47.7 kB | mean | 2 |
| <a id="store-pool-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>store-pool | 3.58 MB | 3.58 MB | 3.58 MB | mean | 2 |
| <a id="tests-passed-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>tests-passed | 1 | 1 | 1.01 | mean | 450 |
| <a id="verify-bytes-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="wall-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>wall | 17.2 ms | 17.2 ms | 17.2 ms | median | 450 |
| <a id="wall-fill-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-fill | 951 ms | 949 ms | 953 ms | median | 2 |
| <a id="wall-key-batch-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-key-batch | 7.81 ms | 7.78 ms | 7.84 ms | median | 2 |
| <a id="wall-keygen-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-keygen | 10.2 ms | 10.1 ms | 10.2 ms | median | 2 |
| <a id="wall-offline-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-offline | 16.2 ms | 16.2 ms | 16.2 ms | median | 450 |
| <a id="wall-online-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-online | 976 µs | 975 µs | 976 µs | median | 450 |
| <a id="wall-online-p90-t5-n7-f2-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-online-p90 | 1.57 ms | 794 µs | 4.66 ms | p90 | 450 |

<a id="t5-n7-f2-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>

## t = 5, n = 7, f = 2, stages = 2, batch = 6, nonces = 6, kits = 4, streams = aes, keygen = run, ahead = yes, guards = yes, slots = 3

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>bytes-first | 157 kB | 147 kB | 275 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-guards-yes-slots3"></a>wall-first | 91 ms | 90.7 ms | 91.5 ms | median | 16 |

<a id="t5-n7-f2-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-slots3"></a>

## t = 5, n = 7, f = 2, stages = 2, batch = 6, nonces = 6, kits = 4, streams = aes, keygen = run, ahead = yes, slots = 3

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n7-f2-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-slots3"></a>bytes-first | 149 kB | 134 kB | 297 kB | mean | 16 |
| <a id="wall-first-t5-n7-f2-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-slots3"></a>wall-first | 85.4 ms | 84.4 ms | 86 ms | median | 16 |

<a id="t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 5, n = 9, f = 4, stages = 2, batch = 128, nonces = 32, kits = 256, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>accept | 0.273 | 0.27 | 0.276 | mean | 4815 |
| <a id="attempts-used-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>attempts-used | 4.67 | 4.64 | 4.7 | mean | 1315 |
| <a id="bytes-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-fill | 8.03 MB | 8.03 MB | 8.03 MB | mean | 2 |
| <a id="bytes-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-key-batch | 142 kB | 142 kB | 142 kB | mean | 2 |
| <a id="bytes-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-keygen | 156 kB | 156 kB | 156 kB | mean | 2 |
| <a id="bytes-kit-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-kit | 2.93 kB | 2.93 kB | 2.93 kB | mean | 3584 |
| <a id="bytes-later-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later | 116 kB | 116 kB | 117 kB | mean | 1315 |
| <a id="bytes-later-helper-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-later-helper | 102 kB | 102 kB | 103 kB | mean | 1315 |
| <a id="bytes-nonce-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-nonce | 40.5 kB | 40.5 kB | 40.5 kB | mean | 1760 |
| <a id="bytes-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-offline | 102 kB | 102 kB | 103 kB | mean | 1315 |
| <a id="bytes-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-online | 21 kB | 20.9 kB | 21.1 kB | mean | 1315 |
| <a id="coordinator-bytes-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-fill | 72 MB | 72 MB | 72 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-key-batch | 1.31 MB | 1.31 MB | 1.31 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-keygen | 1.44 MB | 1.44 MB | 1.44 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-later | 1.22 MB | 1.21 MB | 1.23 MB | mean | 1315 |
| <a id="coordinator-bytes-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-offline | 1.17 MB | 1.16 MB | 1.17 MB | mean | 1315 |
| <a id="coordinator-bytes-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>coordinator-bytes-online | 50.1 kB | 50 kB | 50.3 kB | mean | 1315 |
| <a id="cores-used-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cores-used | 2.8 | 2.78 | 2.81 | mean | 1315 |
| <a id="cpu-coordinator-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator | 2.03 ms | 2 ms | 2.06 ms | median | 1315 |
| <a id="cpu-coordinator-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-fill | 108 ms | 107 ms | 110 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-key-batch | 4.84 ms | 4.84 ms | 4.85 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-keygen | 4.93 ms | 4.92 ms | 4.94 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-offline | 1.52 ms | 1.49 ms | 1.55 ms | median | 1315 |
| <a id="cpu-coordinator-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-coordinator-online | 506 µs | 503 µs | 510 µs | median | 1315 |
| <a id="cpu-party-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party | 36.4 ms | 36.2 ms | 36.7 ms | median | 1315 |
| <a id="cpu-party-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-fill | 3.02 s | 3 s | 3.04 s | median | 2 |
| <a id="cpu-party-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-key-batch | 18.6 ms | 18.6 ms | 18.6 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-keygen | 21.6 ms | 21.6 ms | 21.6 ms | median | 2 |
| <a id="cpu-party-kit-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-kit | 594 µs | 592 µs | 595 µs | median | 3584 |
| <a id="cpu-party-mean-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean | 34 ms | 33.9 ms | 34.1 ms | median | 1315 |
| <a id="cpu-party-mean-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-fill | 2.88 s | 2.87 s | 2.88 s | median | 2 |
| <a id="cpu-party-mean-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-key-batch | 18.3 ms | 18.2 ms | 18.3 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-keygen | 21.3 ms | 21.3 ms | 21.4 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-offline | 33.5 ms | 33.4 ms | 33.6 ms | median | 1315 |
| <a id="cpu-party-mean-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-mean-online | 941 µs | 937 µs | 945 µs | median | 1315 |
| <a id="cpu-party-nonce-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-nonce | 17.5 ms | 17.3 ms | 17.6 ms | median | 1760 |
| <a id="cpu-party-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-offline | 35.5 ms | 35.3 ms | 35.7 ms | median | 1315 |
| <a id="cpu-party-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>cpu-party-online | 986 µs | 977 µs | 995 µs | median | 1315 |
| <a id="in-bytes-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-fill | 8 MB | 8 MB | 8 MB | mean | 2 |
| <a id="in-bytes-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-key-batch | 146 kB | 146 kB | 146 kB | mean | 2 |
| <a id="in-bytes-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-keygen | 161 kB | 161 kB | 161 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-later | 140 kB | 139 kB | 141 kB | mean | 1315 |
| <a id="in-bytes-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-offline | 130 kB | 129 kB | 131 kB | mean | 1315 |
| <a id="in-bytes-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>in-bytes-online | 10 kB | 10 kB | 10.1 kB | mean | 1315 |
| <a id="kits-used-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>kits-used | 2.3 | 2.25 | 2.35 | mean | 1315 |
| <a id="nonces-used-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>nonces-used | 1.12 | 1.12 | 1.12 | mean | 1315 |
| <a id="rounds-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-fill | 451 | 451 | 451 | mean | 2 |
| <a id="rounds-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-key-batch | 25 | 25 | 25 | mean | 2 |
| <a id="rounds-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-keygen | 29 | 29 | 29 | mean | 2 |
| <a id="rounds-kits-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-kits | 103 | 103 | 103 | mean | 14 |
| <a id="rounds-nonces-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-nonces | 78 | 78 | 78 | mean | 55 |
| <a id="rounds-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-offline | 35 | 35 | 35 | mean | 48 |
| <a id="rounds-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online | 8.88 | 8.84 | 8.92 | mean | 1315 |
| <a id="rounds-online-p90-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>rounds-online-p90 | 15 | 7 | 42 | p90 | 1315 |
| <a id="store-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store | 191 kB | 191 kB | 191 kB | mean | 2 |
| <a id="store-pool-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>store-pool | 3.67 MB | 3.67 MB | 3.67 MB | mean | 2 |
| <a id="tests-passed-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>tests-passed | 1.01 | 1.01 | 1.02 | mean | 1315 |
| <a id="verify-bytes-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall | 41.3 ms | 41 ms | 41.5 ms | median | 1315 |
| <a id="wall-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-fill | 3.4 s | 3.34 s | 3.46 s | median | 2 |
| <a id="wall-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-key-batch | 24.2 ms | 24.1 ms | 24.2 ms | median | 2 |
| <a id="wall-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-keygen | 27.5 ms | 27.5 ms | 27.5 ms | median | 2 |
| <a id="wall-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-offline | 39.7 ms | 39.5 ms | 40 ms | median | 1315 |
| <a id="wall-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online | 1.53 ms | 1.52 ms | 1.54 ms | median | 1315 |
| <a id="wall-online-p90-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-online-p90 | 2.46 ms | 1.25 ms | 15 ms | p90 | 1315 |

<a id="t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>

## t = 5, n = 9, f = 4, stages = 2, batch = 128, nonces = 32, kits = 256, streams = aes, keygen = run, ahead = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>accept | 0.274 | 0.265 | 0.284 | mean | 4806 |
| <a id="attempts-used-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>attempts-used | 4.66 | 4.54 | 4.79 | mean | 1319 |
| <a id="bytes-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-fill | 8.03 MB | 8.03 MB | 8.03 MB | mean | 2 |
| <a id="bytes-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-key-batch | 141 kB | 141 kB | 141 kB | mean | 2 |
| <a id="bytes-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-keygen | 155 kB | 155 kB | 155 kB | mean | 2 |
| <a id="bytes-kit-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-kit | 2.93 kB | 2.93 kB | 2.93 kB | mean | 3840 |
| <a id="bytes-later-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-later | 116 kB | 115 kB | 118 kB | mean | 1319 |
| <a id="bytes-later-helper-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-later-helper | 102 kB | 101 kB | 103 kB | mean | 1319 |
| <a id="bytes-nonce-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-nonce | 40.6 kB | 40.6 kB | 40.6 kB | mean | 1760 |
| <a id="bytes-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-offline | 102 kB | 101 kB | 103 kB | mean | 1319 |
| <a id="bytes-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>bytes-online | 21 kB | 20.7 kB | 21.4 kB | mean | 1319 |
| <a id="coordinator-bytes-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-fill | 72 MB | 72 MB | 72 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-key-batch | 1.31 MB | 1.31 MB | 1.31 MB | mean | 2 |
| <a id="coordinator-bytes-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-keygen | 1.44 MB | 1.44 MB | 1.44 MB | mean | 2 |
| <a id="coordinator-bytes-later-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-later | 1.22 MB | 1.2 MB | 1.24 MB | mean | 1319 |
| <a id="coordinator-bytes-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-offline | 1.17 MB | 1.15 MB | 1.19 MB | mean | 1319 |
| <a id="coordinator-bytes-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>coordinator-bytes-online | 50.4 kB | 49.9 kB | 51 kB | mean | 1319 |
| <a id="cores-used-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cores-used | 2.81 | 2.74 | 2.87 | mean | 1319 |
| <a id="cpu-coordinator-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator | 1.76 ms | 1.75 ms | 1.77 ms | median | 1319 |
| <a id="cpu-coordinator-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-fill | 94.9 ms | 94.8 ms | 95 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-key-batch | 3.56 ms | 3.55 ms | 3.57 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-keygen | 3.66 ms | 3.65 ms | 3.67 ms | median | 2 |
| <a id="cpu-coordinator-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-offline | 1.25 ms | 1.24 ms | 1.26 ms | median | 1319 |
| <a id="cpu-coordinator-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-coordinator-online | 511 µs | 508 µs | 513 µs | median | 1319 |
| <a id="cpu-party-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party | 35.6 ms | 35.5 ms | 35.7 ms | median | 1319 |
| <a id="cpu-party-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-fill | 2.95 s | 2.95 s | 2.95 s | median | 2 |
| <a id="cpu-party-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-key-batch | 16.2 ms | 16.2 ms | 16.2 ms | median | 2 |
| <a id="cpu-party-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-keygen | 19.1 ms | 19.1 ms | 19.1 ms | median | 2 |
| <a id="cpu-party-kit-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-kit | 595 µs | 594 µs | 596 µs | median | 3840 |
| <a id="cpu-party-mean-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean | 33.7 ms | 33.6 ms | 33.8 ms | median | 1319 |
| <a id="cpu-party-mean-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-fill | 2.84 s | 2.84 s | 2.84 s | median | 2 |
| <a id="cpu-party-mean-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-key-batch | 16 ms | 16 ms | 16 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-keygen | 19 ms | 19 ms | 19 ms | median | 2 |
| <a id="cpu-party-mean-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-offline | 33.2 ms | 33.1 ms | 33.3 ms | median | 1319 |
| <a id="cpu-party-mean-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-mean-online | 929 µs | 926 µs | 933 µs | median | 1319 |
| <a id="cpu-party-nonce-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-nonce | 16.9 ms | 16.8 ms | 16.9 ms | median | 1760 |
| <a id="cpu-party-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-offline | 34.6 ms | 34.5 ms | 34.8 ms | median | 1319 |
| <a id="cpu-party-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>cpu-party-online | 965 µs | 961 µs | 969 µs | median | 1319 |
| <a id="in-bytes-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-fill | 8 MB | 8 MB | 8 MB | mean | 2 |
| <a id="in-bytes-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-key-batch | 146 kB | 146 kB | 146 kB | mean | 2 |
| <a id="in-bytes-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-keygen | 161 kB | 161 kB | 161 kB | mean | 2 |
| <a id="in-bytes-later-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-later | 140 kB | 138 kB | 142 kB | mean | 1319 |
| <a id="in-bytes-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-offline | 130 kB | 128 kB | 132 kB | mean | 1319 |
| <a id="in-bytes-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>in-bytes-online | 10.1 kB | 9.97 kB | 10.2 kB | mean | 1319 |
| <a id="kits-used-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>kits-used | 2.32 | 2.24 | 2.41 | mean | 1319 |
| <a id="nonces-used-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>nonces-used | 1.12 | 1.12 | 1.12 | mean | 1319 |
| <a id="rounds-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-fill | 451 | 451 | 451 | mean | 2 |
| <a id="rounds-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-key-batch | 25 | 25 | 25 | mean | 2 |
| <a id="rounds-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-keygen | 29 | 29 | 29 | mean | 2 |
| <a id="rounds-kits-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-kits | 103 | 103 | 103 | mean | 15 |
| <a id="rounds-nonces-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-nonces | 78 | 78 | 78 | mean | 55 |
| <a id="rounds-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-offline | 35 | 35 | 35 | mean | 48 |
| <a id="rounds-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-online | 8.89 | 8.76 | 9.03 | mean | 1319 |
| <a id="rounds-online-p90-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>rounds-online-p90 | 16 | 7 | 32 | p90 | 1319 |
| <a id="store-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>store | 191 kB | 191 kB | 191 kB | mean | 2 |
| <a id="store-pool-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>store-pool | 3.67 MB | 3.67 MB | 3.67 MB | mean | 2 |
| <a id="tests-passed-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>tests-passed | 1.01 | 1.01 | 1.01 | mean | 1319 |
| <a id="verify-bytes-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall | 40.1 ms | 40 ms | 40.3 ms | median | 1319 |
| <a id="wall-fill-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-fill | 3.26 s | 3.25 s | 3.27 s | median | 2 |
| <a id="wall-key-batch-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-key-batch | 20.5 ms | 20.5 ms | 20.5 ms | median | 2 |
| <a id="wall-keygen-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-keygen | 23.7 ms | 23.6 ms | 23.7 ms | median | 2 |
| <a id="wall-offline-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-offline | 38.6 ms | 38.5 ms | 38.7 ms | median | 1319 |
| <a id="wall-online-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-online | 1.52 ms | 1.51 ms | 1.52 ms | median | 1319 |
| <a id="wall-online-p90-t5-n9-f4-stages2-batch128-nonces32-kits256-streams-aes-keygen-run-ahead-yes"></a>wall-online-p90 | 2.51 ms | 1.23 ms | 7.49 ms | p90 | 1319 |

<a id="t5-n9-f4-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes-guards-yes"></a>

## t = 5, n = 9, f = 4, stages = 2, batch = 6, nonces = 6, kits = 12, streams = aes, keygen = run, ahead = yes, guards = yes

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n9-f4-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes-guards-yes"></a>bytes-first | 518 kB | 496 kB | 585 kB | mean | 16 |
| <a id="wall-first-t5-n9-f4-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes-guards-yes"></a>wall-first | 315 ms | 314 ms | 332 ms | median | 16 |

<a id="t5-n9-f4-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes"></a>

## t = 5, n = 9, f = 4, stages = 2, batch = 6, nonces = 6, kits = 12, streams = aes, keygen = run, ahead = yes

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t5-n9-f4-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes"></a>bytes-first | 518 kB | 498 kB | 587 kB | mean | 16 |
| <a id="wall-first-t5-n9-f4-stages2-batch6-nonces6-kits12-streams-aes-keygen-run-ahead-yes"></a>wall-first | 311 ms | 311 ms | 321 ms | median | 16 |

<a id="t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>

## t = 7, n = 10, f = 3, stages = 2, batch = 128, nonces = 36, kits = 256, streams = aes, keygen = run, ahead = yes, guards = yes, slots = 4

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>accept | 0.282 | 0.281 | 0.284 | mean | 1595 |
| <a id="attempts-used-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>attempts-used | 4.55 | 4.53 | 4.57 | mean | 450 |
| <a id="bytes-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>bytes-fill | 2.21 MB | 2.21 MB | 2.21 MB | mean | 2 |
| <a id="bytes-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>bytes-key-batch | 49.1 kB | 49.1 kB | 49.1 kB | mean | 2 |
| <a id="bytes-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>bytes-keygen | 65.8 kB | 65.8 kB | 65.8 kB | mean | 2 |
| <a id="bytes-kit-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>bytes-kit | 205 B | 205 B | 205 B | mean | 1024 |
| <a id="bytes-later-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>bytes-later | 47 kB | 46.9 kB | 47.2 kB | mean | 450 |
| <a id="bytes-later-helper-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>bytes-later-helper | 25.4 kB | 25.4 kB | 25.5 kB | mean | 450 |
| <a id="bytes-nonce-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>bytes-nonce | 8.12 kB | 8.12 kB | 8.12 kB | mean | 792 |
| <a id="bytes-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>bytes-offline | 31.5 kB | 31.4 kB | 31.6 kB | mean | 450 |
| <a id="bytes-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>bytes-online | 15.5 kB | 15.4 kB | 15.5 kB | mean | 450 |
| <a id="coordinator-bytes-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>coordinator-bytes-fill | 80.3 MB | 80.3 MB | 80.3 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>coordinator-bytes-key-batch | 680 kB | 680 kB | 680 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>coordinator-bytes-keygen | 855 kB | 855 kB | 855 kB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>coordinator-bytes-later | 1.27 MB | 1.26 MB | 1.27 MB | mean | 450 |
| <a id="coordinator-bytes-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>coordinator-bytes-offline | 1.2 MB | 1.2 MB | 1.2 MB | mean | 450 |
| <a id="coordinator-bytes-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>coordinator-bytes-online | 67.8 kB | 67.5 kB | 68 kB | mean | 450 |
| <a id="cores-used-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cores-used | 2.73 | 2.72 | 2.73 | mean | 450 |
| <a id="cpu-coordinator-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-coordinator | 2.6 ms | 2.58 ms | 2.62 ms | median | 450 |
| <a id="cpu-coordinator-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-coordinator-fill | 138 ms | 137 ms | 139 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-coordinator-key-batch | 2.62 ms | 2.58 ms | 2.65 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-coordinator-keygen | 2.75 ms | 2.71 ms | 2.79 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-coordinator-offline | 1.92 ms | 1.9 ms | 1.94 ms | median | 450 |
| <a id="cpu-coordinator-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-coordinator-online | 684 µs | 684 µs | 685 µs | median | 450 |
| <a id="cpu-party-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party | 15.2 ms | 15.2 ms | 15.2 ms | median | 450 |
| <a id="cpu-party-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-fill | 947 ms | 945 ms | 948 ms | median | 2 |
| <a id="cpu-party-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-key-batch | 9.65 ms | 9.61 ms | 9.69 ms | median | 2 |
| <a id="cpu-party-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-keygen | 13.3 ms | 13.3 ms | 13.3 ms | median | 2 |
| <a id="cpu-party-kit-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-kit | 163 µs | 163 µs | 163 µs | median | 1024 |
| <a id="cpu-party-mean-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-mean | 14.2 ms | 14.2 ms | 14.2 ms | median | 450 |
| <a id="cpu-party-mean-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-mean-fill | 845 ms | 844 ms | 845 ms | median | 2 |
| <a id="cpu-party-mean-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-mean-key-batch | 9.33 ms | 9.31 ms | 9.36 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-mean-keygen | 12.9 ms | 12.9 ms | 12.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-mean-offline | 13.6 ms | 13.6 ms | 13.6 ms | median | 450 |
| <a id="cpu-party-mean-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-mean-online | 923 µs | 921 µs | 924 µs | median | 450 |
| <a id="cpu-party-nonce-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-nonce | 2.63 ms | 2.63 ms | 2.63 ms | median | 792 |
| <a id="cpu-party-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-offline | 14.3 ms | 14.3 ms | 14.3 ms | median | 450 |
| <a id="cpu-party-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>cpu-party-online | 984 µs | 982 µs | 985 µs | median | 450 |
| <a id="in-bytes-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>in-bytes-fill | 8.23 MB | 8.23 MB | 8.23 MB | mean | 2 |
| <a id="in-bytes-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>in-bytes-key-batch | 68 kB | 68 kB | 68 kB | mean | 2 |
| <a id="in-bytes-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>in-bytes-keygen | 85.5 kB | 85.5 kB | 85.5 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>in-bytes-later | 131 kB | 131 kB | 131 kB | mean | 450 |
| <a id="in-bytes-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>in-bytes-offline | 121 kB | 121 kB | 122 kB | mean | 450 |
| <a id="in-bytes-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>in-bytes-online | 9.68 kB | 9.65 kB | 9.72 kB | mean | 450 |
| <a id="kits-used-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>kits-used | 1.95 | 1.92 | 1.98 | mean | 450 |
| <a id="nonces-used-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>nonces-used | 1.11 | 1.1 | 1.12 | mean | 450 |
| <a id="rounds-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>rounds-fill | 393 | 393 | 393 | mean | 2 |
| <a id="rounds-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>rounds-key-batch | 19 | 19 | 19 | mean | 2 |
| <a id="rounds-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>rounds-keygen | 23 | 23 | 23 | mean | 2 |
| <a id="rounds-kits-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>rounds-kits | 95 | 95 | 95 | mean | 4 |
| <a id="rounds-nonces-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>rounds-nonces | 68 | 68 | 68 | mean | 22 |
| <a id="rounds-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>rounds-offline | 26 | 26 | 26 | mean | 16 |
| <a id="rounds-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>rounds-online | 7.61 | 7.61 | 7.61 | mean | 450 |
| <a id="rounds-online-p90-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>rounds-online-p90 | 13 | 6 | 33 | p90 | 450 |
| <a id="store-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>store | 62 kB | 62 kB | 62 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>store-pool | 3.58 MB | 3.58 MB | 3.58 MB | mean | 2 |
| <a id="tests-passed-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>tests-passed | 1.02 | 1 | 1.03 | mean | 450 |
| <a id="verify-bytes-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="wall-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>wall | 20.6 ms | 20.6 ms | 20.6 ms | median | 450 |
| <a id="wall-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>wall-fill | 1.13 s | 1.13 s | 1.14 s | median | 2 |
| <a id="wall-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>wall-key-batch | 12.5 ms | 12.4 ms | 12.6 ms | median | 2 |
| <a id="wall-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>wall-keygen | 16.4 ms | 16.3 ms | 16.4 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>wall-offline | 18.9 ms | 18.8 ms | 18.9 ms | median | 450 |
| <a id="wall-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>wall-online | 1.72 ms | 1.72 ms | 1.72 ms | median | 450 |
| <a id="wall-online-p90-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>wall-online-p90 | 2.85 ms | 1.42 ms | 6.99 ms | p90 | 450 |

<a id="t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>

## t = 7, n = 10, f = 3, stages = 2, batch = 128, nonces = 36, kits = 256, streams = aes, keygen = run, ahead = yes, slots = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>accept | 0.273 | 0.271 | 0.276 | mean | 1602 |
| <a id="attempts-used-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>attempts-used | 4.68 | 4.63 | 4.72 | mean | 438 |
| <a id="bytes-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-fill | 2.11 MB | 2.11 MB | 2.11 MB | mean | 2 |
| <a id="bytes-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-key-batch | 46 kB | 46 kB | 46 kB | mean | 2 |
| <a id="bytes-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-keygen | 62.7 kB | 62.7 kB | 62.7 kB | mean | 2 |
| <a id="bytes-kit-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-kit | 102 B | 102 B | 102 B | mean | 1024 |
| <a id="bytes-later-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-later | 45.4 kB | 45.2 kB | 45.6 kB | mean | 438 |
| <a id="bytes-later-helper-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-later-helper | 26.2 kB | 26.1 kB | 26.4 kB | mean | 438 |
| <a id="bytes-nonce-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-nonce | 7.61 kB | 7.61 kB | 7.61 kB | mean | 792 |
| <a id="bytes-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-offline | 31.4 kB | 31.3 kB | 31.6 kB | mean | 438 |
| <a id="bytes-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-online | 14 kB | 13.9 kB | 14 kB | mean | 438 |
| <a id="coordinator-bytes-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>coordinator-bytes-fill | 80.3 MB | 80.3 MB | 80.3 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>coordinator-bytes-key-batch | 680 kB | 680 kB | 680 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>coordinator-bytes-keygen | 855 kB | 855 kB | 855 kB | mean | 2 |
| <a id="coordinator-bytes-later-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>coordinator-bytes-later | 1.31 MB | 1.3 MB | 1.31 MB | mean | 438 |
| <a id="coordinator-bytes-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>coordinator-bytes-offline | 1.24 MB | 1.23 MB | 1.24 MB | mean | 438 |
| <a id="coordinator-bytes-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>coordinator-bytes-online | 70.4 kB | 70.1 kB | 70.6 kB | mean | 438 |
| <a id="cores-used-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cores-used | 2.84 | 2.81 | 2.87 | mean | 438 |
| <a id="cpu-coordinator-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-coordinator | 1.89 ms | 1.88 ms | 1.89 ms | median | 438 |
| <a id="cpu-coordinator-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-coordinator-fill | 105 ms | 105 ms | 106 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-coordinator-key-batch | 1.72 ms | 1.72 ms | 1.73 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-coordinator-keygen | 1.88 ms | 1.88 ms | 1.89 ms | median | 2 |
| <a id="cpu-coordinator-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-coordinator-offline | 1.41 ms | 1.4 ms | 1.41 ms | median | 438 |
| <a id="cpu-coordinator-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-coordinator-online | 481 µs | 480 µs | 482 µs | median | 438 |
| <a id="cpu-party-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party | 15.3 ms | 15.3 ms | 15.3 ms | median | 438 |
| <a id="cpu-party-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-fill | 935 ms | 935 ms | 935 ms | median | 2 |
| <a id="cpu-party-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-key-batch | 8.65 ms | 8.63 ms | 8.67 ms | median | 2 |
| <a id="cpu-party-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-keygen | 12.2 ms | 12.1 ms | 12.2 ms | median | 2 |
| <a id="cpu-party-kit-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-kit | 160 µs | 159 µs | 161 µs | median | 1024 |
| <a id="cpu-party-mean-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-mean | 14.4 ms | 14.4 ms | 14.4 ms | median | 438 |
| <a id="cpu-party-mean-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-mean-fill | 835 ms | 834 ms | 835 ms | median | 2 |
| <a id="cpu-party-mean-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-mean-key-batch | 8.42 ms | 8.41 ms | 8.43 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-mean-keygen | 11.8 ms | 11.8 ms | 11.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-mean-offline | 13.8 ms | 13.8 ms | 13.9 ms | median | 438 |
| <a id="cpu-party-mean-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-mean-online | 792 µs | 791 µs | 792 µs | median | 438 |
| <a id="cpu-party-nonce-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-nonce | 2.61 ms | 2.61 ms | 2.61 ms | median | 792 |
| <a id="cpu-party-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-offline | 14.5 ms | 14.5 ms | 14.5 ms | median | 438 |
| <a id="cpu-party-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>cpu-party-online | 862 µs | 857 µs | 868 µs | median | 438 |
| <a id="in-bytes-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>in-bytes-fill | 8.23 MB | 8.23 MB | 8.23 MB | mean | 2 |
| <a id="in-bytes-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>in-bytes-key-batch | 68 kB | 68 kB | 68 kB | mean | 2 |
| <a id="in-bytes-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>in-bytes-keygen | 85.5 kB | 85.5 kB | 85.5 kB | mean | 2 |
| <a id="in-bytes-later-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>in-bytes-later | 135 kB | 135 kB | 136 kB | mean | 438 |
| <a id="in-bytes-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>in-bytes-offline | 125 kB | 125 kB | 126 kB | mean | 438 |
| <a id="in-bytes-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>in-bytes-online | 10.1 kB | 10 kB | 10.1 kB | mean | 438 |
| <a id="kits-used-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>kits-used | 2.06 | 2.05 | 2.06 | mean | 438 |
| <a id="nonces-used-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>nonces-used | 1.12 | 1.12 | 1.13 | mean | 438 |
| <a id="rounds-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-fill | 393 | 393 | 393 | mean | 2 |
| <a id="rounds-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-key-batch | 19 | 19 | 19 | mean | 2 |
| <a id="rounds-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-keygen | 23 | 23 | 23 | mean | 2 |
| <a id="rounds-kits-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-kits | 95 | 95 | 95 | mean | 4 |
| <a id="rounds-nonces-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-nonces | 68 | 68 | 68 | mean | 22 |
| <a id="rounds-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-offline | 26 | 26 | 26 | mean | 16 |
| <a id="rounds-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-online | 7.85 | 7.81 | 7.89 | mean | 438 |
| <a id="rounds-online-p90-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>rounds-online-p90 | 14 | 6 | 29 | p90 | 438 |
| <a id="store-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>store | 61.3 kB | 61.3 kB | 61.3 kB | mean | 2 |
| <a id="store-pool-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>store-pool | 3.58 MB | 3.58 MB | 3.58 MB | mean | 2 |
| <a id="tests-passed-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>tests-passed | 1.01 | 1.01 | 1.02 | mean | 438 |
| <a id="verify-bytes-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="wall-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>wall | 20.2 ms | 20.2 ms | 20.3 ms | median | 438 |
| <a id="wall-fill-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-fill | 1.09 s | 1.09 s | 1.09 s | median | 2 |
| <a id="wall-key-batch-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-key-batch | 10.6 ms | 10.6 ms | 10.6 ms | median | 2 |
| <a id="wall-keygen-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-keygen | 14.3 ms | 14.3 ms | 14.4 ms | median | 2 |
| <a id="wall-offline-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-offline | 18.9 ms | 18.8 ms | 18.9 ms | median | 438 |
| <a id="wall-online-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-online | 1.39 ms | 1.38 ms | 1.39 ms | median | 438 |
| <a id="wall-online-p90-t7-n10-f3-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-online-p90 | 2.31 ms | 1.13 ms | 6.78 ms | p90 | 438 |

<a id="t7-n10-f3-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>

## t = 7, n = 10, f = 3, stages = 2, batch = 6, nonces = 6, kits = 4, streams = aes, keygen = run, ahead = yes, guards = yes, slots = 4

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>bytes-first | 198 kB | 194 kB | 204 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-guards-yes-slots4"></a>wall-first | 128 ms | 127 ms | 128 ms | median | 16 |

<a id="t7-n10-f3-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-slots4"></a>

## t = 7, n = 10, f = 3, stages = 2, batch = 6, nonces = 6, kits = 4, streams = aes, keygen = run, ahead = yes, slots = 4

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t7-n10-f3-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-slots4"></a>bytes-first | 153 kB | 142 kB | 203 kB | mean | 16 |
| <a id="wall-first-t7-n10-f3-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-slots4"></a>wall-first | 119 ms | 118 ms | 119 ms | median | 16 |

<a id="t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>

## t = 9, n = 13, f = 4, stages = 2, batch = 128, nonces = 35, kits = 256, streams = aes, keygen = run, ahead = yes, guards = yes, slots = 5

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>accept | 0.284 | 0.264 | 0.305 | mean | 1189 |
| <a id="attempts-used-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>attempts-used | 4.54 | 4.28 | 4.84 | mean | 338 |
| <a id="bytes-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>bytes-fill | 1.88 MB | 1.88 MB | 1.88 MB | mean | 2 |
| <a id="bytes-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>bytes-key-batch | 49.7 kB | 49.7 kB | 49.7 kB | mean | 2 |
| <a id="bytes-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>bytes-keygen | 83.5 kB | 83.5 kB | 83.5 kB | mean | 2 |
| <a id="bytes-kit-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>bytes-kit | 247 B | 247 B | 247 B | mean | 1024 |
| <a id="bytes-later-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>bytes-later | 44.9 kB | 42.8 kB | 47.3 kB | mean | 338 |
| <a id="bytes-later-helper-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>bytes-later-helper | 20.6 kB | 19.7 kB | 21.6 kB | mean | 338 |
| <a id="bytes-nonce-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>bytes-nonce | 6.88 kB | 6.88 kB | 6.88 kB | mean | 665 |
| <a id="bytes-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>bytes-offline | 29 kB | 27.7 kB | 30.5 kB | mean | 338 |
| <a id="bytes-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>bytes-online | 15.9 kB | 15.2 kB | 16.8 kB | mean | 338 |
| <a id="coordinator-bytes-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>coordinator-bytes-fill | 107 MB | 107 MB | 107 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>coordinator-bytes-key-batch | 887 kB | 887 kB | 887 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>coordinator-bytes-keygen | 1.33 MB | 1.33 MB | 1.33 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>coordinator-bytes-later | 1.72 MB | 1.64 MB | 1.82 MB | mean | 338 |
| <a id="coordinator-bytes-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>coordinator-bytes-offline | 1.63 MB | 1.56 MB | 1.72 MB | mean | 338 |
| <a id="coordinator-bytes-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>coordinator-bytes-online | 86.5 kB | 82 kB | 91.5 kB | mean | 338 |
| <a id="cores-used-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cores-used | 2.71 | 2.53 | 2.92 | mean | 338 |
| <a id="cpu-coordinator-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-coordinator | 3.35 ms | 3.27 ms | 3.43 ms | median | 338 |
| <a id="cpu-coordinator-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-coordinator-fill | 187 ms | 187 ms | 187 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-coordinator-key-batch | 3.21 ms | 3.19 ms | 3.23 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-coordinator-keygen | 3.55 ms | 3.54 ms | 3.56 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-coordinator-offline | 2.51 ms | 2.45 ms | 2.56 ms | median | 338 |
| <a id="cpu-coordinator-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-coordinator-online | 842 µs | 819 µs | 865 µs | median | 338 |
| <a id="cpu-party-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party | 32.7 ms | 31.9 ms | 33.4 ms | median | 338 |
| <a id="cpu-party-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-fill | 2.19 s | 2.19 s | 2.2 s | median | 2 |
| <a id="cpu-party-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-key-batch | 23.7 ms | 23.7 ms | 23.8 ms | median | 2 |
| <a id="cpu-party-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-keygen | 29.5 ms | 29.4 ms | 29.5 ms | median | 2 |
| <a id="cpu-party-kit-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-kit | 401 µs | 401 µs | 401 µs | median | 1024 |
| <a id="cpu-party-mean-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-mean | 30.3 ms | 29.6 ms | 31 ms | median | 338 |
| <a id="cpu-party-mean-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-mean-fill | 2.05 s | 2.05 s | 2.06 s | median | 2 |
| <a id="cpu-party-mean-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-mean-key-batch | 23.2 ms | 23.2 ms | 23.2 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-mean-keygen | 28.9 ms | 28.9 ms | 28.9 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-mean-offline | 28.7 ms | 28.1 ms | 29.4 ms | median | 338 |
| <a id="cpu-party-mean-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-mean-online | 2.34 ms | 2.31 ms | 2.36 ms | median | 338 |
| <a id="cpu-party-nonce-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-nonce | 8.75 ms | 8.74 ms | 8.75 ms | median | 665 |
| <a id="cpu-party-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-offline | 30.4 ms | 29.7 ms | 31.1 ms | median | 338 |
| <a id="cpu-party-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>cpu-party-online | 2.46 ms | 2.43 ms | 2.49 ms | median | 338 |
| <a id="in-bytes-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>in-bytes-fill | 8.36 MB | 8.36 MB | 8.36 MB | mean | 2 |
| <a id="in-bytes-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>in-bytes-key-batch | 68.2 kB | 68.2 kB | 68.2 kB | mean | 2 |
| <a id="in-bytes-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>in-bytes-keygen | 103 kB | 103 kB | 103 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>in-bytes-later | 136 kB | 130 kB | 144 kB | mean | 338 |
| <a id="in-bytes-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>in-bytes-offline | 127 kB | 121 kB | 134 kB | mean | 338 |
| <a id="in-bytes-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>in-bytes-online | 9.61 kB | 9.12 kB | 10.2 kB | mean | 338 |
| <a id="kits-used-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>kits-used | 1.93 | 1.8 | 2.07 | mean | 338 |
| <a id="nonces-used-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>nonces-used | 1.1 | 1.09 | 1.11 | mean | 338 |
| <a id="rounds-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>rounds-fill | 393 | 393 | 393 | mean | 2 |
| <a id="rounds-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>rounds-key-batch | 19 | 19 | 19 | mean | 2 |
| <a id="rounds-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>rounds-keygen | 23 | 23 | 23 | mean | 2 |
| <a id="rounds-kits-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>rounds-kits | 95 | 95 | 95 | mean | 4 |
| <a id="rounds-nonces-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>rounds-nonces | 68 | 68 | 68 | mean | 19 |
| <a id="rounds-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>rounds-offline | 26 | 26 | 26 | mean | 12 |
| <a id="rounds-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>rounds-online | 7.57 | 7.18 | 8 | mean | 338 |
| <a id="rounds-online-p90-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>rounds-online-p90 | 13 | 6 | 35 | p90 | 338 |
| <a id="store-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>store | 143 kB | 143 kB | 143 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>store-pool | 5.22 MB | 5.21 MB | 5.24 MB | mean | 2 |
| <a id="tests-passed-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>tests-passed | 1.02 | 1.01 | 1.04 | mean | 338 |
| <a id="verify-bytes-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>wall | 37.7 ms | 36.9 ms | 38.6 ms | median | 338 |
| <a id="wall-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>wall-fill | 2.44 s | 2.43 s | 2.45 s | median | 2 |
| <a id="wall-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>wall-key-batch | 27.5 ms | 27.5 ms | 27.6 ms | median | 2 |
| <a id="wall-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>wall-keygen | 33.8 ms | 33.7 ms | 33.8 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>wall-offline | 34.4 ms | 33.6 ms | 35.2 ms | median | 338 |
| <a id="wall-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>wall-online | 3.38 ms | 3.33 ms | 3.43 ms | median | 338 |
| <a id="wall-online-p90-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>wall-online-p90 | 5.04 ms | 2.86 ms | 11.4 ms | p90 | 338 |

<a id="t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>

## t = 9, n = 13, f = 4, stages = 2, batch = 128, nonces = 35, kits = 256, streams = aes, keygen = run, ahead = yes, slots = 5

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>accept | 0.269 | 0.259 | 0.279 | mean | 1208 |
| <a id="attempts-used-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>attempts-used | 4.72 | 4.59 | 4.86 | mean | 325 |
| <a id="bytes-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-fill | 1.74 MB | 1.74 MB | 1.74 MB | mean | 2 |
| <a id="bytes-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-key-batch | 45.7 kB | 45.7 kB | 45.7 kB | mean | 2 |
| <a id="bytes-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-keygen | 79.5 kB | 79.5 kB | 79.5 kB | mean | 2 |
| <a id="bytes-kit-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-kit | 111 B | 111 B | 111 B | mean | 1024 |
| <a id="bytes-later-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-later | 42.5 kB | 41.5 kB | 43.4 kB | mean | 325 |
| <a id="bytes-later-helper-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-later-helper | 21.3 kB | 20.9 kB | 21.7 kB | mean | 325 |
| <a id="bytes-nonce-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-nonce | 6.18 kB | 6.18 kB | 6.18 kB | mean | 630 |
| <a id="bytes-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-offline | 28.6 kB | 28 kB | 29.3 kB | mean | 325 |
| <a id="bytes-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-online | 13.8 kB | 13.5 kB | 14.1 kB | mean | 325 |
| <a id="coordinator-bytes-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>coordinator-bytes-fill | 107 MB | 107 MB | 107 MB | mean | 2 |
| <a id="coordinator-bytes-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>coordinator-bytes-key-batch | 887 kB | 887 kB | 887 kB | mean | 2 |
| <a id="coordinator-bytes-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>coordinator-bytes-keygen | 1.33 MB | 1.33 MB | 1.33 MB | mean | 2 |
| <a id="coordinator-bytes-later-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>coordinator-bytes-later | 1.78 MB | 1.75 MB | 1.82 MB | mean | 325 |
| <a id="coordinator-bytes-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>coordinator-bytes-offline | 1.69 MB | 1.66 MB | 1.73 MB | mean | 325 |
| <a id="coordinator-bytes-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>coordinator-bytes-online | 89.7 kB | 87.9 kB | 91.6 kB | mean | 325 |
| <a id="cores-used-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cores-used | 2.85 | 2.77 | 2.93 | mean | 325 |
| <a id="cpu-coordinator-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-coordinator | 2.49 ms | 2.46 ms | 2.51 ms | median | 325 |
| <a id="cpu-coordinator-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-coordinator-fill | 150 ms | 150 ms | 150 ms | median | 2 |
| <a id="cpu-coordinator-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-coordinator-key-batch | 2.13 ms | 2.13 ms | 2.14 ms | median | 2 |
| <a id="cpu-coordinator-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-coordinator-keygen | 2.46 ms | 2.46 ms | 2.47 ms | median | 2 |
| <a id="cpu-coordinator-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-coordinator-offline | 1.93 ms | 1.91 ms | 1.95 ms | median | 325 |
| <a id="cpu-coordinator-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-coordinator-online | 556 µs | 551 µs | 561 µs | median | 325 |
| <a id="cpu-party-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party | 33.2 ms | 32.8 ms | 33.5 ms | median | 325 |
| <a id="cpu-party-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-fill | 2.17 s | 2.16 s | 2.18 s | median | 2 |
| <a id="cpu-party-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-key-batch | 22 ms | 22 ms | 22 ms | median | 2 |
| <a id="cpu-party-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-keygen | 29.3 ms | 28.4 ms | 30.2 ms | median | 2 |
| <a id="cpu-party-kit-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-kit | 400 µs | 398 µs | 403 µs | median | 1024 |
| <a id="cpu-party-mean-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-mean | 31 ms | 30.6 ms | 31.3 ms | median | 325 |
| <a id="cpu-party-mean-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-mean-fill | 2.04 s | 2.04 s | 2.05 s | median | 2 |
| <a id="cpu-party-mean-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-mean-key-batch | 21.3 ms | 21.3 ms | 21.3 ms | median | 2 |
| <a id="cpu-party-mean-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-mean-keygen | 26.9 ms | 26.8 ms | 27 ms | median | 2 |
| <a id="cpu-party-mean-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-mean-offline | 29.5 ms | 29.2 ms | 29.8 ms | median | 325 |
| <a id="cpu-party-mean-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-mean-online | 2.16 ms | 2.15 ms | 2.18 ms | median | 325 |
| <a id="cpu-party-nonce-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-nonce | 8.7 ms | 8.69 ms | 8.71 ms | median | 630 |
| <a id="cpu-party-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-offline | 31 ms | 30.7 ms | 31.4 ms | median | 325 |
| <a id="cpu-party-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>cpu-party-online | 2.3 ms | 2.28 ms | 2.31 ms | median | 325 |
| <a id="in-bytes-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>in-bytes-fill | 8.36 MB | 8.36 MB | 8.36 MB | mean | 2 |
| <a id="in-bytes-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>in-bytes-key-batch | 68.2 kB | 68.2 kB | 68.2 kB | mean | 2 |
| <a id="in-bytes-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>in-bytes-keygen | 103 kB | 103 kB | 103 kB | mean | 2 |
| <a id="in-bytes-later-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>in-bytes-later | 141 kB | 138 kB | 145 kB | mean | 325 |
| <a id="in-bytes-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>in-bytes-offline | 131 kB | 128 kB | 134 kB | mean | 325 |
| <a id="in-bytes-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>in-bytes-online | 9.97 kB | 9.77 kB | 10.2 kB | mean | 325 |
| <a id="kits-used-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>kits-used | 2.02 | 1.98 | 2.06 | mean | 325 |
| <a id="nonces-used-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>nonces-used | 1.1 | 1.1 | 1.11 | mean | 325 |
| <a id="rounds-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-fill | 393 | 393 | 393 | mean | 2 |
| <a id="rounds-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-key-batch | 19 | 19 | 19 | mean | 2 |
| <a id="rounds-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-keygen | 23 | 23 | 23 | mean | 2 |
| <a id="rounds-kits-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-kits | 95 | 95 | 95 | mean | 4 |
| <a id="rounds-nonces-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-nonces | 68 | 68 | 68 | mean | 18 |
| <a id="rounds-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-offline | 26 | 26 | 26 | mean | 12 |
| <a id="rounds-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-online | 7.85 | 7.68 | 8.04 | mean | 325 |
| <a id="rounds-online-p90-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>rounds-online-p90 | 14 | 7 | 24 | p90 | 325 |
| <a id="store-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>store | 142 kB | 142 kB | 142 kB | mean | 2 |
| <a id="store-pool-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>store-pool | 5.22 MB | 5.21 MB | 5.24 MB | mean | 2 |
| <a id="tests-passed-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>tests-passed | 1.03 | 1.02 | 1.04 | mean | 325 |
| <a id="verify-bytes-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>verify-time | 201 µs | 200 µs | 202 µs | median | 992 |
| <a id="wall-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>wall | 37.6 ms | 37.2 ms | 38 ms | median | 325 |
| <a id="wall-fill-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-fill | 2.41 s | 2.38 s | 2.43 s | median | 2 |
| <a id="wall-key-batch-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-key-batch | 24.6 ms | 24.6 ms | 24.6 ms | median | 2 |
| <a id="wall-keygen-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-keygen | 32.5 ms | 31.6 ms | 33.5 ms | median | 2 |
| <a id="wall-offline-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-offline | 34.7 ms | 34.3 ms | 35.1 ms | median | 325 |
| <a id="wall-online-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-online | 2.92 ms | 2.9 ms | 2.94 ms | median | 325 |
| <a id="wall-online-p90-t9-n13-f4-stages2-batch128-nonces35-kits256-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-online-p90 | 4.45 ms | 2.56 ms | 7.88 ms | p90 | 325 |

<a id="t9-n13-f4-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>

## t = 9, n = 13, f = 4, stages = 2, batch = 6, nonces = 6, kits = 4, streams = aes, keygen = run, ahead = yes, guards = yes, slots = 5

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>bytes-first | 233 kB | 212 kB | 340 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-guards-yes-slots5"></a>wall-first | 283 ms | 282 ms | 286 ms | median | 16 |

<a id="t9-n13-f4-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-slots5"></a>

## t = 9, n = 13, f = 4, stages = 2, batch = 6, nonces = 6, kits = 4, streams = aes, keygen = run, ahead = yes, slots = 5

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t9-n13-f4-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-slots5"></a>bytes-first | 163 kB | 143 kB | 378 kB | mean | 16 |
| <a id="wall-first-t9-n13-f4-stages2-batch6-nonces6-kits4-streams-aes-keygen-run-ahead-yes-slots5"></a>wall-first | 270 ms | 269 ms | 271 ms | median | 16 |

<a id="t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>

## t = 17, n = 25, f = 8, stages = 2, batch = 128, nonces = 36, kits = 256, streams = aes, keygen = run, ahead = yes, slots = 9

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>accept | 0.264 | 0.264 | 0.264 | mean | 201 |
| <a id="attempts-used-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>attempts-used | 4.85 | 4.85 | 4.85 | mean | 53 |
| <a id="bytes-fill-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-fill | 1.34 MB | 1.34 MB | 1.34 MB | mean | 1 |
| <a id="bytes-key-batch-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-key-batch | 46.7 kB | 46.7 kB | 46.7 kB | mean | 1 |
| <a id="bytes-keygen-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-keygen | 21.2 MB | 21.2 MB | 21.2 MB | mean | 1 |
| <a id="bytes-kit-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-kit | 156 B | 156 B | 156 B | mean | 256 |
| <a id="bytes-later-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-later | 41.6 kB | 41.6 kB | 41.6 kB | mean | 53 |
| <a id="bytes-later-helper-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-later-helper | 16.9 kB | 16.9 kB | 16.9 kB | mean | 53 |
| <a id="bytes-nonce-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-nonce | 3.72 kB | 3.72 kB | 3.72 kB | mean | 216 |
| <a id="bytes-offline-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-offline | 27.1 kB | 27.1 kB | 27.1 kB | mean | 53 |
| <a id="bytes-online-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-online | 14.6 kB | 14.6 kB | 14.6 kB | mean | 53 |
| <a id="coordinator-bytes-fill-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>coordinator-bytes-fill | 258 MB | 258 MB | 258 MB | mean | 1 |
| <a id="coordinator-bytes-key-batch-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>coordinator-bytes-key-batch | 1.73 MB | 1.73 MB | 1.73 MB | mean | 1 |
| <a id="coordinator-bytes-keygen-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>coordinator-bytes-keygen | 525 MB | 525 MB | 525 MB | mean | 1 |
| <a id="coordinator-bytes-later-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>coordinator-bytes-later | 4.8 MB | 4.8 MB | 4.8 MB | mean | 53 |
| <a id="coordinator-bytes-offline-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>coordinator-bytes-offline | 4.63 MB | 4.63 MB | 4.63 MB | mean | 53 |
| <a id="coordinator-bytes-online-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>coordinator-bytes-online | 178 kB | 178 kB | 178 kB | mean | 53 |
| <a id="cores-used-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cores-used | 2.96 | 2.96 | 2.96 | mean | 53 |
| <a id="cpu-coordinator-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-coordinator | 6.53 ms | 6.53 ms | 6.53 ms | median | 53 |
| <a id="cpu-coordinator-fill-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-coordinator-fill | 375 ms | 375 ms | 375 ms | median | 1 |
| <a id="cpu-coordinator-key-batch-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-coordinator-key-batch | 3.87 ms | 3.87 ms | 3.87 ms | median | 1 |
| <a id="cpu-coordinator-keygen-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-coordinator-keygen | 626 ms | 626 ms | 626 ms | median | 1 |
| <a id="cpu-coordinator-offline-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-coordinator-offline | 5.48 ms | 5.48 ms | 5.48 ms | median | 53 |
| <a id="cpu-coordinator-online-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-coordinator-online | 1.05 ms | 1.05 ms | 1.05 ms | median | 53 |
| <a id="cpu-party-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party | 24.6 s | 24.6 s | 24.6 s | median | 53 |
| <a id="cpu-party-fill-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-fill | 1,547 s | 1,547 s | 1,547 s | median | 1 |
| <a id="cpu-party-key-batch-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-key-batch | 26.7 s | 26.7 s | 26.7 s | median | 1 |
| <a id="cpu-party-keygen-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-keygen | 29.2 s | 29.2 s | 29.2 s | median | 1 |
| <a id="cpu-party-kit-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-kit | 313 ms | 313 ms | 313 ms | median | 256 |
| <a id="cpu-party-mean-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-mean | 24.1 s | 24.1 s | 24.1 s | median | 53 |
| <a id="cpu-party-mean-fill-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-mean-fill | 1,538 s | 1,538 s | 1,538 s | median | 1 |
| <a id="cpu-party-mean-key-batch-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-mean-key-batch | 26.3 s | 26.3 s | 26.3 s | median | 1 |
| <a id="cpu-party-mean-keygen-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-mean-keygen | 28.8 s | 28.8 s | 28.8 s | median | 1 |
| <a id="cpu-party-mean-offline-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-mean-offline | 23.3 s | 23.3 s | 23.3 s | median | 53 |
| <a id="cpu-party-mean-online-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-mean-online | 1.21 s | 1.21 s | 1.21 s | median | 53 |
| <a id="cpu-party-nonce-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-nonce | 6 s | 6 s | 6 s | median | 216 |
| <a id="cpu-party-offline-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-offline | 23.4 s | 23.4 s | 23.4 s | median | 53 |
| <a id="cpu-party-online-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>cpu-party-online | 1.22 s | 1.22 s | 1.22 s | median | 53 |
| <a id="in-bytes-fill-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>in-bytes-fill | 10.4 MB | 10.4 MB | 10.4 MB | mean | 1 |
| <a id="in-bytes-key-batch-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>in-bytes-key-batch | 69 kB | 69 kB | 69 kB | mean | 1 |
| <a id="in-bytes-keygen-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>in-bytes-keygen | 21 MB | 21 MB | 21 MB | mean | 1 |
| <a id="in-bytes-later-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>in-bytes-later | 196 kB | 196 kB | 196 kB | mean | 53 |
| <a id="in-bytes-offline-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>in-bytes-offline | 186 kB | 186 kB | 186 kB | mean | 53 |
| <a id="in-bytes-online-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>in-bytes-online | 10.4 kB | 10.4 kB | 10.4 kB | mean | 53 |
| <a id="kits-used-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>kits-used | 2.13 | 2.13 | 2.13 | mean | 53 |
| <a id="nonces-used-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>nonces-used | 1.17 | 1.17 | 1.17 | mean | 53 |
| <a id="rounds-fill-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-fill | 394 | 394 | 394 | mean | 1 |
| <a id="rounds-key-batch-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-key-batch | 19 | 19 | 19 | mean | 1 |
| <a id="rounds-keygen-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-keygen | 23 | 23 | 23 | mean | 1 |
| <a id="rounds-kits-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-kits | 95 | 95 | 95 | mean | 1 |
| <a id="rounds-nonces-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-nonces | 68 | 68 | 68 | mean | 6 |
| <a id="rounds-offline-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-offline | 27 | 27 | 27 | mean | 2 |
| <a id="rounds-online-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-online | 8.11 | 8.11 | 8.11 | mean | 53 |
| <a id="rounds-online-p90-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>rounds-online-p90 | 12 | 7 | 18 | p90 | 53 |
| <a id="store-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>store | 23.9 MB | 23.9 MB | 23.9 MB | mean | 1 |
| <a id="store-pool-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>store-pool | 5.26 MB | 5.26 MB | 5.26 MB | mean | 1 |
| <a id="tests-passed-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>tests-passed | 1 | 1 | 1 | mean | 53 |
| <a id="verify-bytes-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>verify-time | 201 µs | 201 µs | 201 µs | median | 992 |
| <a id="wall-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>wall | 24.8 s | 24.8 s | 24.8 s | median | 53 |
| <a id="wall-fill-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-fill | 1,561 s | 1,561 s | 1,561 s | median | 1 |
| <a id="wall-key-batch-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-key-batch | 26.8 s | 26.8 s | 26.8 s | median | 1 |
| <a id="wall-keygen-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-keygen | 30 s | 30 s | 30 s | median | 1 |
| <a id="wall-offline-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-offline | 23.5 s | 23.5 s | 23.5 s | median | 53 |
| <a id="wall-online-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-online | 1.23 s | 1.23 s | 1.23 s | median | 53 |
| <a id="wall-online-p90-t17-n25-f8-stages2-batch128-nonces36-kits256-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-online-p90 | 2.08 s | 1.05 s | 3.13 s | p90 | 53 |

<a id="t17-n25-f8-stages2-batch6-nonces9-kits4-streams-aes-keygen-run-ahead-yes-slots9"></a>

## t = 17, n = 25, f = 8, stages = 2, batch = 6, nonces = 9, kits = 4, streams = aes, keygen = run, ahead = yes, slots = 9

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-first-t17-n25-f8-stages2-batch6-nonces9-kits4-streams-aes-keygen-run-ahead-yes-slots9"></a>bytes-first | 135 kB | 135 kB | 135 kB | mean | 1 |
| <a id="wall-first-t17-n25-f8-stages2-batch6-nonces9-kits4-streams-aes-keygen-run-ahead-yes-slots9"></a>wall-first | 234 s | 234 s | 234 s | median | 1 |
