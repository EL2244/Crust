# Measured costs: Ogive

A run leaves a pool when too few kits remain for a list, with up to 23 of 1,024 unused, and the bytes include whole pools and blocks. The form of two pairs with slots has no row accept; the form of two pairs gives it on the same parameter rows. The stock for one signature runs out in up to one run in ten, and the wait counts as online. See the [page](../../ideas/test-hidden/ogive.md), [specification](../../specs/ogive.md), [ogive](../../code/ogive).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *form*: three parties take part in a signature, or two of each of two teams; *pieces*: the widths of the key's pieces, where they are not ML-DSA-65's own; *images*: commitments lie on a grid, where they are not sent as cells; *stock*: pool and block are sized for a single signature; *pool*: the attempts of a pool, with as many kits among three signers; *block*: the most attempts of a block, which is made ahead when fewer are free than one list has places, or two lists with slots.

Costs of this design: *rounds-pool*: rounds of a pool; *rounds-offline*: rounds of a block; *attempts-used*: attempts that lists spent, per signature; *waits*: waits of a message for more stock, per signature; *store-pool*: the most memory that pools, kits and free attempts took at a party.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh ogive 2-of-3` | measured, 8 | `9fddde89b80f` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh ogive 3-of-4` | measured, 8 | `9fddde89b80f` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh ogive 3-of-5` | measured, 8 | `9fddde89b80f` |

<a id="t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>

## t = 2, n = 3, f = 1, form = three signers, images = grid, stock = for one signature, pool = 16, block = 11

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>accept | 0.277 | 0.0714 | 1 | mean | 188 |
| <a id="attempts-used-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>attempts-used | 3.76 | 1 | 14 | mean | 50 |
| <a id="bytes-first-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>bytes-first | 15.2 kB | 14.8 kB | 30 kB | mean | 50 |
| <a id="bytes-keygen-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>bytes-keygen | 23.6 kB | 23.6 kB | 23.6 kB | mean | 50 |
| <a id="bytes-later-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>bytes-later | 15.2 kB | 14.8 kB | 30 kB | mean | 50 |
| <a id="bytes-offline-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>bytes-offline | 12.7 kB | 12.7 kB | 12.7 kB | mean | 50 |
| <a id="bytes-online-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>bytes-online | 2.47 kB | 2.03 kB | 17.2 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>coordinator-bytes-keygen | 211 kB | 211 kB | 211 kB | mean | 50 |
| <a id="coordinator-bytes-later-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>coordinator-bytes-later | 71.6 kB | 69.6 kB | 140 kB | mean | 50 |
| <a id="coordinator-bytes-offline-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>coordinator-bytes-offline | 68.8 kB | 68.8 kB | 68.8 kB | mean | 50 |
| <a id="coordinator-bytes-online-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>coordinator-bytes-online | 2.74 kB | 750 B | 71.4 kB | mean | 50 |
| <a id="cpu-coordinator-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-coordinator | 3.3 ms | 3.27 ms | 3.34 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-coordinator-keygen | 3.98 ms | 3.96 ms | 4.01 ms | median | 50 |
| <a id="cpu-coordinator-offline-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-coordinator-offline | 722 µs | 704 µs | 742 µs | median | 50 |
| <a id="cpu-coordinator-online-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-coordinator-online | 2.58 ms | 2.56 ms | 2.6 ms | median | 50 |
| <a id="cpu-party-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party | 25.2 ms | 24.7 ms | 25.7 ms | median | 50 |
| <a id="cpu-party-keygen-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-keygen | 9.76 ms | 9.52 ms | 10 ms | median | 50 |
| <a id="cpu-party-mean-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-mean | 24.8 ms | 24.3 ms | 25.1 ms | median | 50 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-mean-keygen | 9.36 ms | 9.21 ms | 9.46 ms | median | 50 |
| <a id="cpu-party-mean-offline-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-mean-offline | 21.9 ms | 21.4 ms | 22.2 ms | median | 50 |
| <a id="cpu-party-mean-online-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-mean-online | 2.77 ms | 2.75 ms | 2.8 ms | median | 50 |
| <a id="cpu-party-offline-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-offline | 22.3 ms | 21.8 ms | 22.7 ms | median | 50 |
| <a id="cpu-party-online-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-online | 2.82 ms | 2.79 ms | 2.84 ms | median | 50 |
| <a id="in-bytes-keygen-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>in-bytes-keygen | 72 kB | 72 kB | 72 kB | mean | 50 |
| <a id="in-bytes-later-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>in-bytes-later | 23.9 kB | 23.2 kB | 46.7 kB | mean | 50 |
| <a id="in-bytes-offline-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>in-bytes-offline | 22.9 kB | 22.9 kB | 22.9 kB | mean | 50 |
| <a id="in-bytes-online-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>in-bytes-online | 912 B | 250 B | 23.8 kB | mean | 50 |
| <a id="rounds-keygen-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>rounds-keygen | 5 | 5 | 5 | mean | 50 |
| <a id="rounds-offline-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>rounds-offline | 2 | 2 | 2 | mean | 52 |
| <a id="rounds-online-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>rounds-online | 4.04 | 3 | 43 | mean | 50 |
| <a id="rounds-online-p90-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>rounds-online-p90 | 3.1 | 3 | 43 | p90 | 50 |
| <a id="rounds-pool-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>rounds-pool | 31 | 31 | 31 | mean | 51 |
| <a id="store-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>store | 35.7 kB | 35.7 kB | 35.7 kB | mean | 50 |
| <a id="store-pool-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>store-pool | 352 kB | 352 kB | 376 kB | mean | 50 |
| <a id="waits-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>waits | 0.06 | 0 | 2 | mean | 50 |
| <a id="wall-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>wall | 28.8 ms | 28.3 ms | 29.4 ms | median | 50 |
| <a id="wall-first-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>wall-first | 28.8 ms | 28.3 ms | 29.4 ms | median | 50 |
| <a id="wall-keygen-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>wall-keygen | 14.5 ms | 14.3 ms | 14.7 ms | median | 50 |
| <a id="wall-offline-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>wall-offline | 23.2 ms | 22.8 ms | 23.7 ms | median | 50 |
| <a id="wall-online-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>wall-online | 5.39 ms | 5.36 ms | 5.44 ms | median | 50 |
| <a id="wall-online-p90-t2-n3-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>wall-online-p90 | 5.71 ms | 5.39 ms | 40.1 ms | p90 | 50 |

<a id="t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>

## t = 2, n = 3, f = 1, form = three signers, pieces = Gaussian, images = grid, pool = 1024, block = 24

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>accept | 0.404 | 0.399 | 0.407 | mean | 2895 |
| <a id="attempts-used-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>attempts-used | 2.51 | 2.48 | 2.53 | mean | 1154 |
| <a id="bytes-first-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-first | 65.3 kB | 65.3 kB | 65.3 kB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-keygen | 23.6 kB | 23.6 kB | 23.6 kB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-later | 4.44 kB | 4.41 kB | 4.45 kB | mean | 1154 |
| <a id="bytes-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-offline | 2.42 kB | 2.41 kB | 2.44 kB | mean | 1154 |
| <a id="bytes-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-online | 2.01 kB | 2.01 kB | 2.02 kB | mean | 1154 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>coordinator-bytes-keygen | 211 kB | 211 kB | 211 kB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>coordinator-bytes-later | 14.7 kB | 14.6 kB | 14.8 kB | mean | 1154 |
| <a id="coordinator-bytes-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>coordinator-bytes-offline | 13.9 kB | 13.8 kB | 14 kB | mean | 1154 |
| <a id="coordinator-bytes-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>coordinator-bytes-online | 823 B | 821 B | 825 B | mean | 1154 |
| <a id="cpu-coordinator-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-coordinator | 1.91 ms | 1.91 ms | 1.92 ms | median | 1154 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-coordinator-keygen | 3.96 ms | 3.95 ms | 3.98 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-coordinator-offline | 120 µs | 120 µs | 120 µs | median | 1154 |
| <a id="cpu-coordinator-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-coordinator-online | 1.79 ms | 1.79 ms | 1.8 ms | median | 1154 |
| <a id="cpu-party-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party | 5.99 ms | 5.97 ms | 5.99 ms | median | 1154 |
| <a id="cpu-party-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-keygen | 14.1 ms | 14 ms | 14.1 ms | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-mean | 5.95 ms | 5.93 ms | 5.97 ms | median | 1154 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-mean-keygen | 13.1 ms | 13 ms | 13.1 ms | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-mean-offline | 4.04 ms | 4.02 ms | 4.05 ms | median | 1154 |
| <a id="cpu-party-mean-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-mean-online | 1.92 ms | 1.91 ms | 1.92 ms | median | 1154 |
| <a id="cpu-party-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-offline | 4.06 ms | 4.03 ms | 4.08 ms | median | 1154 |
| <a id="cpu-party-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-online | 1.95 ms | 1.95 ms | 1.96 ms | median | 1154 |
| <a id="in-bytes-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>in-bytes-keygen | 72 kB | 72 kB | 72 kB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>in-bytes-later | 4.9 kB | 4.87 kB | 4.93 kB | mean | 1154 |
| <a id="in-bytes-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>in-bytes-offline | 4.63 kB | 4.59 kB | 4.66 kB | mean | 1154 |
| <a id="in-bytes-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>in-bytes-online | 274 B | 274 B | 275 B | mean | 1154 |
| <a id="rounds-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 129 |
| <a id="rounds-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-online | 3.16 | 3.15 | 3.17 | mean | 1154 |
| <a id="rounds-online-p90-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-online-p90 | 3 | 3 | 11 | p90 | 1154 |
| <a id="rounds-pool-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-pool | 32 | 32 | 32 | mean | 6 |
| <a id="store-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>store | 35.7 kB | 35.7 kB | 35.7 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>store-pool | 1.31 MB | 1.31 MB | 1.31 MB | mean | 3 |
| <a id="verify-bytes-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>verify-time | 200 µs | 199 µs | 200 µs | median | 992 |
| <a id="waits-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>waits | 0 | 0 | 0 | mean | 1154 |
| <a id="wall-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall | 8.02 ms | 7.99 ms | 8.04 ms | median | 1154 |
| <a id="wall-first-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-first | 151 ms | 151 ms | 152 ms | median | 3 |
| <a id="wall-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-keygen | 19 ms | 18.9 ms | 19.3 ms | median | 3 |
| <a id="wall-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-offline | 4.27 ms | 4.24 ms | 4.28 ms | median | 1154 |
| <a id="wall-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-online | 3.75 ms | 3.75 ms | 3.77 ms | median | 1154 |
| <a id="wall-online-p90-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-online-p90 | 3.74 ms | 3.56 ms | 13.8 ms | p90 | 1154 |

<a id="t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>

## t = 2, n = 3, f = 1, form = three signers, images = grid, pool = 1024, block = 24

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>accept | 0.273 | 0.257 | 0.289 | mean | 2660 |
| <a id="attempts-used-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>attempts-used | 3.75 | 3.49 | 4.03 | mean | 709 |
| <a id="bytes-first-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-first | 53.5 kB | 53.4 kB | 53.5 kB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-keygen | 23.6 kB | 23.6 kB | 23.6 kB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-later | 5.67 kB | 5.4 kB | 5.96 kB | mean | 709 |
| <a id="bytes-offline-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-offline | 3.58 kB | 3.34 kB | 3.85 kB | mean | 709 |
| <a id="bytes-online-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-online | 2.09 kB | 2.06 kB | 2.11 kB | mean | 709 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>coordinator-bytes-keygen | 211 kB | 211 kB | 211 kB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>coordinator-bytes-later | 21.6 kB | 20.2 kB | 23.2 kB | mean | 709 |
| <a id="coordinator-bytes-offline-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>coordinator-bytes-offline | 20.7 kB | 19.3 kB | 22.3 kB | mean | 709 |
| <a id="coordinator-bytes-online-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>coordinator-bytes-online | 905 B | 892 B | 917 B | mean | 709 |
| <a id="cpu-coordinator-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-coordinator | 2.9 ms | 2.88 ms | 2.94 ms | median | 709 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-coordinator-keygen | 3.98 ms | 3.95 ms | 4.05 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-coordinator-offline | 179 µs | 173 µs | 186 µs | median | 709 |
| <a id="cpu-coordinator-online-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-coordinator-online | 2.72 ms | 2.7 ms | 2.75 ms | median | 709 |
| <a id="cpu-party-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party | 8.45 ms | 8.27 ms | 8.72 ms | median | 709 |
| <a id="cpu-party-keygen-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-keygen | 9.37 ms | 9.37 ms | 9.48 ms | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-mean | 8.44 ms | 8.25 ms | 8.7 ms | median | 709 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-mean-keygen | 9.2 ms | 9.08 ms | 9.26 ms | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-mean-offline | 5.51 ms | 5.35 ms | 5.74 ms | median | 709 |
| <a id="cpu-party-mean-online-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-mean-online | 2.92 ms | 2.91 ms | 2.96 ms | median | 709 |
| <a id="cpu-party-offline-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-offline | 5.53 ms | 5.36 ms | 5.76 ms | median | 709 |
| <a id="cpu-party-online-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-online | 2.94 ms | 2.93 ms | 2.98 ms | median | 709 |
| <a id="in-bytes-keygen-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>in-bytes-keygen | 72 kB | 72 kB | 72 kB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>in-bytes-later | 7.21 kB | 6.72 kB | 7.73 kB | mean | 709 |
| <a id="in-bytes-offline-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>in-bytes-offline | 6.91 kB | 6.43 kB | 7.43 kB | mean | 709 |
| <a id="in-bytes-online-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>in-bytes-online | 302 B | 297 B | 306 B | mean | 709 |
| <a id="rounds-keygen-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 131 |
| <a id="rounds-online-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-online | 3.17 | 3.12 | 3.23 | mean | 709 |
| <a id="rounds-online-p90-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-online-p90 | 3 | 3 | 7 | p90 | 709 |
| <a id="rounds-pool-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-pool | 31 | 31 | 31 | mean | 6 |
| <a id="store-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>store | 35.7 kB | 35.7 kB | 35.7 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>store-pool | 1.55 MB | 1.55 MB | 1.55 MB | mean | 3 |
| <a id="verify-bytes-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>verify-time | 200 µs | 200 µs | 200 µs | median | 992 |
| <a id="waits-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>waits | 0 | 0 | 0 | mean | 709 |
| <a id="wall-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>wall | 11.5 ms | 11.3 ms | 11.8 ms | median | 709 |
| <a id="wall-first-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-first | 120 ms | 120 ms | 121 ms | median | 3 |
| <a id="wall-keygen-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-keygen | 14.1 ms | 14 ms | 14.3 ms | median | 3 |
| <a id="wall-offline-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-offline | 5.81 ms | 5.63 ms | 6.04 ms | median | 709 |
| <a id="wall-online-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-online | 5.69 ms | 5.66 ms | 5.76 ms | median | 709 |
| <a id="wall-online-p90-t2-n3-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-online-p90 | 5.68 ms | 5.35 ms | 13.3 ms | p90 | 709 |

<a id="t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>

## t = 2, n = 3, f = 1, form = three signers, pieces = Gaussian, pool = 1024, block = 24

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>accept | 0.392 | 0.39 | 0.394 | mean | 2978 |
| <a id="attempts-used-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>attempts-used | 2.61 | 2.6 | 2.63 | mean | 1139 |
| <a id="bytes-first-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-first | 67.6 kB | 67.6 kB | 67.6 kB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-keygen | 23.6 kB | 23.6 kB | 23.6 kB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-later | 4.81 kB | 4.77 kB | 4.83 kB | mean | 1139 |
| <a id="bytes-offline-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-offline | 2.77 kB | 2.76 kB | 2.79 kB | mean | 1139 |
| <a id="bytes-online-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-online | 2.03 kB | 2.02 kB | 2.05 kB | mean | 1139 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>coordinator-bytes-keygen | 211 kB | 211 kB | 211 kB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>coordinator-bytes-later | 16.8 kB | 16.7 kB | 16.9 kB | mean | 1139 |
| <a id="coordinator-bytes-offline-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>coordinator-bytes-offline | 16 kB | 15.9 kB | 16.1 kB | mean | 1139 |
| <a id="coordinator-bytes-online-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>coordinator-bytes-online | 831 B | 824 B | 836 B | mean | 1139 |
| <a id="cpu-coordinator-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-coordinator | 1.94 ms | 1.94 ms | 1.95 ms | median | 1139 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-coordinator-keygen | 5.27 ms | 5.27 ms | 5.32 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-coordinator-offline | 131 µs | 130 µs | 131 µs | median | 1139 |
| <a id="cpu-coordinator-online-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-coordinator-online | 1.81 ms | 1.81 ms | 1.82 ms | median | 1139 |
| <a id="cpu-party-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party | 4.05 ms | 4.04 ms | 4.08 ms | median | 1139 |
| <a id="cpu-party-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-keygen | 17 ms | 17 ms | 17.1 ms | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-mean | 4 ms | 3.99 ms | 4.02 ms | median | 1139 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-mean-keygen | 16.1 ms | 16 ms | 16.2 ms | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-mean-offline | 2.06 ms | 2.05 ms | 2.07 ms | median | 1139 |
| <a id="cpu-party-mean-online-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-mean-online | 1.94 ms | 1.93 ms | 1.95 ms | median | 1139 |
| <a id="cpu-party-offline-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-offline | 2.07 ms | 2.07 ms | 2.08 ms | median | 1139 |
| <a id="cpu-party-online-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-online | 1.98 ms | 1.97 ms | 1.99 ms | median | 1139 |
| <a id="in-bytes-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>in-bytes-keygen | 72 kB | 72 kB | 72 kB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>in-bytes-later | 5.6 kB | 5.57 kB | 5.64 kB | mean | 1139 |
| <a id="in-bytes-offline-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>in-bytes-offline | 5.33 kB | 5.29 kB | 5.36 kB | mean | 1139 |
| <a id="in-bytes-online-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>in-bytes-online | 277 B | 275 B | 279 B | mean | 1139 |
| <a id="rounds-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 131 |
| <a id="rounds-online-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-online | 3.19 | 3.16 | 3.21 | mean | 1139 |
| <a id="rounds-online-p90-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-online-p90 | 4 | 3 | 9 | p90 | 1139 |
| <a id="rounds-pool-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-pool | 32 | 32 | 32 | mean | 6 |
| <a id="store-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>store | 35.7 kB | 35.7 kB | 35.7 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>store-pool | 1.31 MB | 1.31 MB | 1.31 MB | mean | 3 |
| <a id="verify-bytes-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>waits | 0 | 0 | 0 | mean | 1139 |
| <a id="wall-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall | 6.01 ms | 5.99 ms | 6.04 ms | median | 1139 |
| <a id="wall-first-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-first | 135 ms | 134 ms | 135 ms | median | 3 |
| <a id="wall-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-keygen | 23.7 ms | 23.6 ms | 23.7 ms | median | 3 |
| <a id="wall-offline-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-offline | 2.21 ms | 2.2 ms | 2.22 ms | median | 1139 |
| <a id="wall-online-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-online | 3.8 ms | 3.79 ms | 3.82 ms | median | 1139 |
| <a id="wall-online-p90-t2-n3-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-online-p90 | 4.71 ms | 3.56 ms | 10.5 ms | p90 | 1139 |

<a id="t2-n3-f1-form-three-signers-pool1024-block24"></a>

## t = 2, n = 3, f = 1, form = three signers, pool = 1024, block = 24

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-form-three-signers-pool1024-block24"></a>accept | 0.282 | 0.271 | 0.291 | mean | 2571 |
| <a id="attempts-used-t2-n3-f1-form-three-signers-pool1024-block24"></a>attempts-used | 3.61 | 3.52 | 3.73 | mean | 712 |
| <a id="bytes-first-t2-n3-f1-form-three-signers-pool1024-block24"></a>bytes-first | 55.7 kB | 55.7 kB | 55.7 kB | mean | 3 |
| <a id="bytes-keygen-t2-n3-f1-form-three-signers-pool1024-block24"></a>bytes-keygen | 23.6 kB | 23.6 kB | 23.6 kB | mean | 3 |
| <a id="bytes-later-t2-n3-f1-form-three-signers-pool1024-block24"></a>bytes-later | 5.88 kB | 5.81 kB | 5.99 kB | mean | 712 |
| <a id="bytes-offline-t2-n3-f1-form-three-signers-pool1024-block24"></a>bytes-offline | 3.77 kB | 3.62 kB | 3.92 kB | mean | 712 |
| <a id="bytes-online-t2-n3-f1-form-three-signers-pool1024-block24"></a>bytes-online | 2.11 kB | 2.07 kB | 2.19 kB | mean | 712 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-form-three-signers-pool1024-block24"></a>coordinator-bytes-keygen | 211 kB | 211 kB | 211 kB | mean | 3 |
| <a id="coordinator-bytes-later-t2-n3-f1-form-three-signers-pool1024-block24"></a>coordinator-bytes-later | 22.9 kB | 22.4 kB | 23.6 kB | mean | 712 |
| <a id="coordinator-bytes-offline-t2-n3-f1-form-three-signers-pool1024-block24"></a>coordinator-bytes-offline | 21.8 kB | 20.9 kB | 22.7 kB | mean | 712 |
| <a id="coordinator-bytes-online-t2-n3-f1-form-three-signers-pool1024-block24"></a>coordinator-bytes-online | 1.1 kB | 897 B | 1.5 kB | mean | 712 |
| <a id="cpu-coordinator-t2-n3-f1-form-three-signers-pool1024-block24"></a>cpu-coordinator | 2.9 ms | 2.89 ms | 2.91 ms | median | 712 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-form-three-signers-pool1024-block24"></a>cpu-coordinator-keygen | 5.29 ms | 5.28 ms | 5.37 ms | median | 3 |
| <a id="cpu-coordinator-offline-t2-n3-f1-form-three-signers-pool1024-block24"></a>cpu-coordinator-offline | 181 µs | 176 µs | 184 µs | median | 712 |
| <a id="cpu-coordinator-online-t2-n3-f1-form-three-signers-pool1024-block24"></a>cpu-coordinator-online | 2.72 ms | 2.71 ms | 2.73 ms | median | 712 |
| <a id="cpu-party-t2-n3-f1-form-three-signers-pool1024-block24"></a>cpu-party | 5.64 ms | 5.63 ms | 5.69 ms | median | 712 |
| <a id="cpu-party-keygen-t2-n3-f1-form-three-signers-pool1024-block24"></a>cpu-party-keygen | 13.2 ms | 13 ms | 13.4 ms | median | 3 |
| <a id="cpu-party-mean-t2-n3-f1-form-three-signers-pool1024-block24"></a>cpu-party-mean | 5.63 ms | 5.61 ms | 5.67 ms | median | 712 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-form-three-signers-pool1024-block24"></a>cpu-party-mean-keygen | 12.7 ms | 12.5 ms | 12.7 ms | median | 3 |
| <a id="cpu-party-mean-offline-t2-n3-f1-form-three-signers-pool1024-block24"></a>cpu-party-mean-offline | 2.7 ms | 2.66 ms | 2.74 ms | median | 712 |
| <a id="cpu-party-mean-online-t2-n3-f1-form-three-signers-pool1024-block24"></a>cpu-party-mean-online | 2.93 ms | 2.91 ms | 2.97 ms | median | 712 |
| <a id="cpu-party-offline-t2-n3-f1-form-three-signers-pool1024-block24"></a>cpu-party-offline | 2.71 ms | 2.67 ms | 2.75 ms | median | 712 |
| <a id="cpu-party-online-t2-n3-f1-form-three-signers-pool1024-block24"></a>cpu-party-online | 2.95 ms | 2.93 ms | 2.98 ms | median | 712 |
| <a id="in-bytes-keygen-t2-n3-f1-form-three-signers-pool1024-block24"></a>in-bytes-keygen | 72 kB | 72 kB | 72 kB | mean | 3 |
| <a id="in-bytes-later-t2-n3-f1-form-three-signers-pool1024-block24"></a>in-bytes-later | 7.65 kB | 7.48 kB | 7.88 kB | mean | 712 |
| <a id="in-bytes-offline-t2-n3-f1-form-three-signers-pool1024-block24"></a>in-bytes-offline | 7.28 kB | 6.98 kB | 7.58 kB | mean | 712 |
| <a id="in-bytes-online-t2-n3-f1-form-three-signers-pool1024-block24"></a>in-bytes-online | 366 B | 299 B | 502 B | mean | 712 |
| <a id="rounds-keygen-t2-n3-f1-form-three-signers-pool1024-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t2-n3-f1-form-three-signers-pool1024-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 122 |
| <a id="rounds-online-t2-n3-f1-form-three-signers-pool1024-block24"></a>rounds-online | 3.16 | 3.13 | 3.19 | mean | 712 |
| <a id="rounds-online-p90-t2-n3-f1-form-three-signers-pool1024-block24"></a>rounds-online-p90 | 3 | 3 | 13 | p90 | 712 |
| <a id="rounds-pool-t2-n3-f1-form-three-signers-pool1024-block24"></a>rounds-pool | 31 | 31 | 31 | mean | 6 |
| <a id="store-t2-n3-f1-form-three-signers-pool1024-block24"></a>store | 35.7 kB | 35.7 kB | 35.7 kB | mean | 3 |
| <a id="store-pool-t2-n3-f1-form-three-signers-pool1024-block24"></a>store-pool | 1.55 MB | 1.55 MB | 1.55 MB | mean | 3 |
| <a id="verify-bytes-t2-n3-f1-form-three-signers-pool1024-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t2-n3-f1-form-three-signers-pool1024-block24"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t2-n3-f1-form-three-signers-pool1024-block24"></a>waits | 0.0014 | 0 | 0.00426 | mean | 712 |
| <a id="wall-t2-n3-f1-form-three-signers-pool1024-block24"></a>wall | 8.62 ms | 8.58 ms | 8.65 ms | median | 712 |
| <a id="wall-first-t2-n3-f1-form-three-signers-pool1024-block24"></a>wall-first | 103 ms | 103 ms | 103 ms | median | 3 |
| <a id="wall-keygen-t2-n3-f1-form-three-signers-pool1024-block24"></a>wall-keygen | 19.4 ms | 19.1 ms | 19.7 ms | median | 3 |
| <a id="wall-offline-t2-n3-f1-form-three-signers-pool1024-block24"></a>wall-offline | 2.91 ms | 2.86 ms | 2.95 ms | median | 712 |
| <a id="wall-online-t2-n3-f1-form-three-signers-pool1024-block24"></a>wall-online | 5.69 ms | 5.66 ms | 5.74 ms | median | 712 |
| <a id="wall-online-p90-t2-n3-f1-form-three-signers-pool1024-block24"></a>wall-online-p90 | 5.5 ms | 5.34 ms | 36.5 ms | p90 | 712 |

<a id="t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>

## t = 2, n = 3, f = 1, form = three signers, pieces = Gaussian, images = grid, stock = for one signature, pool = 16, block = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>accept | 0.333 | 0.111 | 1 | mean | 150 |
| <a id="attempts-used-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>attempts-used | 3 | 1 | 9 | mean | 50 |
| <a id="bytes-first-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>bytes-first | 12.7 kB | 12.4 kB | 19.9 kB | mean | 50 |
| <a id="bytes-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>bytes-keygen | 23.6 kB | 23.6 kB | 23.6 kB | mean | 50 |
| <a id="bytes-later-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>bytes-later | 12.7 kB | 12.4 kB | 19.9 kB | mean | 50 |
| <a id="bytes-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>bytes-offline | 10.4 kB | 10.4 kB | 10.4 kB | mean | 50 |
| <a id="bytes-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>bytes-online | 2.29 kB | 1.98 kB | 9.48 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>coordinator-bytes-keygen | 211 kB | 211 kB | 211 kB | mean | 50 |
| <a id="coordinator-bytes-later-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>coordinator-bytes-later | 56.7 kB | 54.9 kB | 98.3 kB | mean | 50 |
| <a id="coordinator-bytes-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>coordinator-bytes-offline | 54.2 kB | 54.2 kB | 54.2 kB | mean | 50 |
| <a id="coordinator-bytes-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>coordinator-bytes-online | 2.46 kB | 720 B | 44.1 kB | mean | 50 |
| <a id="cpu-coordinator-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-coordinator | 2.28 ms | 2.27 ms | 2.31 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-coordinator-keygen | 3.94 ms | 3.93 ms | 3.95 ms | median | 50 |
| <a id="cpu-coordinator-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-coordinator-offline | 568 µs | 557 µs | 573 µs | median | 50 |
| <a id="cpu-coordinator-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-coordinator-online | 1.72 ms | 1.7 ms | 1.74 ms | median | 50 |
| <a id="cpu-party-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party | 22.2 ms | 21.9 ms | 22.9 ms | median | 50 |
| <a id="cpu-party-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-keygen | 14 ms | 13.9 ms | 14.3 ms | median | 50 |
| <a id="cpu-party-mean-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-mean | 21.8 ms | 21.3 ms | 22.2 ms | median | 50 |
| <a id="cpu-party-mean-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-mean-keygen | 13.2 ms | 13.1 ms | 13.3 ms | median | 50 |
| <a id="cpu-party-mean-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-mean-offline | 20 ms | 19.4 ms | 20.3 ms | median | 50 |
| <a id="cpu-party-mean-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-mean-online | 1.79 ms | 1.78 ms | 1.82 ms | median | 50 |
| <a id="cpu-party-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-offline | 20.3 ms | 20 ms | 21 ms | median | 50 |
| <a id="cpu-party-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-online | 1.85 ms | 1.82 ms | 1.87 ms | median | 50 |
| <a id="in-bytes-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>in-bytes-keygen | 72 kB | 72 kB | 72 kB | mean | 50 |
| <a id="in-bytes-later-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>in-bytes-later | 18.9 kB | 18.3 kB | 32.8 kB | mean | 50 |
| <a id="in-bytes-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>in-bytes-offline | 18.1 kB | 18.1 kB | 18.1 kB | mean | 50 |
| <a id="in-bytes-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>in-bytes-online | 821 B | 240 B | 14.7 kB | mean | 50 |
| <a id="rounds-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>rounds-keygen | 5 | 5 | 5 | mean | 50 |
| <a id="rounds-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>rounds-offline | 2 | 2 | 2 | mean | 52 |
| <a id="rounds-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>rounds-online | 3.38 | 3 | 9 | mean | 50 |
| <a id="rounds-online-p90-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>rounds-online-p90 | 4 | 3 | 9 | p90 | 50 |
| <a id="rounds-pool-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>rounds-pool | 32 | 32 | 32 | mean | 50 |
| <a id="store-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>store | 35.7 kB | 35.7 kB | 35.7 kB | mean | 50 |
| <a id="store-pool-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>store-pool | 262 kB | 262 kB | 262 kB | mean | 50 |
| <a id="waits-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>waits | 0.04 | 0 | 1 | mean | 50 |
| <a id="wall-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>wall | 25 ms | 24.5 ms | 25.7 ms | median | 50 |
| <a id="wall-first-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>wall-first | 25 ms | 24.5 ms | 25.7 ms | median | 50 |
| <a id="wall-keygen-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>wall-keygen | 19.2 ms | 19 ms | 19.5 ms | median | 50 |
| <a id="wall-offline-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>wall-offline | 21.3 ms | 20.9 ms | 21.9 ms | median | 50 |
| <a id="wall-online-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>wall-online | 3.57 ms | 3.53 ms | 3.6 ms | median | 50 |
| <a id="wall-online-p90-t2-n3-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>wall-online-p90 | 4.88 ms | 3.57 ms | 21.4 ms | p90 | 50 |

<a id="t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>

## t = 3, n = 4, f = 1, form = two pairs, images = grid, stock = for one signature, pool = 16, block = 10

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>accept | 0.333 | 0.125 | 1 | mean | 156 |
| <a id="attempts-used-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>attempts-used | 3.12 | 1 | 8 | mean | 50 |
| <a id="bytes-first-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>bytes-first | 10.4 kB | 10.3 kB | 12.3 kB | mean | 50 |
| <a id="bytes-keygen-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>bytes-keygen | 21.1 kB | 21.1 kB | 21.1 kB | mean | 50 |
| <a id="bytes-later-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>bytes-later | 10.4 kB | 10.3 kB | 12.3 kB | mean | 50 |
| <a id="bytes-offline-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>bytes-offline | 8.37 kB | 8.37 kB | 8.37 kB | mean | 50 |
| <a id="bytes-online-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>bytes-online | 2.03 kB | 1.95 kB | 3.91 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>coordinator-bytes-keygen | 310 kB | 310 kB | 310 kB | mean | 50 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>coordinator-bytes-later | 69 kB | 69 kB | 69.7 kB | mean | 50 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>coordinator-bytes-offline | 68.2 kB | 68.2 kB | 68.2 kB | mean | 50 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>coordinator-bytes-online | 798 B | 768 B | 1.5 kB | mean | 50 |
| <a id="cpu-coordinator-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>cpu-coordinator | 2.8 ms | 2.77 ms | 2.83 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>cpu-coordinator-keygen | 4.72 ms | 4.71 ms | 4.75 ms | median | 50 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>cpu-coordinator-offline | 772 µs | 762 µs | 796 µs | median | 50 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>cpu-coordinator-online | 2.02 ms | 2 ms | 2.05 ms | median | 50 |
| <a id="cpu-party-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>cpu-party | 17.8 ms | 15.9 ms | 19.1 ms | median | 50 |
| <a id="cpu-party-keygen-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>cpu-party-keygen | 10.6 ms | 10.4 ms | 10.8 ms | median | 50 |
| <a id="cpu-party-mean-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>cpu-party-mean | 16.2 ms | 14.3 ms | 17.4 ms | median | 50 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>cpu-party-mean-keygen | 10.2 ms | 10.1 ms | 10.3 ms | median | 50 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>cpu-party-mean-offline | 14.1 ms | 12.2 ms | 15.4 ms | median | 50 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>cpu-party-mean-online | 1.97 ms | 1.96 ms | 1.99 ms | median | 50 |
| <a id="cpu-party-offline-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>cpu-party-offline | 15.8 ms | 13.4 ms | 17 ms | median | 50 |
| <a id="cpu-party-online-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>cpu-party-online | 2.01 ms | 2 ms | 2.04 ms | median | 50 |
| <a id="in-bytes-keygen-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>in-bytes-keygen | 79.9 kB | 79.9 kB | 79.9 kB | mean | 50 |
| <a id="in-bytes-later-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>in-bytes-later | 17.3 kB | 17.2 kB | 17.4 kB | mean | 50 |
| <a id="in-bytes-offline-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>in-bytes-offline | 17.1 kB | 17.1 kB | 17.1 kB | mean | 50 |
| <a id="in-bytes-online-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>in-bytes-online | 200 B | 192 B | 375 B | mean | 50 |
| <a id="rounds-keygen-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>rounds-keygen | 5 | 5 | 5 | mean | 50 |
| <a id="rounds-offline-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>rounds-offline | 2 | 2 | 2 | mean | 50 |
| <a id="rounds-online-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>rounds-online | 3.14 | 3 | 6 | mean | 50 |
| <a id="rounds-online-p90-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>rounds-online-p90 | 3 | 3 | 6 | p90 | 50 |
| <a id="rounds-pool-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>rounds-pool | 1 | 1 | 1 | mean | 50 |
| <a id="store-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>store | 39.5 kB | 39.5 kB | 39.5 kB | mean | 50 |
| <a id="store-pool-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>store-pool | 192 kB | 192 kB | 192 kB | mean | 50 |
| <a id="waits-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>waits | 0 | 0 | 0 | mean | 50 |
| <a id="wall-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>wall | 20.7 ms | 18.7 ms | 21.9 ms | median | 50 |
| <a id="wall-first-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>wall-first | 20.7 ms | 18.7 ms | 21.9 ms | median | 50 |
| <a id="wall-keygen-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>wall-keygen | 16.1 ms | 15.9 ms | 16.5 ms | median | 50 |
| <a id="wall-offline-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>wall-offline | 16.6 ms | 14.2 ms | 17.8 ms | median | 50 |
| <a id="wall-online-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>wall-online | 4.04 ms | 4.01 ms | 4.09 ms | median | 50 |
| <a id="wall-online-p90-t3-n4-f1-form-two-pairs-images-grid-stock-for-one-signature-pool16-block10"></a>wall-online-p90 | 4.13 ms | 4.04 ms | 7.9 ms | p90 | 50 |

<a id="t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>

## t = 3, n = 4, f = 1, form = three signers, images = grid, stock = for one signature, pool = 16, block = 11

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>accept | 0.301 | 0.0526 | 1 | mean | 166 |
| <a id="attempts-used-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>attempts-used | 3.32 | 1 | 19 | mean | 50 |
| <a id="bytes-first-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>bytes-first | 15.1 kB | 14.8 kB | 32.6 kB | mean | 50 |
| <a id="bytes-keygen-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>bytes-keygen | 30 kB | 30 kB | 30 kB | mean | 50 |
| <a id="bytes-later-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>bytes-later | 15.1 kB | 14.8 kB | 32.6 kB | mean | 50 |
| <a id="bytes-offline-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>bytes-offline | 12.7 kB | 12.7 kB | 12.7 kB | mean | 50 |
| <a id="bytes-online-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>bytes-online | 2.39 kB | 2.03 kB | 19.9 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>coordinator-bytes-keygen | 377 kB | 377 kB | 377 kB | mean | 50 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>coordinator-bytes-later | 71.5 kB | 69.6 kB | 167 kB | mean | 50 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>coordinator-bytes-offline | 68.8 kB | 68.8 kB | 68.8 kB | mean | 50 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>coordinator-bytes-online | 2.69 kB | 750 B | 97.9 kB | mean | 50 |
| <a id="cpu-coordinator-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-coordinator | 3.27 ms | 3.23 ms | 3.28 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-coordinator-keygen | 4.52 ms | 4.5 ms | 4.54 ms | median | 50 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-coordinator-offline | 704 µs | 696 µs | 716 µs | median | 50 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-coordinator-online | 2.56 ms | 2.53 ms | 2.58 ms | median | 50 |
| <a id="cpu-party-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party | 24.9 ms | 24.5 ms | 25.5 ms | median | 50 |
| <a id="cpu-party-keygen-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-keygen | 10.7 ms | 10.6 ms | 11 ms | median | 50 |
| <a id="cpu-party-mean-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-mean | 24.5 ms | 24.1 ms | 25 ms | median | 50 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-mean-keygen | 10.3 ms | 10.2 ms | 10.4 ms | median | 50 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-mean-offline | 21.7 ms | 21.3 ms | 22.2 ms | median | 50 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-mean-online | 2.74 ms | 2.71 ms | 2.76 ms | median | 50 |
| <a id="cpu-party-offline-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-offline | 22.2 ms | 21.6 ms | 22.7 ms | median | 50 |
| <a id="cpu-party-online-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>cpu-party-online | 2.77 ms | 2.74 ms | 2.8 ms | median | 50 |
| <a id="in-bytes-keygen-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>in-bytes-keygen | 96.7 kB | 96.7 kB | 96.7 kB | mean | 50 |
| <a id="in-bytes-later-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>in-bytes-later | 23.8 kB | 23.2 kB | 55.6 kB | mean | 50 |
| <a id="in-bytes-offline-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>in-bytes-offline | 22.9 kB | 22.9 kB | 22.9 kB | mean | 50 |
| <a id="in-bytes-online-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>in-bytes-online | 898 B | 250 B | 32.6 kB | mean | 50 |
| <a id="rounds-keygen-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>rounds-keygen | 5 | 5 | 5 | mean | 50 |
| <a id="rounds-offline-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>rounds-offline | 2 | 2 | 2 | mean | 52 |
| <a id="rounds-online-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>rounds-online | 3.82 | 3 | 44 | mean | 50 |
| <a id="rounds-online-p90-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>rounds-online-p90 | 3 | 3 | 44 | p90 | 50 |
| <a id="rounds-pool-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>rounds-pool | 31 | 31 | 31 | mean | 51 |
| <a id="store-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>store | 47.6 kB | 47.6 kB | 47.6 kB | mean | 50 |
| <a id="store-pool-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>store-pool | 352 kB | 352 kB | 376 kB | mean | 50 |
| <a id="waits-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>waits | 0.04 | 0 | 2 | mean | 50 |
| <a id="wall-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>wall | 28.6 ms | 28 ms | 29.1 ms | median | 50 |
| <a id="wall-first-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>wall-first | 28.6 ms | 28 ms | 29.1 ms | median | 50 |
| <a id="wall-keygen-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>wall-keygen | 16.6 ms | 16.3 ms | 16.9 ms | median | 50 |
| <a id="wall-offline-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>wall-offline | 23.2 ms | 22.6 ms | 23.7 ms | median | 50 |
| <a id="wall-online-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>wall-online | 5.34 ms | 5.28 ms | 5.38 ms | median | 50 |
| <a id="wall-online-p90-t3-n4-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block11"></a>wall-online-p90 | 5.41 ms | 5.34 ms | 45.5 ms | p90 | 50 |

<a id="t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>

## t = 3, n = 4, f = 1, form = three signers, pieces = Gaussian, images = grid, pool = 1024, block = 24

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>accept | 0.37 | 0.351 | 0.39 | mean | 2973 |
| <a id="attempts-used-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>attempts-used | 2.73 | 2.6 | 2.89 | mean | 1088 |
| <a id="bytes-first-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-first | 53.3 kB | 53.3 kB | 53.3 kB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-keygen | 30 kB | 30 kB | 30 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-later | 4.46 kB | 4.35 kB | 4.62 kB | mean | 1088 |
| <a id="bytes-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-offline | 2.56 kB | 2.46 kB | 2.68 kB | mean | 1088 |
| <a id="bytes-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-online | 1.9 kB | 1.88 kB | 1.94 kB | mean | 1088 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>coordinator-bytes-keygen | 377 kB | 377 kB | 377 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>coordinator-bytes-later | 15.8 kB | 15.1 kB | 16.6 kB | mean | 1088 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>coordinator-bytes-offline | 14.9 kB | 14.3 kB | 15.5 kB | mean | 1088 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>coordinator-bytes-online | 897 B | 813 B | 1.07 kB | mean | 1088 |
| <a id="cpu-coordinator-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-coordinator | 1.95 ms | 1.94 ms | 1.98 ms | median | 1088 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-coordinator-keygen | 4.46 ms | 4.44 ms | 4.47 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-coordinator-offline | 129 µs | 126 µs | 131 µs | median | 1088 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-coordinator-online | 1.82 ms | 1.81 ms | 1.85 ms | median | 1088 |
| <a id="cpu-party-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party | 6.1 ms | 6.03 ms | 6.27 ms | median | 1088 |
| <a id="cpu-party-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-keygen | 17.1 ms | 17.1 ms | 17.2 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-mean | 6.07 ms | 6 ms | 6.24 ms | median | 1088 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-mean-keygen | 15.3 ms | 15.2 ms | 15.4 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-mean-offline | 4.11 ms | 4.05 ms | 4.21 ms | median | 1088 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-mean-online | 1.95 ms | 1.95 ms | 2.03 ms | median | 1088 |
| <a id="cpu-party-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-offline | 4.12 ms | 4.05 ms | 4.21 ms | median | 1088 |
| <a id="cpu-party-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-online | 1.98 ms | 1.98 ms | 2.06 ms | median | 1088 |
| <a id="in-bytes-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>in-bytes-keygen | 96.7 kB | 96.7 kB | 96.7 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>in-bytes-later | 5.25 kB | 5.02 kB | 5.54 kB | mean | 1088 |
| <a id="in-bytes-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>in-bytes-offline | 4.95 kB | 4.75 kB | 5.18 kB | mean | 1088 |
| <a id="in-bytes-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>in-bytes-online | 299 B | 271 B | 355 B | mean | 1088 |
| <a id="rounds-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 129 |
| <a id="rounds-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-online | 3.17 | 3.14 | 3.23 | mean | 1088 |
| <a id="rounds-online-p90-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-online-p90 | 4 | 3 | 12 | p90 | 1088 |
| <a id="rounds-pool-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-pool | 31 | 31 | 31 | mean | 6 |
| <a id="store-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>store | 47.6 kB | 47.6 kB | 47.6 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>store-pool | 1.31 MB | 1.31 MB | 1.31 MB | mean | 3 |
| <a id="verify-bytes-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>waits | 0.000919 | 0 | 0.00285 | mean | 1088 |
| <a id="wall-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall | 8.16 ms | 8.09 ms | 8.38 ms | median | 1088 |
| <a id="wall-first-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-first | 117 ms | 116 ms | 118 ms | median | 3 |
| <a id="wall-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-keygen | 22.8 ms | 22.7 ms | 23 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-offline | 4.34 ms | 4.27 ms | 4.44 ms | median | 1088 |
| <a id="wall-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-online | 3.82 ms | 3.82 ms | 3.94 ms | median | 1088 |
| <a id="wall-online-p90-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-online-p90 | 5.9 ms | 3.52 ms | 38.5 ms | p90 | 1088 |

<a id="t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>

## t = 3, n = 4, f = 1, form = three signers, images = grid, pool = 1024, block = 24

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>accept | 0.248 | 0.236 | 0.262 | mean | 2775 |
| <a id="attempts-used-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>attempts-used | 4.15 | 4 | 4.29 | mean | 669 |
| <a id="bytes-first-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-first | 53.4 kB | 53.4 kB | 53.4 kB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-keygen | 30 kB | 30 kB | 30 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-later | 6.07 kB | 5.98 kB | 6.17 kB | mean | 669 |
| <a id="bytes-offline-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-offline | 3.95 kB | 3.83 kB | 4.08 kB | mean | 669 |
| <a id="bytes-online-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-online | 2.12 kB | 2.09 kB | 2.15 kB | mean | 669 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>coordinator-bytes-keygen | 377 kB | 377 kB | 377 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>coordinator-bytes-later | 23.8 kB | 23.1 kB | 24.5 kB | mean | 669 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>coordinator-bytes-offline | 22.9 kB | 22.1 kB | 23.6 kB | mean | 669 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>coordinator-bytes-online | 911 B | 900 B | 927 B | mean | 669 |
| <a id="cpu-coordinator-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-coordinator | 3.03 ms | 3.03 ms | 3.03 ms | median | 669 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-coordinator-keygen | 4.45 ms | 4.45 ms | 4.49 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-coordinator-offline | 198 µs | 195 µs | 201 µs | median | 669 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-coordinator-online | 2.83 ms | 2.82 ms | 2.84 ms | median | 669 |
| <a id="cpu-party-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party | 9.18 ms | 9.09 ms | 9.25 ms | median | 669 |
| <a id="cpu-party-keygen-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-keygen | 11 ms | 10.8 ms | 11.1 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-mean | 9.17 ms | 9.08 ms | 9.23 ms | median | 669 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-mean-keygen | 10.5 ms | 10.4 ms | 10.6 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-mean-offline | 6.11 ms | 6 ms | 6.17 ms | median | 669 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-mean-online | 3.06 ms | 3.06 ms | 3.08 ms | median | 669 |
| <a id="cpu-party-offline-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-offline | 6.13 ms | 6.02 ms | 6.19 ms | median | 669 |
| <a id="cpu-party-online-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-online | 3.09 ms | 3.08 ms | 3.1 ms | median | 669 |
| <a id="in-bytes-keygen-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>in-bytes-keygen | 96.7 kB | 96.7 kB | 96.7 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>in-bytes-later | 7.94 kB | 7.69 kB | 8.18 kB | mean | 669 |
| <a id="in-bytes-offline-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>in-bytes-offline | 7.64 kB | 7.38 kB | 7.88 kB | mean | 669 |
| <a id="in-bytes-online-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>in-bytes-online | 304 B | 300 B | 309 B | mean | 669 |
| <a id="rounds-keygen-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 136 |
| <a id="rounds-online-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-online | 3.2 | 3.17 | 3.24 | mean | 669 |
| <a id="rounds-online-p90-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-online-p90 | 4 | 3 | 9 | p90 | 669 |
| <a id="rounds-pool-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-pool | 31 | 31 | 31 | mean | 6 |
| <a id="store-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>store | 47.6 kB | 47.6 kB | 47.6 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>store-pool | 1.55 MB | 1.55 MB | 1.55 MB | mean | 3 |
| <a id="verify-bytes-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>waits | 0 | 0 | 0 | mean | 669 |
| <a id="wall-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>wall | 12.4 ms | 12.3 ms | 12.4 ms | median | 669 |
| <a id="wall-first-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-first | 119 ms | 119 ms | 120 ms | median | 3 |
| <a id="wall-keygen-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-keygen | 16.9 ms | 16.5 ms | 17 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-offline | 6.44 ms | 6.32 ms | 6.5 ms | median | 669 |
| <a id="wall-online-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-online | 5.95 ms | 5.93 ms | 5.97 ms | median | 669 |
| <a id="wall-online-p90-t3-n4-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-online-p90 | 9.56 ms | 5.32 ms | 19.7 ms | p90 | 669 |

<a id="t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>

## t = 3, n = 4, f = 1, form = three signers, pieces = Gaussian, pool = 1024, block = 24

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>accept | 0.357 | 0.349 | 0.362 | mean | 2751 |
| <a id="attempts-used-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>attempts-used | 2.88 | 2.83 | 2.97 | mean | 954 |
| <a id="bytes-first-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-first | 55.6 kB | 55.6 kB | 55.6 kB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-keygen | 30 kB | 30 kB | 30 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-later | 4.98 kB | 4.93 kB | 5.05 kB | mean | 954 |
| <a id="bytes-offline-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-offline | 2.99 kB | 2.93 kB | 3.07 kB | mean | 954 |
| <a id="bytes-online-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-online | 1.98 kB | 1.97 kB | 2.01 kB | mean | 954 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>coordinator-bytes-keygen | 377 kB | 377 kB | 377 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>coordinator-bytes-later | 18.3 kB | 18.1 kB | 18.7 kB | mean | 954 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>coordinator-bytes-offline | 17.4 kB | 17 kB | 17.9 kB | mean | 954 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>coordinator-bytes-online | 933 B | 834 B | 1.12 kB | mean | 954 |
| <a id="cpu-coordinator-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-coordinator | 2.23 ms | 2.22 ms | 2.24 ms | median | 954 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-coordinator-keygen | 5.82 ms | 5.82 ms | 5.84 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-coordinator-offline | 141 µs | 140 µs | 144 µs | median | 954 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-coordinator-online | 2.09 ms | 2.08 ms | 2.09 ms | median | 954 |
| <a id="cpu-party-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party | 4.42 ms | 4.4 ms | 4.45 ms | median | 954 |
| <a id="cpu-party-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-keygen | 19.8 ms | 19.8 ms | 19.9 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-mean | 4.35 ms | 4.34 ms | 4.39 ms | median | 954 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-mean-keygen | 18.4 ms | 18.3 ms | 18.4 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-mean-offline | 2.1 ms | 2.09 ms | 2.13 ms | median | 954 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-mean-online | 2.26 ms | 2.26 ms | 2.27 ms | median | 954 |
| <a id="cpu-party-offline-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-offline | 2.12 ms | 2.1 ms | 2.14 ms | median | 954 |
| <a id="cpu-party-online-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-online | 2.3 ms | 2.3 ms | 2.31 ms | median | 954 |
| <a id="in-bytes-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>in-bytes-keygen | 96.7 kB | 96.7 kB | 96.7 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>in-bytes-later | 6.11 kB | 6.04 kB | 6.23 kB | mean | 954 |
| <a id="in-bytes-offline-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>in-bytes-offline | 5.8 kB | 5.66 kB | 5.95 kB | mean | 954 |
| <a id="in-bytes-online-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>in-bytes-online | 311 B | 278 B | 374 B | mean | 954 |
| <a id="rounds-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 122 |
| <a id="rounds-online-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-online | 3.2 | 3.18 | 3.22 | mean | 954 |
| <a id="rounds-online-p90-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 954 |
| <a id="rounds-pool-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-pool | 31 | 31 | 31 | mean | 6 |
| <a id="store-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>store | 47.6 kB | 47.6 kB | 47.6 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>store-pool | 1.31 MB | 1.31 MB | 1.31 MB | mean | 3 |
| <a id="verify-bytes-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>waits | 0.00105 | 0 | 0.00312 | mean | 954 |
| <a id="wall-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall | 6.68 ms | 6.66 ms | 6.72 ms | median | 954 |
| <a id="wall-first-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-first | 101 ms | 101 ms | 101 ms | median | 3 |
| <a id="wall-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-keygen | 27.4 ms | 27.4 ms | 27.5 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-offline | 2.27 ms | 2.25 ms | 2.3 ms | median | 954 |
| <a id="wall-online-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-online | 4.41 ms | 4.41 ms | 4.43 ms | median | 954 |
| <a id="wall-online-p90-t3-n4-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-online-p90 | 4.33 ms | 4.16 ms | 20.9 ms | p90 | 954 |

<a id="t3-n4-f1-form-three-signers-pool1024-block24"></a>

## t = 3, n = 4, f = 1, form = three signers, pool = 1024, block = 24

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-form-three-signers-pool1024-block24"></a>accept | 0.255 | 0.242 | 0.268 | mean | 2659 |
| <a id="attempts-used-t3-n4-f1-form-three-signers-pool1024-block24"></a>attempts-used | 4 | 3.8 | 4.21 | mean | 665 |
| <a id="bytes-first-t3-n4-f1-form-three-signers-pool1024-block24"></a>bytes-first | 55.7 kB | 55.7 kB | 55.7 kB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-form-three-signers-pool1024-block24"></a>bytes-keygen | 30 kB | 30 kB | 30 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-form-three-signers-pool1024-block24"></a>bytes-later | 6.33 kB | 6.09 kB | 6.54 kB | mean | 665 |
| <a id="bytes-offline-t3-n4-f1-form-three-signers-pool1024-block24"></a>bytes-offline | 4.22 kB | 4 kB | 4.43 kB | mean | 665 |
| <a id="bytes-online-t3-n4-f1-form-three-signers-pool1024-block24"></a>bytes-online | 2.11 kB | 2.1 kB | 2.13 kB | mean | 665 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-three-signers-pool1024-block24"></a>coordinator-bytes-keygen | 377 kB | 377 kB | 377 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-three-signers-pool1024-block24"></a>coordinator-bytes-later | 25.4 kB | 24.1 kB | 26.6 kB | mean | 665 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-three-signers-pool1024-block24"></a>coordinator-bytes-offline | 24.5 kB | 23.2 kB | 25.7 kB | mean | 665 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-three-signers-pool1024-block24"></a>coordinator-bytes-online | 906 B | 901 B | 911 B | mean | 665 |
| <a id="cpu-coordinator-t3-n4-f1-form-three-signers-pool1024-block24"></a>cpu-coordinator | 3.07 ms | 3.03 ms | 3.08 ms | median | 665 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-three-signers-pool1024-block24"></a>cpu-coordinator-keygen | 5.8 ms | 5.79 ms | 6.21 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-three-signers-pool1024-block24"></a>cpu-coordinator-offline | 201 µs | 195 µs | 206 µs | median | 665 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-three-signers-pool1024-block24"></a>cpu-coordinator-online | 2.86 ms | 2.83 ms | 2.87 ms | median | 665 |
| <a id="cpu-party-t3-n4-f1-form-three-signers-pool1024-block24"></a>cpu-party | 6.16 ms | 6.04 ms | 6.21 ms | median | 665 |
| <a id="cpu-party-keygen-t3-n4-f1-form-three-signers-pool1024-block24"></a>cpu-party-keygen | 13.6 ms | 13.5 ms | 13.8 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-form-three-signers-pool1024-block24"></a>cpu-party-mean | 6.13 ms | 6 ms | 6.17 ms | median | 665 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-three-signers-pool1024-block24"></a>cpu-party-mean-keygen | 13.3 ms | 13.2 ms | 13.3 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-three-signers-pool1024-block24"></a>cpu-party-mean-offline | 2.99 ms | 2.92 ms | 3.05 ms | median | 665 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-three-signers-pool1024-block24"></a>cpu-party-mean-online | 3.12 ms | 3.08 ms | 3.13 ms | median | 665 |
| <a id="cpu-party-offline-t3-n4-f1-form-three-signers-pool1024-block24"></a>cpu-party-offline | 3.01 ms | 2.93 ms | 3.06 ms | median | 665 |
| <a id="cpu-party-online-t3-n4-f1-form-three-signers-pool1024-block24"></a>cpu-party-online | 3.15 ms | 3.11 ms | 3.15 ms | median | 665 |
| <a id="in-bytes-keygen-t3-n4-f1-form-three-signers-pool1024-block24"></a>in-bytes-keygen | 96.7 kB | 96.7 kB | 96.7 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-form-three-signers-pool1024-block24"></a>in-bytes-later | 8.46 kB | 8.02 kB | 8.88 kB | mean | 665 |
| <a id="in-bytes-offline-t3-n4-f1-form-three-signers-pool1024-block24"></a>in-bytes-offline | 8.16 kB | 7.72 kB | 8.58 kB | mean | 665 |
| <a id="in-bytes-online-t3-n4-f1-form-three-signers-pool1024-block24"></a>in-bytes-online | 302 B | 300 B | 304 B | mean | 665 |
| <a id="rounds-keygen-t3-n4-f1-form-three-signers-pool1024-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-form-three-signers-pool1024-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 127 |
| <a id="rounds-online-t3-n4-f1-form-three-signers-pool1024-block24"></a>rounds-online | 3.18 | 3.15 | 3.21 | mean | 665 |
| <a id="rounds-online-p90-t3-n4-f1-form-three-signers-pool1024-block24"></a>rounds-online-p90 | 4 | 3 | 7 | p90 | 665 |
| <a id="rounds-pool-t3-n4-f1-form-three-signers-pool1024-block24"></a>rounds-pool | 31 | 31 | 31 | mean | 6 |
| <a id="store-t3-n4-f1-form-three-signers-pool1024-block24"></a>store | 47.6 kB | 47.6 kB | 47.6 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-form-three-signers-pool1024-block24"></a>store-pool | 1.55 MB | 1.55 MB | 1.55 MB | mean | 3 |
| <a id="verify-bytes-t3-n4-f1-form-three-signers-pool1024-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-form-three-signers-pool1024-block24"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n4-f1-form-three-signers-pool1024-block24"></a>waits | 0 | 0 | 0 | mean | 665 |
| <a id="wall-t3-n4-f1-form-three-signers-pool1024-block24"></a>wall | 9.31 ms | 9.13 ms | 9.35 ms | median | 665 |
| <a id="wall-first-t3-n4-f1-form-three-signers-pool1024-block24"></a>wall-first | 102 ms | 102 ms | 103 ms | median | 3 |
| <a id="wall-keygen-t3-n4-f1-form-three-signers-pool1024-block24"></a>wall-keygen | 21.3 ms | 21 ms | 21.7 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-form-three-signers-pool1024-block24"></a>wall-offline | 3.23 ms | 3.14 ms | 3.29 ms | median | 665 |
| <a id="wall-online-t3-n4-f1-form-three-signers-pool1024-block24"></a>wall-online | 6.04 ms | 5.97 ms | 6.06 ms | median | 665 |
| <a id="wall-online-p90-t3-n4-f1-form-three-signers-pool1024-block24"></a>wall-online-p90 | 10.2 ms | 5.32 ms | 18.9 ms | p90 | 665 |

<a id="t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>

## t = 3, n = 4, f = 1, form = two pairs with slots, pieces = Gaussian, images = grid, pool = 4096, block = 24

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>attempts-used | 2.11 | 2.06 | 2.19 | mean | 900 |
| <a id="bytes-first-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>bytes-first | 26.8 kB | 25.2 kB | 30.2 kB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>bytes-keygen | 35.1 kB | 21.1 kB | 42.2 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>bytes-later | 7.32 kB | 7.26 kB | 7.36 kB | mean | 900 |
| <a id="bytes-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>bytes-offline | 1.77 kB | 1.73 kB | 1.82 kB | mean | 900 |
| <a id="bytes-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>bytes-online | 5.54 kB | 5.5 kB | 5.6 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>coordinator-bytes-keygen | 412 kB | 310 kB | 463 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>coordinator-bytes-later | 15 kB | 14.7 kB | 15.4 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>coordinator-bytes-offline | 14.3 kB | 13.9 kB | 14.7 kB | mean | 900 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>coordinator-bytes-online | 779 B | 772 B | 787 B | mean | 900 |
| <a id="cpu-coordinator-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-coordinator | 1.74 ms | 1.74 ms | 1.75 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-coordinator-keygen | 5.5 ms | 5.1 ms | 5.55 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-coordinator-offline | 147 µs | 145 µs | 149 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-coordinator-online | 1.59 ms | 1.59 ms | 1.61 ms | median | 900 |
| <a id="cpu-party-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party | 3.32 ms | 3.3 ms | 3.33 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-keygen | 19.4 ms | 15.8 ms | 19.6 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-mean | 3.3 ms | 3.28 ms | 3.31 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-mean-keygen | 18.6 ms | 15.2 ms | 18.7 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-mean-offline | 1.63 ms | 1.61 ms | 1.64 ms | median | 900 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-mean-online | 1.67 ms | 1.66 ms | 1.68 ms | median | 900 |
| <a id="cpu-party-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-offline | 1.63 ms | 1.62 ms | 1.64 ms | median | 900 |
| <a id="cpu-party-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-online | 1.68 ms | 1.68 ms | 1.7 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>in-bytes-keygen | 107 kB | 79.9 kB | 120 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>in-bytes-later | 3.76 kB | 3.68 kB | 3.86 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>in-bytes-offline | 3.56 kB | 3.48 kB | 3.67 kB | mean | 900 |
| <a id="in-bytes-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>in-bytes-online | 195 B | 193 B | 197 B | mean | 900 |
| <a id="rounds-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>rounds-keygen | 8.33 | 5 | 10 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 84 |
| <a id="rounds-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>rounds-online | 2.18 | 2.16 | 2.2 | mean | 900 |
| <a id="rounds-online-p90-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>rounds-online-p90 | 2 | 2 | 8 | p90 | 900 |
| <a id="rounds-pool-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>rounds-pool | 1 | 1 | 1 | mean | 3 |
| <a id="store-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>store | 39.5 kB | 39.5 kB | 39.5 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>store-pool | 606 kB | 606 kB | 606 kB | mean | 3 |
| <a id="verify-bytes-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>waits | 0 | 0 | 0 | mean | 900 |
| <a id="wall-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>wall | 5.16 ms | 5.14 ms | 5.19 ms | median | 900 |
| <a id="wall-first-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>wall-first | 23.8 ms | 23.3 ms | 26.1 ms | median | 3 |
| <a id="wall-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>wall-keygen | 27 ms | 22.7 ms | 27.4 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>wall-offline | 1.87 ms | 1.85 ms | 1.88 ms | median | 900 |
| <a id="wall-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>wall-online | 3.29 ms | 3.28 ms | 3.32 ms | median | 900 |
| <a id="wall-online-p90-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-pool4096-block24"></a>wall-online-p90 | 3.18 ms | 3.05 ms | 10.6 ms | p90 | 900 |

<a id="t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>

## t = 3, n = 4, f = 1, form = two pairs with slots, images = grid, pool = 4096, block = 24

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>attempts-used | 2.65 | 2.57 | 2.75 | mean | 900 |
| <a id="bytes-first-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>bytes-first | 28.8 kB | 26.5 kB | 33.3 kB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>bytes-keygen | 21.1 kB | 21.1 kB | 21.1 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>bytes-later | 9.72 kB | 9.58 kB | 9.92 kB | mean | 900 |
| <a id="bytes-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>bytes-offline | 2.18 kB | 2.13 kB | 2.25 kB | mean | 900 |
| <a id="bytes-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>bytes-online | 7.54 kB | 7.45 kB | 7.67 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>coordinator-bytes-keygen | 310 kB | 310 kB | 310 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>coordinator-bytes-later | 18.4 kB | 17.9 kB | 19 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>coordinator-bytes-offline | 17.5 kB | 17.1 kB | 18.1 kB | mean | 900 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>coordinator-bytes-online | 879 B | 818 B | 995 B | mean | 900 |
| <a id="cpu-coordinator-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>cpu-coordinator | 2.39 ms | 2.39 ms | 2.42 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>cpu-coordinator-keygen | 4.71 ms | 4.71 ms | 4.74 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>cpu-coordinator-offline | 189 µs | 187 µs | 192 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>cpu-coordinator-online | 2.21 ms | 2.2 ms | 2.22 ms | median | 900 |
| <a id="cpu-party-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>cpu-party | 6.06 ms | 6.04 ms | 6.19 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>cpu-party-keygen | 10.8 ms | 10.6 ms | 10.9 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>cpu-party-mean | 5.98 ms | 5.97 ms | 6.11 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>cpu-party-mean-keygen | 10.3 ms | 10.2 ms | 10.5 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>cpu-party-mean-offline | 3.62 ms | 3.6 ms | 3.69 ms | median | 900 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>cpu-party-mean-online | 2.38 ms | 2.37 ms | 2.42 ms | median | 900 |
| <a id="cpu-party-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>cpu-party-offline | 3.68 ms | 3.66 ms | 3.77 ms | median | 900 |
| <a id="cpu-party-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>cpu-party-online | 2.38 ms | 2.38 ms | 2.43 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>in-bytes-keygen | 79.9 kB | 79.9 kB | 79.9 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>in-bytes-later | 4.6 kB | 4.47 kB | 4.76 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>in-bytes-offline | 4.38 kB | 4.27 kB | 4.51 kB | mean | 900 |
| <a id="in-bytes-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>in-bytes-online | 220 B | 204 B | 249 B | mean | 900 |
| <a id="rounds-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 105 |
| <a id="rounds-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>rounds-online | 2.23 | 2.21 | 2.27 | mean | 900 |
| <a id="rounds-online-p90-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>rounds-online-p90 | 4 | 2 | 6 | p90 | 900 |
| <a id="rounds-pool-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>rounds-pool | 1 | 1 | 1 | mean | 3 |
| <a id="store-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>store | 39.5 kB | 39.5 kB | 39.5 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>store-pool | 679 kB | 679 kB | 679 kB | mean | 3 |
| <a id="verify-bytes-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>waits | 0.00111 | 0 | 0.00333 | mean | 900 |
| <a id="wall-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>wall | 8.72 ms | 8.71 ms | 8.86 ms | median | 900 |
| <a id="wall-first-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>wall-first | 40.9 ms | 40.8 ms | 45.3 ms | median | 3 |
| <a id="wall-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>wall-keygen | 16.7 ms | 16.3 ms | 16.7 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>wall-offline | 4.11 ms | 4.1 ms | 4.18 ms | median | 900 |
| <a id="wall-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>wall-online | 4.61 ms | 4.61 ms | 4.68 ms | median | 900 |
| <a id="wall-online-p90-t3-n4-f1-form-two-pairs-with-slots-images-grid-pool4096-block24"></a>wall-online-p90 | 8.09 ms | 4.18 ms | 21.2 ms | p90 | 900 |

<a id="t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>

## t = 3, n = 4, f = 1, form = two pairs with slots, pieces = Gaussian, pool = 4096, block = 24

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>attempts-used | 2.06 | 2.01 | 2.11 | mean | 900 |
| <a id="bytes-first-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>bytes-first | 30.1 kB | 28.4 kB | 33.5 kB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>bytes-keygen | 28.1 kB | 21.1 kB | 42.2 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>bytes-later | 7.54 kB | 7.51 kB | 7.58 kB | mean | 900 |
| <a id="bytes-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>bytes-offline | 2.01 kB | 1.97 kB | 2.06 kB | mean | 900 |
| <a id="bytes-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>bytes-online | 5.52 kB | 5.46 kB | 5.56 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>coordinator-bytes-keygen | 361 kB | 310 kB | 463 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>coordinator-bytes-later | 16.9 kB | 16.6 kB | 17.3 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>coordinator-bytes-offline | 16.2 kB | 15.8 kB | 16.5 kB | mean | 900 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>coordinator-bytes-online | 778 B | 769 B | 784 B | mean | 900 |
| <a id="cpu-coordinator-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>cpu-coordinator | 1.72 ms | 1.71 ms | 1.72 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>cpu-coordinator-keygen | 5.72 ms | 5.7 ms | 6.17 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>cpu-coordinator-offline | 112 µs | 110 µs | 113 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>cpu-coordinator-online | 1.61 ms | 1.6 ms | 1.61 ms | median | 900 |
| <a id="cpu-party-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>cpu-party | 2.24 ms | 2.24 ms | 2.26 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>cpu-party-keygen | 14.4 ms | 14.4 ms | 18.7 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>cpu-party-mean | 2.22 ms | 2.22 ms | 2.23 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>cpu-party-mean-keygen | 14 ms | 13.9 ms | 17.8 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>cpu-party-mean-offline | 560 µs | 553 µs | 565 µs | median | 900 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>cpu-party-mean-online | 1.67 ms | 1.66 ms | 1.68 ms | median | 900 |
| <a id="cpu-party-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>cpu-party-offline | 565 µs | 558 µs | 569 µs | median | 900 |
| <a id="cpu-party-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>cpu-party-online | 1.69 ms | 1.68 ms | 1.71 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>in-bytes-keygen | 93.4 kB | 79.9 kB | 120 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>in-bytes-later | 4.24 kB | 4.14 kB | 4.32 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>in-bytes-offline | 4.04 kB | 3.94 kB | 4.13 kB | mean | 900 |
| <a id="in-bytes-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>in-bytes-online | 195 B | 192 B | 196 B | mean | 900 |
| <a id="rounds-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>rounds-keygen | 6.67 | 5 | 10 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 81 |
| <a id="rounds-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>rounds-online | 2.17 | 2.15 | 2.19 | mean | 900 |
| <a id="rounds-online-p90-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>rounds-online-p90 | 2 | 2 | 6 | p90 | 900 |
| <a id="rounds-pool-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>rounds-pool | 1 | 1 | 1 | mean | 3 |
| <a id="store-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>store | 39.5 kB | 39.5 kB | 39.5 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>store-pool | 606 kB | 606 kB | 606 kB | mean | 3 |
| <a id="verify-bytes-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>waits | 0 | 0 | 0 | mean | 900 |
| <a id="wall-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>wall | 3.98 ms | 3.97 ms | 4 ms | median | 900 |
| <a id="wall-first-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>wall-first | 11 ms | 11 ms | 12.5 ms | median | 3 |
| <a id="wall-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>wall-keygen | 21.7 ms | 21.2 ms | 26.4 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>wall-offline | 680 µs | 670 µs | 685 µs | median | 900 |
| <a id="wall-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>wall-online | 3.32 ms | 3.29 ms | 3.33 ms | median | 900 |
| <a id="wall-online-p90-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-pool4096-block24"></a>wall-online-p90 | 3.19 ms | 3.06 ms | 8.94 ms | p90 | 900 |

<a id="t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>

## t = 3, n = 4, f = 1, form = two pairs with slots, pool = 4096, block = 24

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>attempts-used | 2.72 | 2.66 | 2.76 | mean | 900 |
| <a id="bytes-first-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>bytes-first | 30 kB | 30 kB | 30 kB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>bytes-keygen | 21.1 kB | 21.1 kB | 21.1 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>bytes-later | 10.1 kB | 10.1 kB | 10.3 kB | mean | 900 |
| <a id="bytes-offline-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>bytes-offline | 2.64 kB | 2.58 kB | 2.67 kB | mean | 900 |
| <a id="bytes-online-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>bytes-online | 7.5 kB | 7.41 kB | 7.58 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>coordinator-bytes-keygen | 310 kB | 310 kB | 310 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>coordinator-bytes-later | 22 kB | 21.5 kB | 22.3 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>coordinator-bytes-offline | 21.2 kB | 20.7 kB | 21.5 kB | mean | 900 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>coordinator-bytes-online | 822 B | 812 B | 831 B | mean | 900 |
| <a id="cpu-coordinator-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>cpu-coordinator | 2.35 ms | 2.34 ms | 2.36 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>cpu-coordinator-keygen | 5.75 ms | 5.74 ms | 5.75 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>cpu-coordinator-offline | 147 µs | 145 µs | 148 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>cpu-coordinator-online | 2.21 ms | 2.2 ms | 2.22 ms | median | 900 |
| <a id="cpu-party-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>cpu-party | 3.11 ms | 3.1 ms | 3.13 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>cpu-party-keygen | 12.7 ms | 12.6 ms | 12.7 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>cpu-party-mean | 3.1 ms | 3.1 ms | 3.12 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>cpu-party-mean-keygen | 12.4 ms | 12.4 ms | 12.4 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>cpu-party-mean-offline | 742 µs | 731 µs | 743 µs | median | 900 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>cpu-party-mean-online | 2.38 ms | 2.37 ms | 2.39 ms | median | 900 |
| <a id="cpu-party-offline-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>cpu-party-offline | 746 µs | 734 µs | 747 µs | median | 900 |
| <a id="cpu-party-online-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>cpu-party-online | 2.39 ms | 2.37 ms | 2.4 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>in-bytes-keygen | 79.9 kB | 79.9 kB | 79.9 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>in-bytes-later | 5.5 kB | 5.39 kB | 5.57 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>in-bytes-offline | 5.3 kB | 5.18 kB | 5.36 kB | mean | 900 |
| <a id="in-bytes-online-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>in-bytes-online | 205 B | 203 B | 208 B | mean | 900 |
| <a id="rounds-keygen-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 104 |
| <a id="rounds-online-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>rounds-online | 2.22 | 2.19 | 2.25 | mean | 900 |
| <a id="rounds-online-p90-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>rounds-online-p90 | 4 | 2 | 6 | p90 | 900 |
| <a id="rounds-pool-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>rounds-pool | 1 | 1 | 1 | mean | 3 |
| <a id="store-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>store | 39.5 kB | 39.5 kB | 39.5 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>store-pool | 679 kB | 679 kB | 679 kB | mean | 3 |
| <a id="verify-bytes-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>waits | 0 | 0 | 0 | mean | 900 |
| <a id="wall-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>wall | 5.5 ms | 5.49 ms | 5.53 ms | median | 900 |
| <a id="wall-first-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>wall-first | 12.1 ms | 12.1 ms | 12.1 ms | median | 3 |
| <a id="wall-keygen-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>wall-keygen | 19.2 ms | 19.1 ms | 19.2 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>wall-offline | 898 µs | 885 µs | 899 µs | median | 900 |
| <a id="wall-online-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>wall-online | 4.63 ms | 4.6 ms | 4.65 ms | median | 900 |
| <a id="wall-online-p90-t3-n4-f1-form-two-pairs-with-slots-pool4096-block24"></a>wall-online-p90 | 8.06 ms | 4.19 ms | 12.5 ms | p90 | 900 |

<a id="t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>

## t = 3, n = 4, f = 1, form = two pairs, pieces = Gaussian, images = grid, pool = 4096, block = 24

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>accept | 0.509 | 0.502 | 0.523 | mean | 1836 |
| <a id="attempts-used-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>attempts-used | 2.04 | 2 | 2.08 | mean | 900 |
| <a id="bytes-first-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>bytes-first | 21.9 kB | 21.9 kB | 21.9 kB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>bytes-keygen | 26.5 kB | 21.1 kB | 37.3 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>bytes-later | 3.66 kB | 3.63 kB | 3.71 kB | mean | 900 |
| <a id="bytes-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>bytes-offline | 1.73 kB | 1.69 kB | 1.76 kB | mean | 900 |
| <a id="bytes-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>bytes-online | 1.93 kB | 1.9 kB | 1.95 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>coordinator-bytes-keygen | 361 kB | 310 kB | 463 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>coordinator-bytes-later | 14.7 kB | 14.4 kB | 15 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>coordinator-bytes-offline | 13.9 kB | 13.6 kB | 14.1 kB | mean | 900 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>coordinator-bytes-online | 842 B | 830 B | 848 B | mean | 900 |
| <a id="cpu-coordinator-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-coordinator | 1.43 ms | 1.43 ms | 1.45 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-coordinator-keygen | 4.7 ms | 4.68 ms | 5.11 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-coordinator-offline | 143 µs | 142 µs | 145 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-coordinator-online | 1.29 ms | 1.29 ms | 1.31 ms | median | 900 |
| <a id="cpu-party-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party | 2.82 ms | 2.81 ms | 2.85 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-keygen | 12.7 ms | 12.4 ms | 17 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-mean | 2.78 ms | 2.78 ms | 2.82 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-mean-keygen | 12 ms | 11.8 ms | 15.7 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-mean-offline | 1.57 ms | 1.56 ms | 1.58 ms | median | 900 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-mean-online | 1.24 ms | 1.23 ms | 1.25 ms | median | 900 |
| <a id="cpu-party-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-offline | 1.61 ms | 1.58 ms | 1.61 ms | median | 900 |
| <a id="cpu-party-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>cpu-party-online | 1.26 ms | 1.25 ms | 1.27 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>in-bytes-keygen | 93.4 kB | 79.9 kB | 120 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>in-bytes-later | 3.68 kB | 3.6 kB | 3.75 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>in-bytes-offline | 3.47 kB | 3.39 kB | 3.53 kB | mean | 900 |
| <a id="in-bytes-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>in-bytes-online | 210 B | 208 B | 212 B | mean | 900 |
| <a id="rounds-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>rounds-keygen | 6.67 | 5 | 10 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 82 |
| <a id="rounds-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>rounds-online | 3.19 | 3.14 | 3.22 | mean | 900 |
| <a id="rounds-online-p90-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 900 |
| <a id="rounds-pool-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>rounds-pool | 1 | 1 | 1 | mean | 3 |
| <a id="store-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>store | 39.5 kB | 39.5 kB | 39.5 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>store-pool | 642 kB | 642 kB | 642 kB | mean | 3 |
| <a id="verify-bytes-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>waits | 0 | 0 | 0 | mean | 900 |
| <a id="wall-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>wall | 4.34 ms | 4.33 ms | 4.4 ms | median | 900 |
| <a id="wall-first-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>wall-first | 25.6 ms | 23.7 ms | 27 ms | median | 3 |
| <a id="wall-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>wall-keygen | 18.3 ms | 17.9 ms | 23.4 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>wall-offline | 1.81 ms | 1.78 ms | 1.83 ms | median | 900 |
| <a id="wall-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>wall-online | 2.56 ms | 2.54 ms | 2.58 ms | median | 900 |
| <a id="wall-online-p90-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-pool4096-block24"></a>wall-online-p90 | 2.53 ms | 2.4 ms | 6.94 ms | p90 | 900 |

<a id="t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>

## t = 3, n = 4, f = 1, form = two pairs, images = grid, pool = 4096, block = 24

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>accept | 0.382 | 0.373 | 0.39 | mean | 2477 |
| <a id="attempts-used-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>attempts-used | 2.75 | 2.68 | 2.83 | mean | 900 |
| <a id="bytes-first-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>bytes-first | 21.7 kB | 21.7 kB | 21.7 kB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>bytes-keygen | 21.1 kB | 21.1 kB | 21.1 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>bytes-later | 4.33 kB | 4.26 kB | 4.4 kB | mean | 900 |
| <a id="bytes-offline-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>bytes-offline | 2.28 kB | 2.22 kB | 2.33 kB | mean | 900 |
| <a id="bytes-online-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>bytes-online | 2.06 kB | 2.04 kB | 2.07 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>coordinator-bytes-keygen | 310 kB | 310 kB | 310 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>coordinator-bytes-later | 19.2 kB | 18.8 kB | 19.6 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>coordinator-bytes-offline | 18.3 kB | 17.9 kB | 18.7 kB | mean | 900 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>coordinator-bytes-online | 902 B | 894 B | 907 B | mean | 900 |
| <a id="cpu-coordinator-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>cpu-coordinator | 2.3 ms | 2.29 ms | 2.32 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>cpu-coordinator-keygen | 4.71 ms | 4.71 ms | 4.72 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>cpu-coordinator-offline | 196 µs | 194 µs | 199 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>cpu-coordinator-online | 2.1 ms | 2.09 ms | 2.12 ms | median | 900 |
| <a id="cpu-party-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>cpu-party | 5.96 ms | 5.85 ms | 6 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>cpu-party-keygen | 10.6 ms | 10.4 ms | 10.7 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>cpu-party-mean | 5.87 ms | 5.78 ms | 5.91 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>cpu-party-mean-keygen | 10.1 ms | 10.1 ms | 10.2 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>cpu-party-mean-offline | 3.77 ms | 3.69 ms | 3.8 ms | median | 900 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>cpu-party-mean-online | 2.1 ms | 2.09 ms | 2.11 ms | median | 900 |
| <a id="cpu-party-offline-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>cpu-party-offline | 3.83 ms | 3.75 ms | 3.88 ms | median | 900 |
| <a id="cpu-party-online-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>cpu-party-online | 2.13 ms | 2.12 ms | 2.14 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>in-bytes-keygen | 79.9 kB | 79.9 kB | 79.9 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>in-bytes-later | 4.8 kB | 4.69 kB | 4.91 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>in-bytes-offline | 4.57 kB | 4.47 kB | 4.68 kB | mean | 900 |
| <a id="in-bytes-online-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>in-bytes-online | 225 B | 224 B | 227 B | mean | 900 |
| <a id="rounds-keygen-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 110 |
| <a id="rounds-online-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>rounds-online | 3.21 | 3.18 | 3.25 | mean | 900 |
| <a id="rounds-online-p90-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>rounds-online-p90 | 3 | 3 | 12 | p90 | 900 |
| <a id="rounds-pool-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>rounds-pool | 1 | 1 | 1 | mean | 3 |
| <a id="store-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>store | 39.5 kB | 39.5 kB | 39.5 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>store-pool | 715 kB | 715 kB | 715 kB | mean | 3 |
| <a id="verify-bytes-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>waits | 0 | 0 | 0 | mean | 900 |
| <a id="wall-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>wall | 8.52 ms | 8.42 ms | 8.61 ms | median | 900 |
| <a id="wall-first-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>wall-first | 37.9 ms | 36.3 ms | 38 ms | median | 3 |
| <a id="wall-keygen-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>wall-keygen | 16 ms | 15.9 ms | 16.1 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>wall-offline | 4.27 ms | 4.2 ms | 4.33 ms | median | 900 |
| <a id="wall-online-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>wall-online | 4.25 ms | 4.22 ms | 4.27 ms | median | 900 |
| <a id="wall-online-p90-t3-n4-f1-form-two-pairs-images-grid-pool4096-block24"></a>wall-online-p90 | 4.11 ms | 3.98 ms | 15.8 ms | p90 | 900 |

<a id="t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>

## t = 3, n = 4, f = 1, form = two pairs, pieces = Gaussian, pool = 4096, block = 24

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>accept | 0.525 | 0.511 | 0.551 | mean | 1764 |
| <a id="attempts-used-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>attempts-used | 1.96 | 1.89 | 2 | mean | 900 |
| <a id="bytes-first-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>bytes-first | 25.1 kB | 25.1 kB | 25.1 kB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>bytes-keygen | 26.5 kB | 21.1 kB | 37.3 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>bytes-later | 3.83 kB | 3.78 kB | 3.88 kB | mean | 900 |
| <a id="bytes-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>bytes-offline | 1.92 kB | 1.84 kB | 1.96 kB | mean | 900 |
| <a id="bytes-online-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>bytes-online | 1.92 kB | 1.89 kB | 1.94 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>coordinator-bytes-keygen | 361 kB | 310 kB | 463 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>coordinator-bytes-later | 16.2 kB | 15.6 kB | 16.6 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>coordinator-bytes-offline | 15.4 kB | 14.8 kB | 15.7 kB | mean | 900 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>coordinator-bytes-online | 835 B | 824 B | 845 B | mean | 900 |
| <a id="cpu-coordinator-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>cpu-coordinator | 1.39 ms | 1.38 ms | 1.39 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>cpu-coordinator-keygen | 5.67 ms | 5.65 ms | 6.1 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>cpu-coordinator-offline | 107 µs | 104 µs | 108 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>cpu-coordinator-online | 1.29 ms | 1.28 ms | 1.29 ms | median | 900 |
| <a id="cpu-party-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>cpu-party | 1.77 ms | 1.76 ms | 1.78 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>cpu-party-keygen | 14.9 ms | 14.6 ms | 19 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>cpu-party-mean | 1.74 ms | 1.74 ms | 1.76 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>cpu-party-mean-keygen | 14 ms | 14 ms | 18.1 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>cpu-party-mean-offline | 538 µs | 524 µs | 540 µs | median | 900 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>cpu-party-mean-online | 1.23 ms | 1.22 ms | 1.23 ms | median | 900 |
| <a id="cpu-party-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>cpu-party-offline | 539 µs | 526 µs | 543 µs | median | 900 |
| <a id="cpu-party-online-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>cpu-party-online | 1.24 ms | 1.23 ms | 1.25 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>in-bytes-keygen | 93.4 kB | 79.9 kB | 120 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>in-bytes-later | 4.05 kB | 3.91 kB | 4.14 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>in-bytes-offline | 3.85 kB | 3.7 kB | 3.93 kB | mean | 900 |
| <a id="in-bytes-online-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>in-bytes-online | 209 B | 206 B | 211 B | mean | 900 |
| <a id="rounds-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>rounds-keygen | 6.67 | 5 | 10 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 79 |
| <a id="rounds-online-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>rounds-online | 3.16 | 3.12 | 3.19 | mean | 900 |
| <a id="rounds-online-p90-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 900 |
| <a id="rounds-pool-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>rounds-pool | 1 | 1 | 1 | mean | 3 |
| <a id="store-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>store | 39.5 kB | 39.5 kB | 39.5 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>store-pool | 642 kB | 642 kB | 642 kB | mean | 3 |
| <a id="verify-bytes-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>waits | 0 | 0 | 0 | mean | 900 |
| <a id="wall-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>wall | 3.17 ms | 3.16 ms | 3.19 ms | median | 900 |
| <a id="wall-first-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>wall-first | 10.3 ms | 10.3 ms | 10.3 ms | median | 3 |
| <a id="wall-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>wall-keygen | 21.2 ms | 21.1 ms | 26.5 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>wall-offline | 652 µs | 635 µs | 654 µs | median | 900 |
| <a id="wall-online-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>wall-online | 2.54 ms | 2.52 ms | 2.55 ms | median | 900 |
| <a id="wall-online-p90-t3-n4-f1-form-two-pairs-pieces-gaussian-pool4096-block24"></a>wall-online-p90 | 2.5 ms | 2.39 ms | 8.98 ms | p90 | 900 |

<a id="t3-n4-f1-form-two-pairs-pool4096-block24"></a>

## t = 3, n = 4, f = 1, form = two pairs, pool = 4096, block = 24

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-form-two-pairs-pool4096-block24"></a>accept | 0.397 | 0.389 | 0.405 | mean | 2401 |
| <a id="attempts-used-t3-n4-f1-form-two-pairs-pool4096-block24"></a>attempts-used | 2.67 | 2.61 | 2.7 | mean | 900 |
| <a id="bytes-first-t3-n4-f1-form-two-pairs-pool4096-block24"></a>bytes-first | 25.3 kB | 25.3 kB | 25.3 kB | mean | 3 |
| <a id="bytes-keygen-t3-n4-f1-form-two-pairs-pool4096-block24"></a>bytes-keygen | 21.1 kB | 21.1 kB | 21.1 kB | mean | 3 |
| <a id="bytes-later-t3-n4-f1-form-two-pairs-pool4096-block24"></a>bytes-later | 4.8 kB | 4.73 kB | 4.87 kB | mean | 900 |
| <a id="bytes-offline-t3-n4-f1-form-two-pairs-pool4096-block24"></a>bytes-offline | 2.62 kB | 2.56 kB | 2.66 kB | mean | 900 |
| <a id="bytes-online-t3-n4-f1-form-two-pairs-pool4096-block24"></a>bytes-online | 2.17 kB | 2.15 kB | 2.21 kB | mean | 900 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-two-pairs-pool4096-block24"></a>coordinator-bytes-keygen | 310 kB | 310 kB | 310 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-two-pairs-pool4096-block24"></a>coordinator-bytes-later | 22 kB | 21.5 kB | 22.3 kB | mean | 900 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-two-pairs-pool4096-block24"></a>coordinator-bytes-offline | 21.1 kB | 20.6 kB | 21.4 kB | mean | 900 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-two-pairs-pool4096-block24"></a>coordinator-bytes-online | 906 B | 895 B | 920 B | mean | 900 |
| <a id="cpu-coordinator-t3-n4-f1-form-two-pairs-pool4096-block24"></a>cpu-coordinator | 3.03 ms | 3.02 ms | 3.07 ms | median | 900 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-two-pairs-pool4096-block24"></a>cpu-coordinator-keygen | 5.71 ms | 5.71 ms | 5.77 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-two-pairs-pool4096-block24"></a>cpu-coordinator-offline | 145 µs | 143 µs | 146 µs | median | 900 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-two-pairs-pool4096-block24"></a>cpu-coordinator-online | 2.89 ms | 2.88 ms | 2.93 ms | median | 900 |
| <a id="cpu-party-t3-n4-f1-form-two-pairs-pool4096-block24"></a>cpu-party | 3.69 ms | 3.68 ms | 3.73 ms | median | 900 |
| <a id="cpu-party-keygen-t3-n4-f1-form-two-pairs-pool4096-block24"></a>cpu-party-keygen | 12.8 ms | 12.5 ms | 13 ms | median | 3 |
| <a id="cpu-party-mean-t3-n4-f1-form-two-pairs-pool4096-block24"></a>cpu-party-mean | 3.68 ms | 3.68 ms | 3.73 ms | median | 900 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-two-pairs-pool4096-block24"></a>cpu-party-mean-keygen | 12.4 ms | 12.2 ms | 12.5 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-two-pairs-pool4096-block24"></a>cpu-party-mean-offline | 734 µs | 722 µs | 736 µs | median | 900 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-two-pairs-pool4096-block24"></a>cpu-party-mean-online | 2.97 ms | 2.96 ms | 3 ms | median | 900 |
| <a id="cpu-party-offline-t3-n4-f1-form-two-pairs-pool4096-block24"></a>cpu-party-offline | 737 µs | 725 µs | 739 µs | median | 900 |
| <a id="cpu-party-online-t3-n4-f1-form-two-pairs-pool4096-block24"></a>cpu-party-online | 2.98 ms | 2.96 ms | 3.01 ms | median | 900 |
| <a id="in-bytes-keygen-t3-n4-f1-form-two-pairs-pool4096-block24"></a>in-bytes-keygen | 79.9 kB | 79.9 kB | 79.9 kB | mean | 3 |
| <a id="in-bytes-later-t3-n4-f1-form-two-pairs-pool4096-block24"></a>in-bytes-later | 5.49 kB | 5.36 kB | 5.57 kB | mean | 900 |
| <a id="in-bytes-offline-t3-n4-f1-form-two-pairs-pool4096-block24"></a>in-bytes-offline | 5.27 kB | 5.14 kB | 5.34 kB | mean | 900 |
| <a id="in-bytes-online-t3-n4-f1-form-two-pairs-pool4096-block24"></a>in-bytes-online | 226 B | 224 B | 230 B | mean | 900 |
| <a id="rounds-keygen-t3-n4-f1-form-two-pairs-pool4096-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t3-n4-f1-form-two-pairs-pool4096-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 112 |
| <a id="rounds-online-t3-n4-f1-form-two-pairs-pool4096-block24"></a>rounds-online | 3.19 | 3.15 | 3.24 | mean | 900 |
| <a id="rounds-online-p90-t3-n4-f1-form-two-pairs-pool4096-block24"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 900 |
| <a id="rounds-pool-t3-n4-f1-form-two-pairs-pool4096-block24"></a>rounds-pool | 1 | 1 | 1 | mean | 3 |
| <a id="store-t3-n4-f1-form-two-pairs-pool4096-block24"></a>store | 39.5 kB | 39.5 kB | 39.5 kB | mean | 3 |
| <a id="store-pool-t3-n4-f1-form-two-pairs-pool4096-block24"></a>store-pool | 715 kB | 715 kB | 715 kB | mean | 3 |
| <a id="verify-bytes-t3-n4-f1-form-two-pairs-pool4096-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1-form-two-pairs-pool4096-block24"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n4-f1-form-two-pairs-pool4096-block24"></a>waits | 0 | 0 | 0 | mean | 900 |
| <a id="wall-t3-n4-f1-form-two-pairs-pool4096-block24"></a>wall | 6.77 ms | 6.75 ms | 6.84 ms | median | 900 |
| <a id="wall-first-t3-n4-f1-form-two-pairs-pool4096-block24"></a>wall-first | 13.4 ms | 13.4 ms | 13.5 ms | median | 3 |
| <a id="wall-keygen-t3-n4-f1-form-two-pairs-pool4096-block24"></a>wall-keygen | 19.4 ms | 19 ms | 19.9 ms | median | 3 |
| <a id="wall-offline-t3-n4-f1-form-two-pairs-pool4096-block24"></a>wall-offline | 888 µs | 874 µs | 891 µs | median | 900 |
| <a id="wall-online-t3-n4-f1-form-two-pairs-pool4096-block24"></a>wall-online | 5.91 ms | 5.88 ms | 5.97 ms | median | 900 |
| <a id="wall-online-p90-t3-n4-f1-form-two-pairs-pool4096-block24"></a>wall-online-p90 | 5.7 ms | 5.59 ms | 16.7 ms | p90 | 900 |

<a id="t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>

## t = 3, n = 4, f = 1, form = two pairs with slots, pieces = Gaussian, images = grid, stock = for one signature, pool = 16, block = 5

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>attempts-used | 1.98 | 1 | 8 | mean | 50 |
| <a id="bytes-first-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>bytes-first | 10.2 kB | 9.46 kB | 18.9 kB | mean | 50 |
| <a id="bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>bytes-keygen | 24.8 kB | 21.1 kB | 53.5 kB | mean | 50 |
| <a id="bytes-later-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>bytes-later | 10.2 kB | 9.46 kB | 18.9 kB | mean | 50 |
| <a id="bytes-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>bytes-offline | 4.37 kB | 4.37 kB | 4.37 kB | mean | 50 |
| <a id="bytes-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>bytes-online | 5.86 kB | 5.09 kB | 14.5 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>coordinator-bytes-keygen | 341 kB | 310 kB | 615 kB | mean | 50 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>coordinator-bytes-later | 39.1 kB | 36.9 kB | 72.7 kB | mean | 50 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>coordinator-bytes-offline | 36.2 kB | 36.2 kB | 36.2 kB | mean | 50 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>coordinator-bytes-online | 2.88 kB | 708 B | 36.5 kB | mean | 50 |
| <a id="cpu-coordinator-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>cpu-coordinator | 1.89 ms | 1.88 ms | 1.91 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>cpu-coordinator-keygen | 4.68 ms | 4.66 ms | 4.69 ms | median | 50 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>cpu-coordinator-offline | 374 µs | 370 µs | 383 µs | median | 50 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>cpu-coordinator-online | 1.52 ms | 1.5 ms | 1.53 ms | median | 50 |
| <a id="cpu-party-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>cpu-party | 5.91 ms | 5.35 ms | 6.45 ms | median | 50 |
| <a id="cpu-party-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>cpu-party-keygen | 12.5 ms | 12.3 ms | 13.1 ms | median | 50 |
| <a id="cpu-party-mean-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>cpu-party-mean | 5.4 ms | 5.14 ms | 5.88 ms | median | 50 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>cpu-party-mean-keygen | 11.9 ms | 11.7 ms | 12.1 ms | median | 50 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>cpu-party-mean-offline | 3.81 ms | 3.5 ms | 4.14 ms | median | 50 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>cpu-party-mean-online | 1.55 ms | 1.54 ms | 1.56 ms | median | 50 |
| <a id="cpu-party-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>cpu-party-offline | 4.3 ms | 3.71 ms | 4.68 ms | median | 50 |
| <a id="cpu-party-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>cpu-party-online | 1.58 ms | 1.56 ms | 1.6 ms | median | 50 |
| <a id="in-bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>in-bytes-keygen | 88 kB | 79.9 kB | 161 kB | mean | 50 |
| <a id="in-bytes-later-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>in-bytes-later | 9.78 kB | 9.23 kB | 18.2 kB | mean | 50 |
| <a id="in-bytes-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>in-bytes-offline | 9.06 kB | 9.06 kB | 9.06 kB | mean | 50 |
| <a id="in-bytes-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>in-bytes-online | 720 B | 177 B | 9.12 kB | mean | 50 |
| <a id="rounds-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>rounds-keygen | 6 | 5 | 15 | mean | 50 |
| <a id="rounds-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>rounds-offline | 2 | 2 | 2 | mean | 53 |
| <a id="rounds-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>rounds-online | 2.32 | 2 | 6 | mean | 50 |
| <a id="rounds-online-p90-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>rounds-online-p90 | 2.2 | 2 | 6 | p90 | 50 |
| <a id="rounds-pool-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>rounds-pool | 1 | 1 | 1 | mean | 50 |
| <a id="store-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>store | 39.5 kB | 39.5 kB | 39.5 kB | mean | 50 |
| <a id="store-pool-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>store-pool | 102 kB | 102 kB | 102 kB | mean | 50 |
| <a id="waits-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>waits | 0.06 | 0 | 1 | mean | 50 |
| <a id="wall-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>wall | 7.88 ms | 7.23 ms | 8.41 ms | median | 50 |
| <a id="wall-first-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>wall-first | 7.88 ms | 7.23 ms | 8.41 ms | median | 50 |
| <a id="wall-keygen-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>wall-keygen | 18.1 ms | 17.8 ms | 18.7 ms | median | 50 |
| <a id="wall-offline-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>wall-offline | 4.7 ms | 4.09 ms | 5.06 ms | median | 50 |
| <a id="wall-online-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>wall-online | 3.1 ms | 3.08 ms | 3.13 ms | median | 50 |
| <a id="wall-online-p90-t3-n4-f1-form-two-pairs-with-slots-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block5"></a>wall-online-p90 | 3.43 ms | 3.1 ms | 10.9 ms | p90 | 50 |

<a id="t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>

## t = 3, n = 4, f = 1, form = two pairs with slots, images = grid, stock = for one signature, pool = 16, block = 7

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="attempts-used-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>attempts-used | 2.96 | 1 | 12 | mean | 50 |
| <a id="bytes-first-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>bytes-first | 14.3 kB | 12.7 kB | 32 kB | mean | 50 |
| <a id="bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>bytes-keygen | 21.1 kB | 21.1 kB | 21.1 kB | mean | 50 |
| <a id="bytes-later-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>bytes-later | 14.3 kB | 12.7 kB | 32 kB | mean | 50 |
| <a id="bytes-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>bytes-offline | 5.93 kB | 5.93 kB | 5.93 kB | mean | 50 |
| <a id="bytes-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>bytes-online | 8.42 kB | 6.75 kB | 26.1 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>coordinator-bytes-keygen | 310 kB | 310 kB | 310 kB | mean | 50 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>coordinator-bytes-later | 54.3 kB | 49.4 kB | 98.4 kB | mean | 50 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>coordinator-bytes-offline | 48.7 kB | 48.7 kB | 48.7 kB | mean | 50 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>coordinator-bytes-online | 5.6 kB | 732 B | 49.7 kB | mean | 50 |
| <a id="cpu-coordinator-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-coordinator | 2.55 ms | 2.53 ms | 2.59 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-coordinator-keygen | 4.71 ms | 4.69 ms | 4.72 ms | median | 50 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-coordinator-offline | 524 µs | 518 µs | 534 µs | median | 50 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-coordinator-online | 2.03 ms | 2.01 ms | 2.05 ms | median | 50 |
| <a id="cpu-party-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party | 12.9 ms | 12.1 ms | 14.8 ms | median | 50 |
| <a id="cpu-party-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-keygen | 10.7 ms | 10.5 ms | 11.1 ms | median | 50 |
| <a id="cpu-party-mean-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-mean | 11.7 ms | 10.4 ms | 13 ms | median | 50 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-mean-keygen | 10.3 ms | 10.1 ms | 10.4 ms | median | 50 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-mean-offline | 9.37 ms | 8.03 ms | 10.3 ms | median | 50 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-mean-online | 2.16 ms | 2.14 ms | 2.17 ms | median | 50 |
| <a id="cpu-party-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-offline | 10.6 ms | 9.34 ms | 11.8 ms | median | 50 |
| <a id="cpu-party-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-online | 2.18 ms | 2.17 ms | 2.2 ms | median | 50 |
| <a id="in-bytes-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>in-bytes-keygen | 79.9 kB | 79.9 kB | 79.9 kB | mean | 50 |
| <a id="in-bytes-later-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>in-bytes-later | 13.6 kB | 12.4 kB | 24.6 kB | mean | 50 |
| <a id="in-bytes-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>in-bytes-offline | 12.2 kB | 12.2 kB | 12.2 kB | mean | 50 |
| <a id="in-bytes-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>in-bytes-online | 1.4 kB | 183 B | 12.4 kB | mean | 50 |
| <a id="rounds-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>rounds-keygen | 5 | 5 | 5 | mean | 50 |
| <a id="rounds-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>rounds-offline | 2 | 2 | 2 | mean | 55 |
| <a id="rounds-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>rounds-online | 2.52 | 2 | 8 | mean | 50 |
| <a id="rounds-online-p90-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>rounds-online-p90 | 4.2 | 2 | 8 | p90 | 50 |
| <a id="rounds-pool-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>rounds-pool | 1 | 1 | 1 | mean | 50 |
| <a id="store-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>store | 39.5 kB | 39.5 kB | 39.5 kB | mean | 50 |
| <a id="store-pool-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>store-pool | 138 kB | 138 kB | 138 kB | mean | 50 |
| <a id="waits-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>waits | 0.1 | 0 | 1 | mean | 50 |
| <a id="wall-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>wall | 15.5 ms | 14.7 ms | 17.5 ms | median | 50 |
| <a id="wall-first-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>wall-first | 15.5 ms | 14.7 ms | 17.5 ms | median | 50 |
| <a id="wall-keygen-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>wall-keygen | 16.3 ms | 15.9 ms | 16.7 ms | median | 50 |
| <a id="wall-offline-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>wall-offline | 11.1 ms | 9.86 ms | 12.3 ms | median | 50 |
| <a id="wall-online-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>wall-online | 4.22 ms | 4.19 ms | 4.26 ms | median | 50 |
| <a id="wall-online-p90-t3-n4-f1-form-two-pairs-with-slots-images-grid-stock-for-one-signature-pool16-block7"></a>wall-online-p90 | 8.65 ms | 4.22 ms | 26 ms | p90 | 50 |

<a id="t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>

## t = 3, n = 4, f = 1, form = two pairs, pieces = Gaussian, images = grid, stock = for one signature, pool = 16, block = 7

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>accept | 0.463 | 0.167 | 1 | mean | 108 |
| <a id="attempts-used-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>attempts-used | 2.16 | 1 | 6 | mean | 50 |
| <a id="bytes-first-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>bytes-first | 7.88 kB | 7.88 kB | 7.94 kB | mean | 50 |
| <a id="bytes-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>bytes-keygen | 25.5 kB | 21.1 kB | 63.2 kB | mean | 50 |
| <a id="bytes-later-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>bytes-later | 7.88 kB | 7.88 kB | 7.94 kB | mean | 50 |
| <a id="bytes-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>bytes-offline | 6.02 kB | 6.02 kB | 6.02 kB | mean | 50 |
| <a id="bytes-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>bytes-online | 1.86 kB | 1.86 kB | 1.92 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>coordinator-bytes-keygen | 347 kB | 310 kB | 615 kB | mean | 50 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>coordinator-bytes-later | 50.2 kB | 50.2 kB | 50.2 kB | mean | 50 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>coordinator-bytes-offline | 49.4 kB | 49.4 kB | 49.4 kB | mean | 50 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>coordinator-bytes-online | 733 B | 732 B | 804 B | mean | 50 |
| <a id="cpu-coordinator-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-coordinator | 1.76 ms | 1.74 ms | 1.79 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-coordinator-keygen | 4.69 ms | 4.67 ms | 4.71 ms | median | 50 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-coordinator-offline | 518 µs | 509 µs | 523 µs | median | 50 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-coordinator-online | 1.25 ms | 1.23 ms | 1.26 ms | median | 50 |
| <a id="cpu-party-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party | 7.09 ms | 6.73 ms | 7.91 ms | median | 50 |
| <a id="cpu-party-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-keygen | 12.5 ms | 12.2 ms | 12.9 ms | median | 50 |
| <a id="cpu-party-mean-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-mean | 6.57 ms | 6.38 ms | 6.97 ms | median | 50 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-mean-keygen | 11.9 ms | 11.8 ms | 12.2 ms | median | 50 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-mean-offline | 5.4 ms | 5.2 ms | 5.81 ms | median | 50 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-mean-online | 1.16 ms | 1.15 ms | 1.17 ms | median | 50 |
| <a id="cpu-party-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-offline | 5.89 ms | 5.58 ms | 6.76 ms | median | 50 |
| <a id="cpu-party-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>cpu-party-online | 1.19 ms | 1.18 ms | 1.21 ms | median | 50 |
| <a id="in-bytes-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>in-bytes-keygen | 89.6 kB | 79.9 kB | 161 kB | mean | 50 |
| <a id="in-bytes-later-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>in-bytes-later | 12.5 kB | 12.5 kB | 12.6 kB | mean | 50 |
| <a id="in-bytes-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>in-bytes-offline | 12.4 kB | 12.4 kB | 12.4 kB | mean | 50 |
| <a id="in-bytes-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>in-bytes-online | 183 B | 183 B | 201 B | mean | 50 |
| <a id="rounds-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>rounds-keygen | 6.2 | 5 | 15 | mean | 50 |
| <a id="rounds-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>rounds-offline | 2 | 2 | 2 | mean | 50 |
| <a id="rounds-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>rounds-online | 3.02 | 3 | 4 | mean | 50 |
| <a id="rounds-online-p90-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>rounds-online-p90 | 3 | 3 | 4 | p90 | 50 |
| <a id="rounds-pool-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>rounds-pool | 1 | 1 | 1 | mean | 50 |
| <a id="store-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>store | 39.5 kB | 39.5 kB | 39.5 kB | mean | 50 |
| <a id="store-pool-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>store-pool | 138 kB | 138 kB | 138 kB | mean | 50 |
| <a id="waits-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>waits | 0 | 0 | 0 | mean | 50 |
| <a id="wall-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>wall | 8.91 ms | 8.6 ms | 9.8 ms | median | 50 |
| <a id="wall-first-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>wall-first | 8.91 ms | 8.6 ms | 9.8 ms | median | 50 |
| <a id="wall-keygen-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>wall-keygen | 18.1 ms | 17.8 ms | 19 ms | median | 50 |
| <a id="wall-offline-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>wall-offline | 6.43 ms | 6.12 ms | 7.32 ms | median | 50 |
| <a id="wall-online-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>wall-online | 2.44 ms | 2.42 ms | 2.47 ms | median | 50 |
| <a id="wall-online-p90-t3-n4-f1-form-two-pairs-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block7"></a>wall-online-p90 | 2.5 ms | 2.44 ms | 3.62 ms | p90 | 50 |

<a id="t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>

## t = 3, n = 4, f = 1, form = three signers, pieces = Gaussian, images = grid, stock = for one signature, pool = 16, block = 8

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>accept | 0.37 | 0.0909 | 1 | mean | 135 |
| <a id="attempts-used-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>attempts-used | 2.7 | 1 | 11 | mean | 50 |
| <a id="bytes-first-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>bytes-first | 12.3 kB | 12 kB | 19.4 kB | mean | 50 |
| <a id="bytes-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>bytes-keygen | 30 kB | 30 kB | 30 kB | mean | 50 |
| <a id="bytes-later-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>bytes-later | 12.3 kB | 12 kB | 19.4 kB | mean | 50 |
| <a id="bytes-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>bytes-offline | 10.1 kB | 10.1 kB | 10.1 kB | mean | 50 |
| <a id="bytes-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>bytes-online | 2.16 kB | 1.86 kB | 9.21 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>coordinator-bytes-keygen | 377 kB | 377 kB | 377 kB | mean | 50 |
| <a id="coordinator-bytes-later-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>coordinator-bytes-later | 55.7 kB | 54 kB | 97.3 kB | mean | 50 |
| <a id="coordinator-bytes-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>coordinator-bytes-offline | 53.3 kB | 53.3 kB | 53.3 kB | mean | 50 |
| <a id="coordinator-bytes-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>coordinator-bytes-online | 2.46 kB | 717 B | 44.1 kB | mean | 50 |
| <a id="cpu-coordinator-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-coordinator | 2.22 ms | 2.2 ms | 2.26 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-coordinator-keygen | 4.5 ms | 4.48 ms | 4.51 ms | median | 50 |
| <a id="cpu-coordinator-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-coordinator-offline | 526 µs | 519 µs | 535 µs | median | 50 |
| <a id="cpu-coordinator-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-coordinator-online | 1.7 ms | 1.68 ms | 1.73 ms | median | 50 |
| <a id="cpu-party-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party | 20.9 ms | 20.5 ms | 21.8 ms | median | 50 |
| <a id="cpu-party-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-keygen | 17 ms | 16.9 ms | 17.2 ms | median | 50 |
| <a id="cpu-party-mean-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-mean | 20.2 ms | 20 ms | 21.2 ms | median | 50 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-mean-keygen | 15.3 ms | 15.2 ms | 15.4 ms | median | 50 |
| <a id="cpu-party-mean-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-mean-offline | 18.5 ms | 18.3 ms | 19.2 ms | median | 50 |
| <a id="cpu-party-mean-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-mean-online | 1.74 ms | 1.71 ms | 1.78 ms | median | 50 |
| <a id="cpu-party-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-offline | 19.1 ms | 18.8 ms | 19.8 ms | median | 50 |
| <a id="cpu-party-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>cpu-party-online | 1.78 ms | 1.76 ms | 1.84 ms | median | 50 |
| <a id="in-bytes-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>in-bytes-keygen | 96.7 kB | 96.7 kB | 96.7 kB | mean | 50 |
| <a id="in-bytes-later-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>in-bytes-later | 18.6 kB | 18 kB | 32.4 kB | mean | 50 |
| <a id="in-bytes-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>in-bytes-offline | 17.8 kB | 17.8 kB | 17.8 kB | mean | 50 |
| <a id="in-bytes-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>in-bytes-online | 819 B | 239 B | 14.7 kB | mean | 50 |
| <a id="rounds-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>rounds-keygen | 5 | 5 | 5 | mean | 50 |
| <a id="rounds-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>rounds-offline | 2 | 2 | 2 | mean | 52 |
| <a id="rounds-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>rounds-online | 3.36 | 3 | 9 | mean | 50 |
| <a id="rounds-online-p90-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>rounds-online-p90 | 4 | 3 | 9 | p90 | 50 |
| <a id="rounds-pool-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>rounds-pool | 31 | 31 | 31 | mean | 50 |
| <a id="store-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>store | 47.6 kB | 47.6 kB | 47.6 kB | mean | 50 |
| <a id="store-pool-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>store-pool | 262 kB | 262 kB | 262 kB | mean | 50 |
| <a id="waits-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>waits | 0.04 | 0 | 1 | mean | 50 |
| <a id="wall-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>wall | 23.3 ms | 23 ms | 24.6 ms | median | 50 |
| <a id="wall-first-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>wall-first | 23.3 ms | 23 ms | 24.6 ms | median | 50 |
| <a id="wall-keygen-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>wall-keygen | 23.2 ms | 23 ms | 23.5 ms | median | 50 |
| <a id="wall-offline-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>wall-offline | 19.8 ms | 19.5 ms | 20.5 ms | median | 50 |
| <a id="wall-online-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>wall-online | 3.49 ms | 3.45 ms | 3.55 ms | median | 50 |
| <a id="wall-online-p90-t3-n4-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block8"></a>wall-online-p90 | 4.79 ms | 3.49 ms | 20.1 ms | p90 | 50 |

<a id="t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>

## t = 3, n = 5, f = 1, form = three signers, images = grid, stock = for one signature, pool = 16, block = 12

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>accept | 0.272 | 0.0667 | 1 | mean | 184 |
| <a id="attempts-used-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>attempts-used | 3.68 | 1 | 15 | mean | 50 |
| <a id="bytes-first-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>bytes-first | 15.8 kB | 15.7 kB | 19.6 kB | mean | 50 |
| <a id="bytes-keygen-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>bytes-keygen | 36.4 kB | 36.4 kB | 36.4 kB | mean | 50 |
| <a id="bytes-later-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>bytes-later | 15.8 kB | 15.7 kB | 19.6 kB | mean | 50 |
| <a id="bytes-offline-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>bytes-offline | 13.6 kB | 13.6 kB | 13.6 kB | mean | 50 |
| <a id="bytes-online-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>bytes-online | 2.19 kB | 2.11 kB | 5.96 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>coordinator-bytes-keygen | 593 kB | 593 kB | 593 kB | mean | 50 |
| <a id="coordinator-bytes-later-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>coordinator-bytes-later | 75.2 kB | 74.8 kB | 97.3 kB | mean | 50 |
| <a id="coordinator-bytes-offline-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>coordinator-bytes-offline | 74 kB | 74 kB | 74 kB | mean | 50 |
| <a id="coordinator-bytes-online-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>coordinator-bytes-online | 1.22 kB | 762 B | 23.3 kB | mean | 50 |
| <a id="cpu-coordinator-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>cpu-coordinator | 3.59 ms | 3.56 ms | 3.63 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>cpu-coordinator-keygen | 5.12 ms | 5.1 ms | 5.15 ms | median | 50 |
| <a id="cpu-coordinator-offline-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>cpu-coordinator-offline | 737 µs | 726 µs | 753 µs | median | 50 |
| <a id="cpu-coordinator-online-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>cpu-coordinator-online | 2.86 ms | 2.83 ms | 2.89 ms | median | 50 |
| <a id="cpu-party-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>cpu-party | 26.9 ms | 26.3 ms | 27.5 ms | median | 50 |
| <a id="cpu-party-keygen-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>cpu-party-keygen | 12.3 ms | 12 ms | 12.5 ms | median | 50 |
| <a id="cpu-party-mean-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>cpu-party-mean | 26.3 ms | 25.9 ms | 26.9 ms | median | 50 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>cpu-party-mean-keygen | 11.7 ms | 11.5 ms | 11.8 ms | median | 50 |
| <a id="cpu-party-mean-offline-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>cpu-party-mean-offline | 23.2 ms | 22.8 ms | 23.6 ms | median | 50 |
| <a id="cpu-party-mean-online-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>cpu-party-mean-online | 3.04 ms | 3.03 ms | 3.08 ms | median | 50 |
| <a id="cpu-party-offline-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>cpu-party-offline | 23.8 ms | 23.3 ms | 24.2 ms | median | 50 |
| <a id="cpu-party-online-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>cpu-party-online | 3.07 ms | 3.05 ms | 3.12 ms | median | 50 |
| <a id="in-bytes-keygen-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>in-bytes-keygen | 122 kB | 122 kB | 122 kB | mean | 50 |
| <a id="in-bytes-later-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>in-bytes-later | 25.1 kB | 24.9 kB | 32.4 kB | mean | 50 |
| <a id="in-bytes-offline-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>in-bytes-offline | 24.7 kB | 24.7 kB | 24.7 kB | mean | 50 |
| <a id="in-bytes-online-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>in-bytes-online | 405 B | 254 B | 7.78 kB | mean | 50 |
| <a id="rounds-keygen-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>rounds-keygen | 5 | 5 | 5 | mean | 50 |
| <a id="rounds-offline-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>rounds-offline | 2 | 2 | 2 | mean | 51 |
| <a id="rounds-online-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>rounds-online | 3.16 | 3 | 9 | mean | 50 |
| <a id="rounds-online-p90-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 50 |
| <a id="rounds-pool-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>rounds-pool | 31 | 31 | 31 | mean | 50 |
| <a id="store-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>store | 59.7 kB | 59.7 kB | 59.7 kB | mean | 50 |
| <a id="store-pool-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>store-pool | 382 kB | 382 kB | 382 kB | mean | 50 |
| <a id="waits-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>waits | 0.02 | 0 | 1 | mean | 50 |
| <a id="wall-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>wall | 30.6 ms | 30.3 ms | 31.4 ms | median | 50 |
| <a id="wall-first-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>wall-first | 30.6 ms | 30.3 ms | 31.4 ms | median | 50 |
| <a id="wall-keygen-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>wall-keygen | 19.1 ms | 18.8 ms | 19.5 ms | median | 50 |
| <a id="wall-offline-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>wall-offline | 24.7 ms | 24.1 ms | 25.4 ms | median | 50 |
| <a id="wall-online-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>wall-online | 5.93 ms | 5.89 ms | 6.01 ms | median | 50 |
| <a id="wall-online-p90-t3-n5-f1-form-three-signers-images-grid-stock-for-one-signature-pool16-block12"></a>wall-online-p90 | 6.19 ms | 5.93 ms | 15.9 ms | p90 | 50 |

<a id="t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>

## t = 3, n = 5, f = 1, form = three signers, pieces = Gaussian, images = grid, pool = 1024, block = 24

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>accept | 0.345 | 0.306 | 0.371 | mean | 2817 |
| <a id="attempts-used-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>attempts-used | 2.93 | 2.71 | 3.33 | mean | 960 |
| <a id="bytes-first-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-first | 53.3 kB | 53.3 kB | 53.3 kB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-keygen | 36.4 kB | 36.4 kB | 36.4 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-later | 4.7 kB | 4.5 kB | 5.06 kB | mean | 960 |
| <a id="bytes-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-offline | 2.77 kB | 2.58 kB | 3.1 kB | mean | 960 |
| <a id="bytes-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>bytes-online | 1.94 kB | 1.92 kB | 1.95 kB | mean | 960 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>coordinator-bytes-keygen | 593 kB | 593 kB | 593 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>coordinator-bytes-later | 16.9 kB | 15.7 kB | 18.9 kB | mean | 960 |
| <a id="coordinator-bytes-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>coordinator-bytes-offline | 16 kB | 14.9 kB | 18 kB | mean | 960 |
| <a id="coordinator-bytes-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>coordinator-bytes-online | 821 B | 813 B | 830 B | mean | 960 |
| <a id="cpu-coordinator-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-coordinator | 2.19 ms | 2.17 ms | 2.25 ms | median | 960 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-coordinator-keygen | 5.06 ms | 5.05 ms | 5.15 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-coordinator-offline | 131 µs | 130 µs | 147 µs | median | 960 |
| <a id="cpu-coordinator-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-coordinator-online | 2.06 ms | 2.04 ms | 2.1 ms | median | 960 |
| <a id="cpu-party-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party | 6.56 ms | 6.5 ms | 6.97 ms | median | 960 |
| <a id="cpu-party-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-keygen | 20.3 ms | 20.2 ms | 20.9 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-mean | 6.49 ms | 6.43 ms | 6.91 ms | median | 960 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-mean-keygen | 17.9 ms | 17.8 ms | 18.3 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-mean-offline | 4.28 ms | 4.24 ms | 4.66 ms | median | 960 |
| <a id="cpu-party-mean-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-mean-online | 2.21 ms | 2.2 ms | 2.25 ms | median | 960 |
| <a id="cpu-party-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-offline | 4.31 ms | 4.26 ms | 4.68 ms | median | 960 |
| <a id="cpu-party-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>cpu-party-online | 2.25 ms | 2.25 ms | 2.29 ms | median | 960 |
| <a id="in-bytes-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>in-bytes-keygen | 122 kB | 122 kB | 122 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>in-bytes-later | 5.62 kB | 5.24 kB | 6.29 kB | mean | 960 |
| <a id="in-bytes-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>in-bytes-offline | 5.34 kB | 4.97 kB | 6.01 kB | mean | 960 |
| <a id="in-bytes-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>in-bytes-online | 274 B | 271 B | 277 B | mean | 960 |
| <a id="rounds-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 125 |
| <a id="rounds-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-online | 3.13 | 3.08 | 3.21 | mean | 960 |
| <a id="rounds-online-p90-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-online-p90 | 3 | 3 | 9 | p90 | 960 |
| <a id="rounds-pool-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>rounds-pool | 31 | 31 | 31 | mean | 6 |
| <a id="store-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>store | 59.7 kB | 59.7 kB | 59.7 kB | mean | 3 |
| <a id="store-pool-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>store-pool | 1.31 MB | 1.31 MB | 1.31 MB | mean | 3 |
| <a id="verify-bytes-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>verify-time | 201 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>waits | 0 | 0 | 0 | mean | 960 |
| <a id="wall-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall | 8.86 ms | 8.79 ms | 9.35 ms | median | 960 |
| <a id="wall-first-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-first | 119 ms | 119 ms | 121 ms | median | 3 |
| <a id="wall-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-keygen | 27.6 ms | 27.4 ms | 28.2 ms | median | 3 |
| <a id="wall-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-offline | 4.52 ms | 4.48 ms | 4.93 ms | median | 960 |
| <a id="wall-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-online | 4.34 ms | 4.31 ms | 4.42 ms | median | 960 |
| <a id="wall-online-p90-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-pool1024-block24"></a>wall-online-p90 | 4.31 ms | 4.16 ms | 14.2 ms | p90 | 960 |

<a id="t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>

## t = 3, n = 5, f = 1, form = three signers, images = grid, pool = 1024, block = 24

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>accept | 0.246 | 0.23 | 0.273 | mean | 2561 |
| <a id="attempts-used-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>attempts-used | 4.19 | 3.74 | 4.55 | mean | 611 |
| <a id="bytes-first-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-first | 53.5 kB | 53.5 kB | 53.5 kB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-keygen | 36.4 kB | 36.4 kB | 36.4 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-later | 6.22 kB | 5.78 kB | 6.58 kB | mean | 611 |
| <a id="bytes-offline-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-offline | 4.03 kB | 3.62 kB | 4.36 kB | mean | 611 |
| <a id="bytes-online-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>bytes-online | 2.2 kB | 2.16 kB | 2.23 kB | mean | 611 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>coordinator-bytes-keygen | 593 kB | 593 kB | 593 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>coordinator-bytes-later | 24.2 kB | 21.7 kB | 26.1 kB | mean | 611 |
| <a id="coordinator-bytes-offline-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>coordinator-bytes-offline | 23.3 kB | 20.8 kB | 25.2 kB | mean | 611 |
| <a id="coordinator-bytes-online-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>coordinator-bytes-online | 918 B | 904 B | 930 B | mean | 611 |
| <a id="cpu-coordinator-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-coordinator | 3.31 ms | 3.25 ms | 3.35 ms | median | 611 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-coordinator-keygen | 5.07 ms | 5.05 ms | 5.11 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-coordinator-offline | 209 µs | 196 µs | 213 µs | median | 611 |
| <a id="cpu-coordinator-online-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-coordinator-online | 3.1 ms | 3.06 ms | 3.14 ms | median | 611 |
| <a id="cpu-party-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party | 9.84 ms | 9.37 ms | 10 ms | median | 611 |
| <a id="cpu-party-keygen-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-keygen | 12.5 ms | 12.4 ms | 12.7 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-mean | 9.76 ms | 9.31 ms | 9.95 ms | median | 611 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-mean-keygen | 11.7 ms | 11.7 ms | 11.9 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-mean-offline | 6.36 ms | 5.96 ms | 6.51 ms | median | 611 |
| <a id="cpu-party-mean-online-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-mean-online | 3.4 ms | 3.35 ms | 3.44 ms | median | 611 |
| <a id="cpu-party-offline-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-offline | 6.4 ms | 5.99 ms | 6.55 ms | median | 611 |
| <a id="cpu-party-online-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>cpu-party-online | 3.43 ms | 3.38 ms | 3.47 ms | median | 611 |
| <a id="in-bytes-keygen-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>in-bytes-keygen | 122 kB | 122 kB | 122 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>in-bytes-later | 8.06 kB | 7.25 kB | 8.71 kB | mean | 611 |
| <a id="in-bytes-offline-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>in-bytes-offline | 7.75 kB | 6.95 kB | 8.4 kB | mean | 611 |
| <a id="in-bytes-online-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>in-bytes-online | 306 B | 301 B | 310 B | mean | 611 |
| <a id="rounds-keygen-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 127 |
| <a id="rounds-online-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-online | 3.21 | 3.14 | 3.27 | mean | 611 |
| <a id="rounds-online-p90-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-online-p90 | 4 | 3 | 8 | p90 | 611 |
| <a id="rounds-pool-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>rounds-pool | 31 | 31 | 31 | mean | 6 |
| <a id="store-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>store | 59.7 kB | 59.7 kB | 59.7 kB | mean | 3 |
| <a id="store-pool-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>store-pool | 1.55 MB | 1.55 MB | 1.55 MB | mean | 3 |
| <a id="verify-bytes-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 992 |
| <a id="waits-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>waits | 0 | 0 | 0 | mean | 611 |
| <a id="wall-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>wall | 13.3 ms | 12.7 ms | 13.5 ms | median | 611 |
| <a id="wall-first-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-first | 121 ms | 121 ms | 122 ms | median | 3 |
| <a id="wall-keygen-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-keygen | 19.5 ms | 19 ms | 19.5 ms | median | 3 |
| <a id="wall-offline-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-offline | 6.7 ms | 6.28 ms | 6.87 ms | median | 611 |
| <a id="wall-online-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-online | 6.57 ms | 6.47 ms | 6.65 ms | median | 611 |
| <a id="wall-online-p90-t3-n5-f1-form-three-signers-images-grid-pool1024-block24"></a>wall-online-p90 | 9.56 ms | 5.96 ms | 17.7 ms | p90 | 611 |

<a id="t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>

## t = 3, n = 5, f = 1, form = three signers, pieces = Gaussian, pool = 1024, block = 24

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>accept | 0.339 | 0.329 | 0.351 | mean | 2836 |
| <a id="attempts-used-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>attempts-used | 3.03 | 2.94 | 3.11 | mean | 937 |
| <a id="bytes-first-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-first | 55.6 kB | 55.6 kB | 55.7 kB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-keygen | 36.4 kB | 36.4 kB | 36.4 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-later | 5.12 kB | 5.04 kB | 5.21 kB | mean | 937 |
| <a id="bytes-offline-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-offline | 3.13 kB | 3.06 kB | 3.21 kB | mean | 937 |
| <a id="bytes-online-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>bytes-online | 2 kB | 1.97 kB | 2.01 kB | mean | 937 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>coordinator-bytes-keygen | 593 kB | 593 kB | 593 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>coordinator-bytes-later | 19.2 kB | 18.6 kB | 19.8 kB | mean | 937 |
| <a id="coordinator-bytes-offline-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>coordinator-bytes-offline | 18.2 kB | 17.8 kB | 18.7 kB | mean | 937 |
| <a id="coordinator-bytes-online-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>coordinator-bytes-online | 1.03 kB | 836 B | 1.14 kB | mean | 937 |
| <a id="cpu-coordinator-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-coordinator | 2.26 ms | 2.25 ms | 2.27 ms | median | 937 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-coordinator-keygen | 6.44 ms | 6.44 ms | 6.49 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-coordinator-offline | 146 µs | 145 µs | 149 µs | median | 937 |
| <a id="cpu-coordinator-online-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-coordinator-online | 2.11 ms | 2.11 ms | 2.12 ms | median | 937 |
| <a id="cpu-party-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party | 4.56 ms | 4.53 ms | 4.58 ms | median | 937 |
| <a id="cpu-party-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-keygen | 23.2 ms | 23.2 ms | 23.6 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-mean | 4.5 ms | 4.46 ms | 4.52 ms | median | 937 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-mean-keygen | 20.8 ms | 20.8 ms | 20.9 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-mean-offline | 2.18 ms | 2.16 ms | 2.2 ms | median | 937 |
| <a id="cpu-party-mean-online-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-mean-online | 2.31 ms | 2.29 ms | 2.32 ms | median | 937 |
| <a id="cpu-party-offline-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-offline | 2.19 ms | 2.18 ms | 2.22 ms | median | 937 |
| <a id="cpu-party-online-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>cpu-party-online | 2.35 ms | 2.34 ms | 2.36 ms | median | 937 |
| <a id="in-bytes-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>in-bytes-keygen | 122 kB | 122 kB | 122 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>in-bytes-later | 6.4 kB | 6.21 kB | 6.6 kB | mean | 937 |
| <a id="in-bytes-offline-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>in-bytes-offline | 6.06 kB | 5.93 kB | 6.22 kB | mean | 937 |
| <a id="in-bytes-online-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>in-bytes-online | 344 B | 279 B | 378 B | mean | 937 |
| <a id="rounds-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 127 |
| <a id="rounds-online-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-online | 3.2 | 3.19 | 3.22 | mean | 937 |
| <a id="rounds-online-p90-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-online-p90 | 3 | 3 | 13 | p90 | 937 |
| <a id="rounds-pool-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>rounds-pool | 31 | 31 | 31 | mean | 6 |
| <a id="store-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>store | 59.7 kB | 59.7 kB | 59.7 kB | mean | 3 |
| <a id="store-pool-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>store-pool | 1.31 MB | 1.31 MB | 1.31 MB | mean | 3 |
| <a id="verify-bytes-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>waits | 0.00213 | 0 | 0.00323 | mean | 937 |
| <a id="wall-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall | 6.87 ms | 6.82 ms | 6.89 ms | median | 937 |
| <a id="wall-first-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-first | 101 ms | 101 ms | 102 ms | median | 3 |
| <a id="wall-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-keygen | 31.6 ms | 31.5 ms | 31.8 ms | median | 3 |
| <a id="wall-offline-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-offline | 2.35 ms | 2.33 ms | 2.38 ms | median | 937 |
| <a id="wall-online-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-online | 4.5 ms | 4.47 ms | 4.51 ms | median | 937 |
| <a id="wall-online-p90-t3-n5-f1-form-three-signers-pieces-gaussian-pool1024-block24"></a>wall-online-p90 | 4.37 ms | 4.16 ms | 26.7 ms | p90 | 937 |

<a id="t3-n5-f1-form-three-signers-pool1024-block24"></a>

## t = 3, n = 5, f = 1, form = three signers, pool = 1024, block = 24

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-form-three-signers-pool1024-block24"></a>accept | 0.228 | 0.224 | 0.234 | mean | 2682 |
| <a id="attempts-used-t3-n5-f1-form-three-signers-pool1024-block24"></a>attempts-used | 4.54 | 4.45 | 4.71 | mean | 591 |
| <a id="bytes-first-t3-n5-f1-form-three-signers-pool1024-block24"></a>bytes-first | 55.8 kB | 55.8 kB | 55.8 kB | mean | 3 |
| <a id="bytes-keygen-t3-n5-f1-form-three-signers-pool1024-block24"></a>bytes-keygen | 36.4 kB | 36.4 kB | 36.4 kB | mean | 3 |
| <a id="bytes-later-t3-n5-f1-form-three-signers-pool1024-block24"></a>bytes-later | 6.98 kB | 6.8 kB | 7.21 kB | mean | 591 |
| <a id="bytes-offline-t3-n5-f1-form-three-signers-pool1024-block24"></a>bytes-offline | 4.76 kB | 4.65 kB | 4.95 kB | mean | 591 |
| <a id="bytes-online-t3-n5-f1-form-three-signers-pool1024-block24"></a>bytes-online | 2.21 kB | 2.15 kB | 2.26 kB | mean | 591 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-form-three-signers-pool1024-block24"></a>coordinator-bytes-keygen | 593 kB | 593 kB | 593 kB | mean | 3 |
| <a id="coordinator-bytes-later-t3-n5-f1-form-three-signers-pool1024-block24"></a>coordinator-bytes-later | 28.6 kB | 27.9 kB | 29.7 kB | mean | 591 |
| <a id="coordinator-bytes-offline-t3-n5-f1-form-three-signers-pool1024-block24"></a>coordinator-bytes-offline | 27.7 kB | 27 kB | 28.7 kB | mean | 591 |
| <a id="coordinator-bytes-online-t3-n5-f1-form-three-signers-pool1024-block24"></a>coordinator-bytes-online | 921 B | 895 B | 940 B | mean | 591 |
| <a id="cpu-coordinator-t3-n5-f1-form-three-signers-pool1024-block24"></a>cpu-coordinator | 3.42 ms | 3.37 ms | 3.45 ms | median | 591 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-form-three-signers-pool1024-block24"></a>cpu-coordinator-keygen | 6.41 ms | 6.39 ms | 6.51 ms | median | 3 |
| <a id="cpu-coordinator-offline-t3-n5-f1-form-three-signers-pool1024-block24"></a>cpu-coordinator-offline | 221 µs | 220 µs | 227 µs | median | 591 |
| <a id="cpu-coordinator-online-t3-n5-f1-form-three-signers-pool1024-block24"></a>cpu-coordinator-online | 3.2 ms | 3.15 ms | 3.22 ms | median | 591 |
| <a id="cpu-party-t3-n5-f1-form-three-signers-pool1024-block24"></a>cpu-party | 6.88 ms | 6.77 ms | 6.97 ms | median | 591 |
| <a id="cpu-party-keygen-t3-n5-f1-form-three-signers-pool1024-block24"></a>cpu-party-keygen | 15.4 ms | 15.1 ms | 15.7 ms | median | 3 |
| <a id="cpu-party-mean-t3-n5-f1-form-three-signers-pool1024-block24"></a>cpu-party-mean | 6.83 ms | 6.74 ms | 6.92 ms | median | 591 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-form-three-signers-pool1024-block24"></a>cpu-party-mean-keygen | 14.8 ms | 14.6 ms | 14.9 ms | median | 3 |
| <a id="cpu-party-mean-offline-t3-n5-f1-form-three-signers-pool1024-block24"></a>cpu-party-mean-offline | 3.31 ms | 3.29 ms | 3.39 ms | median | 591 |
| <a id="cpu-party-mean-online-t3-n5-f1-form-three-signers-pool1024-block24"></a>cpu-party-mean-online | 3.52 ms | 3.45 ms | 3.53 ms | median | 591 |
| <a id="cpu-party-offline-t3-n5-f1-form-three-signers-pool1024-block24"></a>cpu-party-offline | 3.34 ms | 3.31 ms | 3.42 ms | median | 591 |
| <a id="cpu-party-online-t3-n5-f1-form-three-signers-pool1024-block24"></a>cpu-party-online | 3.54 ms | 3.47 ms | 3.55 ms | median | 591 |
| <a id="in-bytes-keygen-t3-n5-f1-form-three-signers-pool1024-block24"></a>in-bytes-keygen | 122 kB | 122 kB | 122 kB | mean | 3 |
| <a id="in-bytes-later-t3-n5-f1-form-three-signers-pool1024-block24"></a>in-bytes-later | 9.53 kB | 9.3 kB | 9.89 kB | mean | 591 |
| <a id="in-bytes-offline-t3-n5-f1-form-three-signers-pool1024-block24"></a>in-bytes-offline | 9.22 kB | 9 kB | 9.58 kB | mean | 591 |
| <a id="in-bytes-online-t3-n5-f1-form-three-signers-pool1024-block24"></a>in-bytes-online | 307 B | 298 B | 313 B | mean | 591 |
| <a id="rounds-keygen-t3-n5-f1-form-three-signers-pool1024-block24"></a>rounds-keygen | 5 | 5 | 5 | mean | 3 |
| <a id="rounds-offline-t3-n5-f1-form-three-signers-pool1024-block24"></a>rounds-offline | 2 | 2 | 2 | mean | 131 |
| <a id="rounds-online-t3-n5-f1-form-three-signers-pool1024-block24"></a>rounds-online | 3.24 | 3.15 | 3.3 | mean | 591 |
| <a id="rounds-online-p90-t3-n5-f1-form-three-signers-pool1024-block24"></a>rounds-online-p90 | 4 | 3 | 10 | p90 | 591 |
| <a id="rounds-pool-t3-n5-f1-form-three-signers-pool1024-block24"></a>rounds-pool | 31 | 31 | 31 | mean | 6 |
| <a id="store-t3-n5-f1-form-three-signers-pool1024-block24"></a>store | 59.7 kB | 59.7 kB | 59.7 kB | mean | 3 |
| <a id="store-pool-t3-n5-f1-form-three-signers-pool1024-block24"></a>store-pool | 1.55 MB | 1.55 MB | 1.55 MB | mean | 3 |
| <a id="verify-bytes-t3-n5-f1-form-three-signers-pool1024-block24"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n5-f1-form-three-signers-pool1024-block24"></a>verify-time | 200 µs | 200 µs | 201 µs | median | 992 |
| <a id="waits-t3-n5-f1-form-three-signers-pool1024-block24"></a>waits | 0 | 0 | 0 | mean | 591 |
| <a id="wall-t3-n5-f1-form-three-signers-pool1024-block24"></a>wall | 10.4 ms | 10.2 ms | 10.5 ms | median | 591 |
| <a id="wall-first-t3-n5-f1-form-three-signers-pool1024-block24"></a>wall-first | 103 ms | 102 ms | 103 ms | median | 3 |
| <a id="wall-keygen-t3-n5-f1-form-three-signers-pool1024-block24"></a>wall-keygen | 23.6 ms | 23.3 ms | 24 ms | median | 3 |
| <a id="wall-offline-t3-n5-f1-form-three-signers-pool1024-block24"></a>wall-offline | 3.57 ms | 3.54 ms | 3.65 ms | median | 591 |
| <a id="wall-online-t3-n5-f1-form-three-signers-pool1024-block24"></a>wall-online | 6.79 ms | 6.66 ms | 6.82 ms | median | 591 |
| <a id="wall-online-p90-t3-n5-f1-form-three-signers-pool1024-block24"></a>wall-online-p90 | 10.2 ms | 5.93 ms | 22.3 ms | p90 | 591 |

<a id="t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>

## t = 3, n = 5, f = 1, form = three signers, pieces = Gaussian, images = grid, stock = for one signature, pool = 16, block = 9

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>accept | 0.365 | 0.105 | 1 | mean | 148 |
| <a id="attempts-used-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>attempts-used | 2.96 | 1 | 19 | mean | 50 |
| <a id="bytes-first-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>bytes-first | 13.6 kB | 12.9 kB | 32.6 kB | mean | 50 |
| <a id="bytes-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>bytes-keygen | 36.4 kB | 36.4 kB | 36.4 kB | mean | 50 |
| <a id="bytes-later-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>bytes-later | 13.6 kB | 12.9 kB | 32.6 kB | mean | 50 |
| <a id="bytes-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>bytes-offline | 11 kB | 11 kB | 11 kB | mean | 50 |
| <a id="bytes-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>bytes-online | 2.6 kB | 1.91 kB | 21.6 kB | mean | 50 |
| <a id="coordinator-bytes-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>coordinator-bytes-keygen | 593 kB | 593 kB | 593 kB | mean | 50 |
| <a id="coordinator-bytes-later-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>coordinator-bytes-later | 62.2 kB | 59.2 kB | 158 kB | mean | 50 |
| <a id="coordinator-bytes-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>coordinator-bytes-offline | 58.5 kB | 58.5 kB | 58.5 kB | mean | 50 |
| <a id="coordinator-bytes-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>coordinator-bytes-online | 3.72 kB | 729 B | 99.1 kB | mean | 50 |
| <a id="cpu-coordinator-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>cpu-coordinator | 2.56 ms | 2.54 ms | 2.58 ms | median | 50 |
| <a id="cpu-coordinator-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>cpu-coordinator-keygen | 5.02 ms | 5.01 ms | 5.05 ms | median | 50 |
| <a id="cpu-coordinator-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>cpu-coordinator-offline | 572 µs | 567 µs | 578 µs | median | 50 |
| <a id="cpu-coordinator-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>cpu-coordinator-online | 1.99 ms | 1.97 ms | 2.01 ms | median | 50 |
| <a id="cpu-party-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>cpu-party | 23 ms | 22.1 ms | 23.5 ms | median | 50 |
| <a id="cpu-party-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>cpu-party-keygen | 20.5 ms | 20.3 ms | 20.7 ms | median | 50 |
| <a id="cpu-party-mean-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>cpu-party-mean | 22.2 ms | 21.6 ms | 22.7 ms | median | 50 |
| <a id="cpu-party-mean-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>cpu-party-mean-keygen | 18 ms | 17.9 ms | 18.1 ms | median | 50 |
| <a id="cpu-party-mean-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>cpu-party-mean-offline | 20 ms | 19.4 ms | 20.6 ms | median | 50 |
| <a id="cpu-party-mean-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>cpu-party-mean-online | 2.06 ms | 2.04 ms | 2.12 ms | median | 50 |
| <a id="cpu-party-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>cpu-party-offline | 20.9 ms | 19.9 ms | 21.1 ms | median | 50 |
| <a id="cpu-party-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>cpu-party-online | 2.1 ms | 2.08 ms | 2.15 ms | median | 50 |
| <a id="in-bytes-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>in-bytes-keygen | 122 kB | 122 kB | 122 kB | mean | 50 |
| <a id="in-bytes-later-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>in-bytes-later | 20.7 kB | 19.7 kB | 52.5 kB | mean | 50 |
| <a id="in-bytes-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>in-bytes-offline | 19.5 kB | 19.5 kB | 19.5 kB | mean | 50 |
| <a id="in-bytes-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>in-bytes-online | 1.24 kB | 243 B | 33 kB | mean | 50 |
| <a id="rounds-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>rounds-keygen | 5 | 5 | 5 | mean | 50 |
| <a id="rounds-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>rounds-offline | 2 | 2 | 2 | mean | 53 |
| <a id="rounds-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>rounds-online | 4.84 | 3 | 49 | mean | 50 |
| <a id="rounds-online-p90-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>rounds-online-p90 | 3 | 3 | 49 | p90 | 50 |
| <a id="rounds-pool-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>rounds-pool | 31 | 31 | 31 | mean | 52 |
| <a id="store-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>store | 59.7 kB | 59.7 kB | 59.7 kB | mean | 50 |
| <a id="store-pool-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>store-pool | 293 kB | 292 kB | 316 kB | mean | 50 |
| <a id="waits-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>waits | 0.1 | 0 | 3 | mean | 50 |
| <a id="wall-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>wall | 25.9 ms | 24.8 ms | 26.4 ms | median | 50 |
| <a id="wall-first-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>wall-first | 25.9 ms | 24.8 ms | 26.4 ms | median | 50 |
| <a id="wall-keygen-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>wall-keygen | 27.6 ms | 27.3 ms | 27.9 ms | median | 50 |
| <a id="wall-offline-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>wall-offline | 21.7 ms | 20.7 ms | 22.3 ms | median | 50 |
| <a id="wall-online-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>wall-online | 4.1 ms | 4.06 ms | 4.17 ms | median | 50 |
| <a id="wall-online-p90-t3-n5-f1-form-three-signers-pieces-gaussian-images-grid-stock-for-one-signature-pool16-block9"></a>wall-online-p90 | 4.25 ms | 4.1 ms | 47.4 ms | p90 | 50 |
