# Measured costs: The own-key timelock, with late release

The rows run under the zero salt, so they include no posting of a seed and no check of its proof. See the [page](../../ideas/seeds/timelocks.md), [specification](../../specs/own-key-timelock.md), [own-key-timelock](../../code/own-key-timelock).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

Costs of this design: *ciphertext-bytes*: a sealed message of 32 bytes; *bytes-offline*: a party's two signed batches, divided by the views; *bytes-online*: the field of one vote; *cpu-party-offline*: making and signing both batches and filling the board from all posts, divided by the views; *cpu-party-online*: the fields of two own votes and t - 1 checks of parties with slots, for one view; *cpu-party-mean-online*: its mean over all N parties, of which f have no slot, so that their fields are zeros and only the checks cost time; *verify-bytes-first*: all posts of the epoch, which a sender reads before its first message; *verify-time-first*: filling the board from them; *verify-bytes*: all posts, divided by the views; *verify-time*: filling the board, divided by the views; *check-time*: the check of one field; *seal-time*: sealing one message on a filled board; *open-time*: opening one message with t fields.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh own-key-timelock` | measured, 4 | `c6b875b69737` |

<a id="t3-n4-f1-threshold2-views64"></a>

## t = 3, n = 4, f = 1, threshold = 2, views = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t3-n4-f1-threshold2-views64"></a>bytes-offline | 1.7 kB | 1.7 kB | 1.7 kB | mean | 576 |
| <a id="bytes-online-t3-n4-f1-threshold2-views64"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="check-time-t3-n4-f1-threshold2-views64"></a>check-time | 98.1 µs | 98 µs | 98.3 µs | median | 1984 |
| <a id="ciphertext-bytes-t3-n4-f1-threshold2-views64"></a>ciphertext-bytes | 4.99 kB | 4.99 kB | 4.99 kB | mean | 1 |
| <a id="cpu-party-t3-n4-f1-threshold2-views64"></a>cpu-party | 663 µs | 656 µs | 683 µs | median | 576 |
| <a id="cpu-party-mean-t3-n4-f1-threshold2-views64"></a>cpu-party-mean | 600 µs | 599 µs | 610 µs | median | 576 |
| <a id="cpu-party-mean-offline-t3-n4-f1-threshold2-views64"></a>cpu-party-mean-offline | 214 µs | 212 µs | 222 µs | median | 576 |
| <a id="cpu-party-mean-online-t3-n4-f1-threshold2-views64"></a>cpu-party-mean-online | 387 µs | 387 µs | 387 µs | median | 576 |
| <a id="cpu-party-offline-t3-n4-f1-threshold2-views64"></a>cpu-party-offline | 238 µs | 223 µs | 246 µs | median | 576 |
| <a id="cpu-party-online-t3-n4-f1-threshold2-views64"></a>cpu-party-online | 439 µs | 439 µs | 440 µs | median | 576 |
| <a id="open-time-t3-n4-f1-threshold2-views64"></a>open-time | 1.05 ms | 1.05 ms | 1.06 ms | median | 248 |
| <a id="seal-time-t3-n4-f1-threshold2-views64"></a>seal-time | 328 µs | 328 µs | 329 µs | median | 496 |
| <a id="verify-bytes-t3-n4-f1-threshold2-views64"></a>verify-bytes | 6.81 kB | 6.81 kB | 6.81 kB | mean | 576 |
| <a id="verify-bytes-first-t3-n4-f1-threshold2-views64"></a>verify-bytes-first | 436 kB | 436 kB | 436 kB | mean | 9 |
| <a id="verify-time-t3-n4-f1-threshold2-views64"></a>verify-time | 64.3 µs | 64.2 µs | 64.5 µs | median | 576 |
| <a id="verify-time-first-t3-n4-f1-threshold2-views64"></a>verify-time-first | 4.12 ms | 4.11 ms | 4.13 ms | median | 9 |

<a id="t7-n10-f3-threshold4-views64"></a>

## t = 7, n = 10, f = 3, threshold = 4, views = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t7-n10-f3-threshold4-views64"></a>bytes-offline | 1.7 kB | 1.7 kB | 1.7 kB | mean | 576 |
| <a id="bytes-online-t7-n10-f3-threshold4-views64"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="check-time-t7-n10-f3-threshold4-views64"></a>check-time | 98.1 µs | 98 µs | 98.3 µs | median | 1984 |
| <a id="ciphertext-bytes-t7-n10-f3-threshold4-views64"></a>ciphertext-bytes | 11.5 kB | 11.5 kB | 11.5 kB | mean | 1 |
| <a id="cpu-party-t7-n10-f3-threshold4-views64"></a>cpu-party | 1.2 ms | 1.2 ms | 1.2 ms | median | 576 |
| <a id="cpu-party-mean-t7-n10-f3-threshold4-views64"></a>cpu-party-mean | 1.11 ms | 1.11 ms | 1.12 ms | median | 576 |
| <a id="cpu-party-mean-offline-t7-n10-f3-threshold4-views64"></a>cpu-party-mean-offline | 311 µs | 308 µs | 313 µs | median | 576 |
| <a id="cpu-party-mean-online-t7-n10-f3-threshold4-views64"></a>cpu-party-mean-online | 803 µs | 803 µs | 803 µs | median | 576 |
| <a id="cpu-party-offline-t7-n10-f3-threshold4-views64"></a>cpu-party-offline | 338 µs | 333 µs | 351 µs | median | 576 |
| <a id="cpu-party-online-t7-n10-f3-threshold4-views64"></a>cpu-party-online | 867 µs | 866 µs | 867 µs | median | 576 |
| <a id="open-time-t7-n10-f3-threshold4-views64"></a>open-time | 2.52 ms | 2.52 ms | 2.53 ms | median | 62 |
| <a id="seal-time-t7-n10-f3-threshold4-views64"></a>seal-time | 768 µs | 766 µs | 769 µs | median | 248 |
| <a id="verify-bytes-t7-n10-f3-threshold4-views64"></a>verify-bytes | 17 kB | 17 kB | 17 kB | mean | 576 |
| <a id="verify-bytes-first-t7-n10-f3-threshold4-views64"></a>verify-bytes-first | 1.09 MB | 1.09 MB | 1.09 MB | mean | 9 |
| <a id="verify-time-t7-n10-f3-threshold4-views64"></a>verify-time | 158 µs | 153 µs | 158 µs | median | 576 |
| <a id="verify-time-first-t7-n10-f3-threshold4-views64"></a>verify-time-first | 10.1 ms | 9.78 ms | 10.1 ms | median | 9 |

<a id="t17-n25-f8-threshold9-views64"></a>

## t = 17, n = 25, f = 8, threshold = 9, views = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t17-n25-f8-threshold9-views64"></a>bytes-offline | 1.7 kB | 1.7 kB | 1.7 kB | mean | 576 |
| <a id="bytes-online-t17-n25-f8-threshold9-views64"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="check-time-t17-n25-f8-threshold9-views64"></a>check-time | 98.1 µs | 98.1 µs | 98.2 µs | median | 1984 |
| <a id="ciphertext-bytes-t17-n25-f8-threshold9-views64"></a>ciphertext-bytes | 27.8 kB | 27.8 kB | 27.8 kB | mean | 1 |
| <a id="cpu-party-t17-n25-f8-threshold9-views64"></a>cpu-party | 2.52 ms | 2.51 ms | 2.52 ms | median | 576 |
| <a id="cpu-party-mean-t17-n25-f8-threshold9-views64"></a>cpu-party-mean | 2.41 ms | 2.4 ms | 2.41 ms | median | 576 |
| <a id="cpu-party-mean-offline-t17-n25-f8-threshold9-views64"></a>cpu-party-mean-offline | 542 µs | 537 µs | 545 µs | median | 576 |
| <a id="cpu-party-mean-online-t17-n25-f8-threshold9-views64"></a>cpu-party-mean-online | 1.87 ms | 1.86 ms | 1.87 ms | median | 576 |
| <a id="cpu-party-offline-t17-n25-f8-threshold9-views64"></a>cpu-party-offline | 589 µs | 578 µs | 591 µs | median | 576 |
| <a id="cpu-party-online-t17-n25-f8-threshold9-views64"></a>cpu-party-online | 1.93 ms | 1.93 ms | 1.93 ms | median | 576 |
| <a id="open-time-t17-n25-f8-threshold9-views64"></a>open-time | 6.31 ms | 6.29 ms | 6.32 ms | median | 31 |
| <a id="seal-time-t17-n25-f8-threshold9-views64"></a>seal-time | 1.94 ms | 1.94 ms | 1.95 ms | median | 124 |
| <a id="verify-bytes-t17-n25-f8-threshold9-views64"></a>verify-bytes | 42.6 kB | 42.6 kB | 42.6 kB | mean | 576 |
| <a id="verify-bytes-first-t17-n25-f8-threshold9-views64"></a>verify-bytes-first | 2.73 MB | 2.73 MB | 2.73 MB | mean | 9 |
| <a id="verify-time-t17-n25-f8-threshold9-views64"></a>verify-time | 385 µs | 384 µs | 387 µs | median | 576 |
| <a id="verify-time-first-t17-n25-f8-threshold9-views64"></a>verify-time-first | 24.6 ms | 24.5 ms | 24.8 ms | median | 9 |

<a id="t25-n37-f12-threshold13-views64"></a>

## t = 25, n = 37, f = 12, threshold = 13, views = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t25-n37-f12-threshold13-views64"></a>bytes-offline | 1.7 kB | 1.7 kB | 1.7 kB | mean | 576 |
| <a id="bytes-online-t25-n37-f12-threshold13-views64"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="check-time-t25-n37-f12-threshold13-views64"></a>check-time | 98.2 µs | 98 µs | 98.3 µs | median | 1984 |
| <a id="ciphertext-bytes-t25-n37-f12-threshold13-views64"></a>ciphertext-bytes | 40.9 kB | 40.9 kB | 40.9 kB | mean | 1 |
| <a id="cpu-party-t25-n37-f12-threshold13-views64"></a>cpu-party | 3.56 ms | 3.55 ms | 3.56 ms | median | 576 |
| <a id="cpu-party-mean-t25-n37-f12-threshold13-views64"></a>cpu-party-mean | 3.43 ms | 3.42 ms | 3.44 ms | median | 576 |
| <a id="cpu-party-mean-offline-t25-n37-f12-threshold13-views64"></a>cpu-party-mean-offline | 715 µs | 702 µs | 723 µs | median | 576 |
| <a id="cpu-party-mean-online-t25-n37-f12-threshold13-views64"></a>cpu-party-mean-online | 2.72 ms | 2.72 ms | 2.72 ms | median | 576 |
| <a id="cpu-party-offline-t25-n37-f12-threshold13-views64"></a>cpu-party-offline | 772 µs | 768 µs | 774 µs | median | 576 |
| <a id="cpu-party-online-t25-n37-f12-threshold13-views64"></a>cpu-party-online | 2.79 ms | 2.79 ms | 2.79 ms | median | 576 |
| <a id="open-time-t25-n37-f12-threshold13-views64"></a>open-time | 9.3 ms | 9.29 ms | 9.31 ms | median | 31 |
| <a id="seal-time-t25-n37-f12-threshold13-views64"></a>seal-time | 2.89 ms | 2.88 ms | 2.9 ms | median | 62 |
| <a id="verify-bytes-t25-n37-f12-threshold13-views64"></a>verify-bytes | 63 kB | 63 kB | 63 kB | mean | 576 |
| <a id="verify-bytes-first-t25-n37-f12-threshold13-views64"></a>verify-bytes-first | 4.03 MB | 4.03 MB | 4.03 MB | mean | 9 |
| <a id="verify-time-t25-n37-f12-threshold13-views64"></a>verify-time | 556 µs | 545 µs | 566 µs | median | 576 |
| <a id="verify-time-first-t25-n37-f12-threshold13-views64"></a>verify-time-first | 35.6 ms | 34.9 ms | 36.2 ms | median | 9 |

<a id="t67-n100-f33-threshold34-views64"></a>

## t = 67, n = 100, f = 33, threshold = 34, views = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t67-n100-f33-threshold34-views64"></a>bytes-offline | 1.7 kB | 1.7 kB | 1.7 kB | mean | 576 |
| <a id="bytes-online-t67-n100-f33-threshold34-views64"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="check-time-t67-n100-f33-threshold34-views64"></a>check-time | 98.2 µs | 98.1 µs | 98.4 µs | median | 1984 |
| <a id="ciphertext-bytes-t67-n100-f33-threshold34-views64"></a>ciphertext-bytes | 109 kB | 109 kB | 109 kB | mean | 1 |
| <a id="cpu-party-t67-n100-f33-threshold34-views64"></a>cpu-party | 9 ms | 8.98 ms | 9.01 ms | median | 576 |
| <a id="cpu-party-mean-t67-n100-f33-threshold34-views64"></a>cpu-party-mean | 8.87 ms | 8.87 ms | 8.88 ms | median | 576 |
| <a id="cpu-party-mean-offline-t67-n100-f33-threshold34-views64"></a>cpu-party-mean-offline | 1.68 ms | 1.67 ms | 1.68 ms | median | 576 |
| <a id="cpu-party-mean-online-t67-n100-f33-threshold34-views64"></a>cpu-party-mean-online | 7.2 ms | 7.19 ms | 7.2 ms | median | 576 |
| <a id="cpu-party-offline-t67-n100-f33-threshold34-views64"></a>cpu-party-offline | 1.74 ms | 1.72 ms | 1.76 ms | median | 576 |
| <a id="cpu-party-online-t67-n100-f33-threshold34-views64"></a>cpu-party-online | 7.27 ms | 7.27 ms | 7.27 ms | median | 576 |
| <a id="open-time-t67-n100-f33-threshold34-views64"></a>open-time | 25 ms | 25 ms | 25 ms | median | 31 |
| <a id="seal-time-t67-n100-f33-threshold34-views64"></a>seal-time | 7.82 ms | 7.82 ms | 7.84 ms | median | 31 |
| <a id="verify-bytes-t67-n100-f33-threshold34-views64"></a>verify-bytes | 170 kB | 170 kB | 170 kB | mean | 576 |
| <a id="verify-bytes-first-t67-n100-f33-threshold34-views64"></a>verify-bytes-first | 10.9 MB | 10.9 MB | 10.9 MB | mean | 9 |
| <a id="verify-time-t67-n100-f33-threshold34-views64"></a>verify-time | 1.52 ms | 1.52 ms | 1.52 ms | median | 576 |
| <a id="verify-time-first-t67-n100-f33-threshold34-views64"></a>verify-time-first | 97.4 ms | 97 ms | 97.4 ms | median | 9 |
