# Measured costs: The own-key timelock

The rows run under the zero salt, so they include no posting of a seed and no check of its proof. See the [page](../../ideas/seeds/timelocks.md), [specification](../../specs/own-key-timelock.md), [own-key-timelock](../../code/own-key-timelock).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

Costs of this design: *ciphertext-bytes*: a sealed message of 32 bytes; *bytes-offline*: a party's two signed batches, divided by the views; *bytes-online*: the field of one vote; *cpu-party-offline*: making and signing both batches and filling the board from all posts, divided by the views; *cpu-party-online*: the fields of two own votes and t - 1 checks of parties with slots, for one view; *verify-bytes-first*: all posts of the epoch, which a sender reads before its first message; *verify-time-first*: filling the board from them; *verify-bytes*: all posts, divided by the views; *verify-time*: filling the board, divided by the views; *check-time*: the check of one field; *seal-time*: sealing one message on a filled board; *open-time*: opening one message with t fields.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh own-key-timelock` | measured, 4 | `c6b875b69737` |

<a id="t3-n4-f1-threshold3-views64"></a>

## t = 3, n = 4, f = 1, threshold = 3, views = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t3-n4-f1-threshold3-views64"></a>bytes-offline | 1.7 kB | 1.7 kB | 1.7 kB | mean | 576 |
| <a id="bytes-online-t3-n4-f1-threshold3-views64"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="check-time-t3-n4-f1-threshold3-views64"></a>check-time | 98.2 µs | 98.1 µs | 98.4 µs | median | 1984 |
| <a id="ciphertext-bytes-t3-n4-f1-threshold3-views64"></a>ciphertext-bytes | 6.62 kB | 6.62 kB | 6.62 kB | mean | 1 |
| <a id="cpu-party-t3-n4-f1-threshold3-views64"></a>cpu-party | 681 µs | 680 µs | 692 µs | median | 576 |
| <a id="cpu-party-mean-t3-n4-f1-threshold3-views64"></a>cpu-party-mean | 670 µs | 667 µs | 676 µs | median | 576 |
| <a id="cpu-party-mean-offline-t3-n4-f1-threshold3-views64"></a>cpu-party-mean-offline | 230 µs | 227 µs | 236 µs | median | 576 |
| <a id="cpu-party-mean-online-t3-n4-f1-threshold3-views64"></a>cpu-party-mean-online | 440 µs | 440 µs | 440 µs | median | 576 |
| <a id="cpu-party-offline-t3-n4-f1-threshold3-views64"></a>cpu-party-offline | 242 µs | 240 µs | 253 µs | median | 576 |
| <a id="cpu-party-online-t3-n4-f1-threshold3-views64"></a>cpu-party-online | 440 µs | 440 µs | 440 µs | median | 576 |
| <a id="open-time-t3-n4-f1-threshold3-views64"></a>open-time | 1.16 ms | 1.16 ms | 1.17 ms | median | 248 |
| <a id="seal-time-t3-n4-f1-threshold3-views64"></a>seal-time | 437 µs | 436 µs | 438 µs | median | 496 |
| <a id="verify-bytes-t3-n4-f1-threshold3-views64"></a>verify-bytes | 6.81 kB | 6.81 kB | 6.81 kB | mean | 576 |
| <a id="verify-bytes-first-t3-n4-f1-threshold3-views64"></a>verify-bytes-first | 436 kB | 436 kB | 436 kB | mean | 9 |
| <a id="verify-time-t3-n4-f1-threshold3-views64"></a>verify-time | 78 µs | 77.7 µs | 78.2 µs | median | 576 |
| <a id="verify-time-first-t3-n4-f1-threshold3-views64"></a>verify-time-first | 4.99 ms | 4.97 ms | 5 ms | median | 9 |

<a id="t7-n10-f3-threshold7-views64"></a>

## t = 7, n = 10, f = 3, threshold = 7, views = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t7-n10-f3-threshold7-views64"></a>bytes-offline | 1.7 kB | 1.7 kB | 1.7 kB | mean | 576 |
| <a id="bytes-online-t7-n10-f3-threshold7-views64"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="check-time-t7-n10-f3-threshold7-views64"></a>check-time | 98.1 µs | 98 µs | 98.3 µs | median | 1984 |
| <a id="ciphertext-bytes-t7-n10-f3-threshold7-views64"></a>ciphertext-bytes | 16.4 kB | 16.4 kB | 16.4 kB | mean | 1 |
| <a id="cpu-party-t7-n10-f3-threshold7-views64"></a>cpu-party | 1.23 ms | 1.23 ms | 1.25 ms | median | 576 |
| <a id="cpu-party-mean-t7-n10-f3-threshold7-views64"></a>cpu-party-mean | 1.22 ms | 1.21 ms | 1.22 ms | median | 576 |
| <a id="cpu-party-mean-offline-t7-n10-f3-threshold7-views64"></a>cpu-party-mean-offline | 349 µs | 342 µs | 355 µs | median | 576 |
| <a id="cpu-party-mean-online-t7-n10-f3-threshold7-views64"></a>cpu-party-mean-online | 866 µs | 865 µs | 866 µs | median | 576 |
| <a id="cpu-party-offline-t7-n10-f3-threshold7-views64"></a>cpu-party-offline | 368 µs | 366 µs | 384 µs | median | 576 |
| <a id="cpu-party-online-t7-n10-f3-threshold7-views64"></a>cpu-party-online | 866 µs | 866 µs | 867 µs | median | 576 |
| <a id="open-time-t7-n10-f3-threshold7-views64"></a>open-time | 2.9 ms | 2.89 ms | 2.91 ms | median | 62 |
| <a id="seal-time-t7-n10-f3-threshold7-views64"></a>seal-time | 1.12 ms | 1.12 ms | 1.13 ms | median | 248 |
| <a id="verify-bytes-t7-n10-f3-threshold7-views64"></a>verify-bytes | 17 kB | 17 kB | 17 kB | mean | 576 |
| <a id="verify-bytes-first-t7-n10-f3-threshold7-views64"></a>verify-bytes-first | 1.09 MB | 1.09 MB | 1.09 MB | mean | 9 |
| <a id="verify-time-t7-n10-f3-threshold7-views64"></a>verify-time | 190 µs | 190 µs | 191 µs | median | 576 |
| <a id="verify-time-first-t7-n10-f3-threshold7-views64"></a>verify-time-first | 12.2 ms | 12.1 ms | 12.2 ms | median | 9 |

<a id="t17-n25-f8-threshold17-views64"></a>

## t = 17, n = 25, f = 8, threshold = 17, views = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t17-n25-f8-threshold17-views64"></a>bytes-offline | 1.7 kB | 1.7 kB | 1.7 kB | mean | 576 |
| <a id="bytes-online-t17-n25-f8-threshold17-views64"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="check-time-t17-n25-f8-threshold17-views64"></a>check-time | 98.1 µs | 98.1 µs | 98.3 µs | median | 1984 |
| <a id="ciphertext-bytes-t17-n25-f8-threshold17-views64"></a>ciphertext-bytes | 40.9 kB | 40.9 kB | 40.9 kB | mean | 1 |
| <a id="cpu-party-t17-n25-f8-threshold17-views64"></a>cpu-party | 2.62 ms | 2.59 ms | 2.62 ms | median | 576 |
| <a id="cpu-party-mean-t17-n25-f8-threshold17-views64"></a>cpu-party-mean | 2.56 ms | 2.56 ms | 2.56 ms | median | 576 |
| <a id="cpu-party-mean-offline-t17-n25-f8-threshold17-views64"></a>cpu-party-mean-offline | 625 µs | 623 µs | 628 µs | median | 576 |
| <a id="cpu-party-mean-online-t17-n25-f8-threshold17-views64"></a>cpu-party-mean-online | 1.93 ms | 1.93 ms | 1.93 ms | median | 576 |
| <a id="cpu-party-offline-t17-n25-f8-threshold17-views64"></a>cpu-party-offline | 684 µs | 660 µs | 691 µs | median | 576 |
| <a id="cpu-party-online-t17-n25-f8-threshold17-views64"></a>cpu-party-online | 1.93 ms | 1.93 ms | 1.93 ms | median | 576 |
| <a id="open-time-t17-n25-f8-threshold17-views64"></a>open-time | 7.25 ms | 7.23 ms | 7.26 ms | median | 31 |
| <a id="seal-time-t17-n25-f8-threshold17-views64"></a>seal-time | 2.88 ms | 2.87 ms | 2.88 ms | median | 62 |
| <a id="verify-bytes-t17-n25-f8-threshold17-views64"></a>verify-bytes | 42.6 kB | 42.6 kB | 42.6 kB | mean | 576 |
| <a id="verify-bytes-first-t17-n25-f8-threshold17-views64"></a>verify-bytes-first | 2.73 MB | 2.73 MB | 2.73 MB | mean | 9 |
| <a id="verify-time-t17-n25-f8-threshold17-views64"></a>verify-time | 472 µs | 469 µs | 473 µs | median | 576 |
| <a id="verify-time-first-t17-n25-f8-threshold17-views64"></a>verify-time-first | 30.2 ms | 30 ms | 30.3 ms | median | 9 |

<a id="t25-n37-f12-threshold25-views64"></a>

## t = 25, n = 37, f = 12, threshold = 25, views = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t25-n37-f12-threshold25-views64"></a>bytes-offline | 1.7 kB | 1.7 kB | 1.7 kB | mean | 576 |
| <a id="bytes-online-t25-n37-f12-threshold25-views64"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="check-time-t25-n37-f12-threshold25-views64"></a>check-time | 98.1 µs | 98 µs | 98.2 µs | median | 1984 |
| <a id="ciphertext-bytes-t25-n37-f12-threshold25-views64"></a>ciphertext-bytes | 60.5 kB | 60.5 kB | 60.5 kB | mean | 1 |
| <a id="cpu-party-t25-n37-f12-threshold25-views64"></a>cpu-party | 3.69 ms | 3.68 ms | 3.7 ms | median | 576 |
| <a id="cpu-party-mean-t25-n37-f12-threshold25-views64"></a>cpu-party-mean | 3.64 ms | 3.61 ms | 3.65 ms | median | 576 |
| <a id="cpu-party-mean-offline-t25-n37-f12-threshold25-views64"></a>cpu-party-mean-offline | 854 µs | 830 µs | 863 µs | median | 576 |
| <a id="cpu-party-mean-online-t25-n37-f12-threshold25-views64"></a>cpu-party-mean-online | 2.79 ms | 2.79 ms | 2.79 ms | median | 576 |
| <a id="cpu-party-offline-t25-n37-f12-threshold25-views64"></a>cpu-party-offline | 906 µs | 889 µs | 908 µs | median | 576 |
| <a id="cpu-party-online-t25-n37-f12-threshold25-views64"></a>cpu-party-online | 2.79 ms | 2.79 ms | 2.79 ms | median | 576 |
| <a id="open-time-t25-n37-f12-threshold25-views64"></a>open-time | 10.7 ms | 10.7 ms | 10.7 ms | median | 31 |
| <a id="seal-time-t25-n37-f12-threshold25-views64"></a>seal-time | 4.3 ms | 4.29 ms | 4.3 ms | median | 62 |
| <a id="verify-bytes-t25-n37-f12-threshold25-views64"></a>verify-bytes | 63 kB | 63 kB | 63 kB | mean | 576 |
| <a id="verify-bytes-first-t25-n37-f12-threshold25-views64"></a>verify-bytes-first | 4.03 MB | 4.03 MB | 4.03 MB | mean | 9 |
| <a id="verify-time-t25-n37-f12-threshold25-views64"></a>verify-time | 698 µs | 676 µs | 704 µs | median | 576 |
| <a id="verify-time-first-t25-n37-f12-threshold25-views64"></a>verify-time-first | 44.6 ms | 43.2 ms | 45 ms | median | 9 |

<a id="t67-n100-f33-threshold67-views64"></a>

## t = 67, n = 100, f = 33, threshold = 67, views = 64

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="bytes-offline-t67-n100-f33-threshold67-views64"></a>bytes-offline | 1.7 kB | 1.7 kB | 1.7 kB | mean | 576 |
| <a id="bytes-online-t67-n100-f33-threshold67-views64"></a>bytes-online | 32 B | 32 B | 32 B | mean | 1 |
| <a id="check-time-t67-n100-f33-threshold67-views64"></a>check-time | 98.4 µs | 98.4 µs | 98.7 µs | median | 1984 |
| <a id="ciphertext-bytes-t67-n100-f33-threshold67-views64"></a>ciphertext-bytes | 163 kB | 163 kB | 163 kB | mean | 1 |
| <a id="cpu-party-t67-n100-f33-threshold67-views64"></a>cpu-party | 9.38 ms | 9.37 ms | 9.39 ms | median | 576 |
| <a id="cpu-party-mean-t67-n100-f33-threshold67-views64"></a>cpu-party-mean | 9.32 ms | 9.3 ms | 9.32 ms | median | 576 |
| <a id="cpu-party-mean-offline-t67-n100-f33-threshold67-views64"></a>cpu-party-mean-offline | 2.05 ms | 2.03 ms | 2.05 ms | median | 576 |
| <a id="cpu-party-mean-online-t67-n100-f33-threshold67-views64"></a>cpu-party-mean-online | 7.27 ms | 7.27 ms | 7.27 ms | median | 576 |
| <a id="cpu-party-offline-t67-n100-f33-threshold67-views64"></a>cpu-party-offline | 2.11 ms | 2.1 ms | 2.12 ms | median | 576 |
| <a id="cpu-party-online-t67-n100-f33-threshold67-views64"></a>cpu-party-online | 7.27 ms | 7.27 ms | 7.27 ms | median | 576 |
| <a id="open-time-t67-n100-f33-threshold67-views64"></a>open-time | 29 ms | 29 ms | 29 ms | median | 31 |
| <a id="seal-time-t67-n100-f33-threshold67-views64"></a>seal-time | 11.8 ms | 11.8 ms | 11.8 ms | median | 31 |
| <a id="verify-bytes-t67-n100-f33-threshold67-views64"></a>verify-bytes | 170 kB | 170 kB | 170 kB | mean | 576 |
| <a id="verify-bytes-first-t67-n100-f33-threshold67-views64"></a>verify-bytes-first | 10.9 MB | 10.9 MB | 10.9 MB | mean | 9 |
| <a id="verify-time-t67-n100-f33-threshold67-views64"></a>verify-time | 1.89 ms | 1.88 ms | 1.9 ms | median | 576 |
| <a id="verify-time-first-t67-n100-f33-threshold67-views64"></a>verify-time-first | 121 ms | 120 ms | 121 ms | median | 9 |
