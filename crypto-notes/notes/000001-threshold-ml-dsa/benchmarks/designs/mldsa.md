# Measured costs: ML-DSA, one signer

See the [page](../../ideas/ground/mldsa.md), [specification](../../specs/mldsa-interface.md), [chain-sim](../../commonware/sim), [mldsa](../../code/common/mldsa), [yardsticks](../../code/yardsticks).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. Rows of whole validators follow [the rules of chain-sim](../../commonware/sim/README.md) instead.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh chain-sim group=costs` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |
| <a id="run-2"></a>2 | `taskset -c 0-3 bash code/bench.sh mldsa` | measured, 4 | `1d08961f02cd` |  |
| <a id="run-3"></a>3 | `taskset -c 0-3 bash code/bench.sh yardsticks 10923-of-16128` | measured, 4 | `3d415c4da0ff` |  |

<a id="library-ml-dsa-share0-group-costs"></a>

## library = ml-dsa, share = 0, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share0-group-costs"></a>cost-sign | 276 µs | 276 µs | 276 µs | median | 1 |

<a id="library-ml-dsa-share10-group-costs"></a>

## library = ml-dsa, share = 10, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share10-group-costs"></a>cost-sign | 1.06 ms | 1.06 ms | 1.06 ms | median | 1 |

<a id="library-ml-dsa-share11-group-costs"></a>

## library = ml-dsa, share = 11, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share11-group-costs"></a>cost-sign | 1.24 ms | 1.24 ms | 1.24 ms | median | 1 |

<a id="library-ml-dsa-share12-group-costs"></a>

## library = ml-dsa, share = 12, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share12-group-costs"></a>cost-sign | 1.47 ms | 1.47 ms | 1.47 ms | median | 1 |

<a id="library-ml-dsa-share13-group-costs"></a>

## library = ml-dsa, share = 13, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share13-group-costs"></a>cost-sign | 1.81 ms | 1.81 ms | 1.81 ms | median | 1 |

<a id="library-ml-dsa-share14-group-costs"></a>

## library = ml-dsa, share = 14, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share14-group-costs"></a>cost-sign | 2.25 ms | 2.25 ms | 2.25 ms | median | 1 |

<a id="library-ml-dsa-share15-group-costs"></a>

## library = ml-dsa, share = 15, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share15-group-costs"></a>cost-sign | 3.35 ms | 3.35 ms | 3.35 ms | median | 1 |

<a id="library-ml-dsa-share1-group-costs"></a>

## library = ml-dsa, share = 1, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share1-group-costs"></a>cost-sign | 277 µs | 277 µs | 277 µs | median | 1 |

<a id="library-ml-dsa-share2-group-costs"></a>

## library = ml-dsa, share = 2, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share2-group-costs"></a>cost-sign | 288 µs | 288 µs | 288 µs | median | 1 |

<a id="library-ml-dsa-share3-group-costs"></a>

## library = ml-dsa, share = 3, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share3-group-costs"></a>cost-sign | 440 µs | 440 µs | 440 µs | median | 1 |

<a id="library-ml-dsa-share4-group-costs"></a>

## library = ml-dsa, share = 4, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share4-group-costs"></a>cost-sign | 462 µs | 462 µs | 462 µs | median | 1 |

<a id="library-ml-dsa-share5-group-costs"></a>

## library = ml-dsa, share = 5, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share5-group-costs"></a>cost-sign | 540 µs | 540 µs | 540 µs | median | 1 |

<a id="library-ml-dsa-share6-group-costs"></a>

## library = ml-dsa, share = 6, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share6-group-costs"></a>cost-sign | 643 µs | 643 µs | 643 µs | median | 1 |

<a id="library-ml-dsa-share7-group-costs"></a>

## library = ml-dsa, share = 7, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share7-group-costs"></a>cost-sign | 705 µs | 705 µs | 705 µs | median | 1 |

<a id="library-ml-dsa-share8-group-costs"></a>

## library = ml-dsa, share = 8, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share8-group-costs"></a>cost-sign | 825 µs | 825 µs | 825 µs | median | 1 |

<a id="library-ml-dsa-share9-group-costs"></a>

## library = ml-dsa, share = 9, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-ml-dsa-share9-group-costs"></a>cost-sign | 918 µs | 918 µs | 918 µs | median | 1 |

<a id="library-ml-dsa-group-costs"></a>

## library = ml-dsa, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-verify-library-ml-dsa-group-costs"></a>cost-verify | 110 µs | 110 µs | 110 µs | median | 1 |

<a id="library-plain-share0-group-costs"></a>

## library = plain, share = 0, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share0-group-costs"></a>cost-sign | 72.8 µs | 72.8 µs | 72.8 µs | median | 1 |

<a id="library-plain-share10-group-costs"></a>

## library = plain, share = 10, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share10-group-costs"></a>cost-sign | 283 µs | 283 µs | 283 µs | median | 1 |

<a id="library-plain-share11-group-costs"></a>

## library = plain, share = 11, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share11-group-costs"></a>cost-sign | 333 µs | 333 µs | 333 µs | median | 1 |

<a id="library-plain-share12-group-costs"></a>

## library = plain, share = 12, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share12-group-costs"></a>cost-sign | 395 µs | 395 µs | 395 µs | median | 1 |

<a id="library-plain-share13-group-costs"></a>

## library = plain, share = 13, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share13-group-costs"></a>cost-sign | 487 µs | 487 µs | 487 µs | median | 1 |

<a id="library-plain-share14-group-costs"></a>

## library = plain, share = 14, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share14-group-costs"></a>cost-sign | 603 µs | 603 µs | 603 µs | median | 1 |

<a id="library-plain-share15-group-costs"></a>

## library = plain, share = 15, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share15-group-costs"></a>cost-sign | 899 µs | 899 µs | 899 µs | median | 1 |

<a id="library-plain-share1-group-costs"></a>

## library = plain, share = 1, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share1-group-costs"></a>cost-sign | 73.5 µs | 73.5 µs | 73.5 µs | median | 1 |

<a id="library-plain-share2-group-costs"></a>

## library = plain, share = 2, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share2-group-costs"></a>cost-sign | 77.5 µs | 77.5 µs | 77.5 µs | median | 1 |

<a id="library-plain-share3-group-costs"></a>

## library = plain, share = 3, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share3-group-costs"></a>cost-sign | 118 µs | 118 µs | 118 µs | median | 1 |

<a id="library-plain-share4-group-costs"></a>

## library = plain, share = 4, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share4-group-costs"></a>cost-sign | 122 µs | 122 µs | 122 µs | median | 1 |

<a id="library-plain-share5-group-costs"></a>

## library = plain, share = 5, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share5-group-costs"></a>cost-sign | 147 µs | 147 µs | 147 µs | median | 1 |

<a id="library-plain-share6-group-costs"></a>

## library = plain, share = 6, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share6-group-costs"></a>cost-sign | 170 µs | 170 µs | 170 µs | median | 1 |

<a id="library-plain-share7-group-costs"></a>

## library = plain, share = 7, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share7-group-costs"></a>cost-sign | 190 µs | 190 µs | 190 µs | median | 1 |

<a id="library-plain-share8-group-costs"></a>

## library = plain, share = 8, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share8-group-costs"></a>cost-sign | 218 µs | 218 µs | 218 µs | median | 1 |

<a id="library-plain-share9-group-costs"></a>

## library = plain, share = 9, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-sign-library-plain-share9-group-costs"></a>cost-sign | 249 µs | 249 µs | 249 µs | median | 1 |

<a id="library-plain-group-costs"></a>

## library = plain, group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-verify-library-plain-group-costs"></a>cost-verify | 29.8 µs | 29.8 µs | 29.8 µs | median | 1 |

<a id="library-mldsa-part-expand-a-65"></a>

## library = mldsa, part = expand-a-65

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="part-time-library-mldsa-part-expand-a-65"></a>part-time | 52.9 µs | 52.9 µs | 53 µs | median | 3968 |

<a id="library-mldsa-part-intt"></a>

## library = mldsa, part = intt

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="part-time-library-mldsa-part-intt"></a>part-time | 1.05 µs | 1.04 µs | 1.05 µs | median | 253952 |

<a id="library-mldsa-part-keccak-f"></a>

## library = mldsa, part = keccak-f

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="part-time-library-mldsa-part-keccak-f"></a>part-time | 0.256 µs | 0.255 µs | 0.256 µs | median | 1015808 |

<a id="library-mldsa-part-ntt"></a>

## library = mldsa, part = ntt

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="part-time-library-mldsa-part-ntt"></a>part-time | 0.911 µs | 0.91 µs | 0.912 µs | median | 253952 |

<a id="library-mldsa-part-shake256-64kib"></a>

## library = mldsa, part = shake256-64KiB

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="part-time-library-mldsa-part-shake256-64kib"></a>part-time | 136 µs | 136 µs | 136 µs | median | 1984 |

<a id="t1-n1-f0-set44-library-mldsa-key-expanded"></a>

## t = 1, n = 1, f = 0, set = 44, library = mldsa, key = expanded

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="assemble-time-t1-n1-f0-set44-library-mldsa-key-expanded"></a>assemble-time | 17.3 µs | 17.3 µs | 17.4 µs | median | 15872 |
| <a id="verify-time-t1-n1-f0-set44-library-mldsa-key-expanded"></a>verify-time | 21.3 µs | 21.3 µs | 21.3 µs | median | 7936 |

<a id="t1-n1-f0-set65-library-mldsa-key-expanded"></a>

## t = 1, n = 1, f = 0, set = 65, library = mldsa, key = expanded

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="assemble-time-t1-n1-f0-set65-library-mldsa-key-expanded"></a>assemble-time | 24.1 µs | 24.1 µs | 24.2 µs | median | 7936 |
| <a id="verify-time-t1-n1-f0-set65-library-mldsa-key-expanded"></a>verify-time | 27.9 µs | 27.9 µs | 28 µs | median | 7936 |

<a id="t1-n1-f0-set87-library-mldsa-key-expanded"></a>

## t = 1, n = 1, f = 0, set = 87, library = mldsa, key = expanded

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="assemble-time-t1-n1-f0-set87-library-mldsa-key-expanded"></a>assemble-time | 33.1 µs | 33.1 µs | 33.2 µs | median | 7936 |
| <a id="verify-time-t1-n1-f0-set87-library-mldsa-key-expanded"></a>verify-time | 37.8 µs | 37.7 µs | 37.8 µs | median | 7936 |

<a id="t1-n1-f0-library-aws-lc-mode-hedged"></a>

## t = 1, n = 1, f = 0, library = aws-lc, mode = hedged

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-party-t1-n1-f0-library-aws-lc-mode-hedged"></a>cpu-party | 178 µs | 170 µs | 182 µs | median | 7936 |
| <a id="verify-bytes-t1-n1-f0-library-aws-lc-mode-hedged"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t1-n1-f0-library-aws-lc-mode-hedged"></a>verify-bytes-first | 5.26 kB | 5.26 kB | 5.26 kB | mean | 1 |
| <a id="verify-time-t1-n1-f0-library-aws-lc-mode-hedged"></a>verify-time | 51.5 µs | 51.4 µs | 51.6 µs | median | 3968 |

<a id="t1-n1-f0-set44-library-aws-lc-rs"></a>

## t = 1, n = 1, f = 0, set = 44, library = aws-lc-rs

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t1-n1-f0-set44-library-aws-lc-rs"></a>verify-time | 31.2 µs | 31.2 µs | 31.4 µs | median | 7936 |

<a id="t1-n1-f0-set65-library-aws-lc-rs"></a>

## t = 1, n = 1, f = 0, set = 65, library = aws-lc-rs

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t1-n1-f0-set65-library-aws-lc-rs"></a>verify-time | 50.7 µs | 50.6 µs | 50.8 µs | median | 3968 |

<a id="t1-n1-f0-set87-library-aws-lc-rs"></a>

## t = 1, n = 1, f = 0, set = 87, library = aws-lc-rs

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t1-n1-f0-set87-library-aws-lc-rs"></a>verify-time | 78.6 µs | 78.6 µs | 78.8 µs | median | 1984 |

<a id="t1-n1-f0-library-fips204-mode-deterministic"></a>

## t = 1, n = 1, f = 0, library = fips204, mode = deterministic

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-party-t1-n1-f0-library-fips204-mode-deterministic"></a>cpu-party | 473 µs | 465 µs | 490 µs | median | 7936 |
| <a id="verify-bytes-t1-n1-f0-library-fips204-mode-deterministic"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t1-n1-f0-library-fips204-mode-deterministic"></a>verify-bytes-first | 5.26 kB | 5.26 kB | 5.26 kB | mean | 1 |
| <a id="verify-time-t1-n1-f0-library-fips204-mode-deterministic"></a>verify-time | 121 µs | 120 µs | 121 µs | median | 1984 |

<a id="t1-n1-f0-set44-library-fips204"></a>

## t = 1, n = 1, f = 0, set = 44, library = fips204

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t1-n1-f0-set44-library-fips204"></a>verify-time | 73.3 µs | 73 µs | 73.4 µs | median | 3968 |

<a id="t1-n1-f0-set65-library-fips204"></a>

## t = 1, n = 1, f = 0, set = 65, library = fips204

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-keygen-t1-n1-f0-set65-library-fips204"></a>cpu-keygen | 150 µs | 149 µs | 150 µs | median | 1984 |
| <a id="cpu-party-t1-n1-f0-set65-library-fips204"></a>cpu-party | 472 µs | 461 µs | 483 µs | median | 7936 |
| <a id="verify-time-t1-n1-f0-set65-library-fips204"></a>verify-time | 120 µs | 120 µs | 120 µs | median | 1984 |

<a id="t1-n1-f0-set87-library-fips204"></a>

## t = 1, n = 1, f = 0, set = 87, library = fips204

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t1-n1-f0-set87-library-fips204"></a>verify-time | 200 µs | 200 µs | 200 µs | median | 992 |

<a id="t1-n1-f0-library-ml-dsa-mode-deterministic"></a>

## t = 1, n = 1, f = 0, library = ml-dsa, mode = deterministic

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-party-t1-n1-f0-library-ml-dsa-mode-deterministic"></a>cpu-party | 993 µs | 973 µs | 1.03 ms | median | 7936 |
| <a id="verify-bytes-t1-n1-f0-library-ml-dsa-mode-deterministic"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t1-n1-f0-library-ml-dsa-mode-deterministic"></a>verify-bytes-first | 5.26 kB | 5.26 kB | 5.26 kB | mean | 1 |
| <a id="verify-time-t1-n1-f0-library-ml-dsa-mode-deterministic"></a>verify-time | 200 µs | 200 µs | 200 µs | median | 992 |

<a id="t1-n1-f0-set44-library-ml-dsa"></a>

## t = 1, n = 1, f = 0, set = 44, library = ml-dsa

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t1-n1-f0-set44-library-ml-dsa"></a>verify-time | 131 µs | 131 µs | 131 µs | median | 1984 |

<a id="t1-n1-f0-set65-library-ml-dsa"></a>

## t = 1, n = 1, f = 0, set = 65, library = ml-dsa

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-party-t1-n1-f0-set65-library-ml-dsa"></a>cpu-party | 1.02 ms | 993 µs | 1.05 ms | median | 7936 |
| <a id="verify-time-t1-n1-f0-set65-library-ml-dsa"></a>verify-time | 203 µs | 203 µs | 204 µs | median | 992 |

<a id="t1-n1-f0-set87-library-ml-dsa"></a>

## t = 1, n = 1, f = 0, set = 87, library = ml-dsa

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-time-t1-n1-f0-set87-library-ml-dsa"></a>verify-time | 321 µs | 321 µs | 321 µs | median | 496 |

<a id="t1-n1-f0-library-mldsa-mode-deterministic"></a>

## t = 1, n = 1, f = 0, library = mldsa, mode = deterministic

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-party-t1-n1-f0-library-mldsa-mode-deterministic"></a>cpu-party | 269 µs | 263 µs | 281 µs | median | 7936 |
| <a id="verify-bytes-t1-n1-f0-library-mldsa-mode-deterministic"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-bytes-first-t1-n1-f0-library-mldsa-mode-deterministic"></a>verify-bytes-first | 5.26 kB | 5.26 kB | 5.26 kB | mean | 1 |
| <a id="verify-time-t1-n1-f0-library-mldsa-mode-deterministic"></a>verify-time | 100 µs | 100 µs | 101 µs | median | 1984 |

<a id="t1-n1-f0-set44-library-mldsa"></a>

## t = 1, n = 1, f = 0, set = 44, library = mldsa

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-keygen-t1-n1-f0-set44-library-mldsa"></a>cpu-keygen | 91.7 µs | 91.5 µs | 91.7 µs | median | 1984 |
| <a id="cpu-party-t1-n1-f0-set44-library-mldsa"></a>cpu-party | 173 µs | 167 µs | 177 µs | median | 7936 |
| <a id="verify-time-t1-n1-f0-set44-library-mldsa"></a>verify-time | 66 µs | 65.9 µs | 66 µs | median | 3968 |

<a id="t1-n1-f0-set65-library-mldsa"></a>

## t = 1, n = 1, f = 0, set = 65, library = mldsa

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-keygen-t1-n1-f0-set65-library-mldsa"></a>cpu-keygen | 136 µs | 136 µs | 136 µs | median | 1984 |
| <a id="cpu-party-t1-n1-f0-set65-library-mldsa"></a>cpu-party | 269 µs | 262 µs | 277 µs | median | 7936 |
| <a id="verify-time-t1-n1-f0-set65-library-mldsa"></a>verify-time | 99.8 µs | 99.8 µs | 100 µs | median | 1984 |

<a id="t1-n1-f0-set87-library-mldsa"></a>

## t = 1, n = 1, f = 0, set = 87, library = mldsa

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-keygen-t1-n1-f0-set87-library-mldsa"></a>cpu-keygen | 208 µs | 207 µs | 208 µs | median | 992 |
| <a id="cpu-party-t1-n1-f0-set87-library-mldsa"></a>cpu-party | 285 µs | 276 µs | 292 µs | median | 7936 |
| <a id="verify-time-t1-n1-f0-set87-library-mldsa"></a>verify-time | 157 µs | 156 µs | 157 µs | median | 992 |
