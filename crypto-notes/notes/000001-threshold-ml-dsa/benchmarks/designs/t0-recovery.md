# Measured costs: recovering t0 from signatures

Keys, messages and signing coins are derived from fixed seeds. The search calls the system's exp and ln, whose last bits could change its count on another machine. See the [page](../../proofs/low-bits.md), [t0-recovery](../../code/experiments/t0-recovery).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh t0-recovery` | measured, 4 | `c1a96f462d35` |

<a id="solver-program"></a>

## solver = program

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-solver-program"></a>cpu | 65.2 s | 65.2 s | 67 s | median | 4 |
| <a id="signatures-solver-program"></a>signatures | 589,824 | 573,440 | 638,976 | mean | 4 |

<a id="solver-projection"></a>

## solver = projection

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-solver-projection"></a>cpu | 17.3 s | 16.3 s | 18.3 s | median | 4 |
| <a id="signatures-solver-projection"></a>signatures | 835,584 | 737,280 | 933,888 | mean | 4 |

<a id="all"></a>

## One setting

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="open-time"></a>open-time | 30.7 µs | 30.7 µs | 30.8 µs | median | 7936 |
