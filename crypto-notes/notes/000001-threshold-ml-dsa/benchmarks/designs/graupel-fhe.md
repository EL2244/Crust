# Measured costs: Graupel's homomorphic engine

The rows cpu-load and wall-load omit hashing and unpacking the table and expanding its uniform halves. See the [page](../../ideas/test-hidden/graupel.md), [specification](../../specs/graupel.md), [graupel-fhe](../../code/graupel/fhe).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh graupel-fhe` | measured, 8 | `997b90b39cb9` |

<a id="threads1-kernel-avx512"></a>

## threads = 1, kernel = avx512

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-block-threads1-kernel-avx512"></a>cpu-block | 26.2 s | 26.2 s | 26.2 s | median | 2 |
| <a id="wall-block-threads1-kernel-avx512"></a>wall-block | 26.2 s | 26.2 s | 26.2 s | median | 2 |

<a id="threads8-kernel-avx512"></a>

## threads = 8, kernel = avx512

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-block-threads8-kernel-avx512"></a>cpu-block | 28.2 s | 28.1 s | 28.2 s | median | 5 |
| <a id="cpu-load-threads8-kernel-avx512"></a>cpu-load | 12.3 s | 12.3 s | 12.3 s | median | 1 |
| <a id="memory-peak-threads8-kernel-avx512"></a>memory-peak | 2.94 GB | 2.94 GB | 2.94 GB | mean | 1 |
| <a id="wall-block-threads8-kernel-avx512"></a>wall-block | 3.94 s | 3.91 s | 3.95 s | median | 5 |
| <a id="wall-load-threads8-kernel-avx512"></a>wall-load | 2.25 s | 2.25 s | 2.25 s | median | 1 |
| <a id="wall-lock-products-threads8-kernel-avx512"></a>wall-lock-products | 5.74 ms | 5.73 ms | 5.75 ms | median | 31 |
| <a id="wall-nonce-shares-threads8-kernel-avx512"></a>wall-nonce-shares | 7.45 ms | 7.43 ms | 7.47 ms | median | 31 |
| <a id="wall-statistic-threads8-kernel-avx512"></a>wall-statistic | 2.55 ms | 2.54 ms | 2.56 ms | median | 31 |
