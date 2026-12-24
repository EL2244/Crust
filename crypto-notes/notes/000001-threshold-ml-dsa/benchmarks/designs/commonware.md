# Measured costs: unit costs of the simulated chain

See the [page](../../ideas/chain/commonware.md), [chain-sim](../../commonware/sim).

[The rules of counting](../README.md) hold for all rows, which show raw values. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. Rows of whole validators follow [the rules of chain-sim](../../commonware/sim/README.md) instead.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source | Digest of stored files that it can read |
| - | -: | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-3 bash code/bench.sh chain-sim group=costs` | measured, 4 | `5d855cc5cc90` (changed since) | `2f4a7aac14e8` |

<a id="group-costs"></a>

## group = costs

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cost-decode-group-costs"></a>cost-decode | 30 µs | 30 µs | 30 µs | median | 1 |
| <a id="cost-open-group-costs"></a>cost-open | 522 µs | 522 µs | 522 µs | median | 1 |
| <a id="cost-poll-group-costs"></a>cost-poll | 6.47 µs | 6.47 µs | 6.47 µs | median | 1 |
| <a id="cost-relay-group-costs"></a>cost-relay | 651 µs | 651 µs | 651 µs | median | 1 |
| <a id="cost-seal-group-costs"></a>cost-seal | 528 µs | 528 µs | 528 µs | median | 1 |
| <a id="cost-store-group-costs"></a>cost-store | 76 µs | 76 µs | 76 µs | median | 1 |
