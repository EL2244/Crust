# Measured costs: A stateless signer

Keys are dealt, except for the rows with keys = generated. See the [page](../../ideas/test-opened/stateless.md), [specification](../../specs/nunatak-stateless.md), [nunatak-stateless](../../code/nunatak-stateless).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-7 bash code/bench.sh nunatak-stateless` | measured, 8 | `b4e315a2d4c2` |

<a id="t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>

## t = 3, n = 4, f = 1, nonces = 4, spare = 0, attempts = 12, plan = two-exchanges

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>accept | 0.151 | 0.12 | 0.183 | mean | 1060 |
| <a id="bytes-first-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>bytes-first | 552 kB | 552 kB | 552 kB | mean | 4 |
| <a id="bytes-later-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>bytes-later | 595 kB | 565 kB | 625 kB | mean | 160 |
| <a id="bytes-online-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>bytes-online | 595 kB | 565 kB | 625 kB | mean | 160 |
| <a id="coordinator-bytes-later-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>coordinator-bytes-later | 1.29 MB | 1.22 MB | 1.35 MB | mean | 160 |
| <a id="coordinator-bytes-online-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>coordinator-bytes-online | 1.29 MB | 1.22 MB | 1.35 MB | mean | 160 |
| <a id="cpu-coordinator-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>cpu-coordinator | 9.23 ms | 8.86 ms | 9.57 ms | median | 160 |
| <a id="cpu-coordinator-online-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>cpu-coordinator-online | 9.23 ms | 8.86 ms | 9.57 ms | median | 160 |
| <a id="cpu-party-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>cpu-party | 1.05 s | 1 s | 1.09 s | median | 160 |
| <a id="cpu-party-mean-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>cpu-party-mean | 906 ms | 866 ms | 947 ms | median | 160 |
| <a id="cpu-party-mean-online-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>cpu-party-mean-online | 906 ms | 866 ms | 947 ms | median | 160 |
| <a id="cpu-party-online-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>cpu-party-online | 1.05 s | 1 s | 1.09 s | median | 160 |
| <a id="in-bytes-later-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>in-bytes-later | 830 kB | 788 kB | 871 kB | mean | 160 |
| <a id="in-bytes-online-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>in-bytes-online | 830 kB | 788 kB | 871 kB | mean | 160 |
| <a id="rounds-online-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>rounds-online | 20.5 | 19.3 | 21.6 | mean | 160 |
| <a id="rounds-online-p90-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>rounds-online-p90 | 19 | 19 | 41 | p90 | 160 |
| <a id="store-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>store | 259 kB | 259 kB | 259 kB | mean | 4 |
| <a id="wall-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>wall | 1.14 s | 1.09 s | 1.2 s | median | 160 |
| <a id="wall-first-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>wall-first | 1.07 s | 1.07 s | 1.07 s | median | 4 |
| <a id="wall-online-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>wall-online | 1.14 s | 1.09 s | 1.2 s | median | 160 |
| <a id="wall-online-p90-t3-n4-f1-nonces4-spare0-attempts12-plan-two-exchanges"></a>wall-online-p90 | 1.08 s | 1.07 s | 2.5 s | p90 | 160 |

<a id="t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>

## t = 3, n = 4, f = 1, nonces = 1, spare = 0, attempts = 2, plan = two-exchanges, keys = generated

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>accept | 0.136 | 0.129 | 0.145 | mean | 1178 |
| <a id="bytes-first-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>bytes-first | 142 kB | 92.3 kB | 172 kB | mean | 4 |
| <a id="bytes-keygen-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>bytes-keygen | 306 kB | 306 kB | 306 kB | mean | 4 |
| <a id="bytes-later-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>bytes-later | 133 kB | 127 kB | 137 kB | mean | 160 |
| <a id="bytes-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>bytes-online | 133 kB | 127 kB | 137 kB | mean | 160 |
| <a id="coordinator-bytes-keygen-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>coordinator-bytes-keygen | 1.55 MB | 1.55 MB | 1.55 MB | mean | 4 |
| <a id="coordinator-bytes-later-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>coordinator-bytes-later | 355 kB | 339 kB | 366 kB | mean | 160 |
| <a id="coordinator-bytes-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>coordinator-bytes-online | 355 kB | 339 kB | 366 kB | mean | 160 |
| <a id="cpu-coordinator-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>cpu-coordinator | 3.73 ms | 3.65 ms | 3.77 ms | median | 160 |
| <a id="cpu-coordinator-keygen-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>cpu-coordinator-keygen | 19.7 ms | 19.4 ms | 20.1 ms | median | 4 |
| <a id="cpu-coordinator-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>cpu-coordinator-online | 3.73 ms | 3.65 ms | 3.77 ms | median | 160 |
| <a id="cpu-party-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>cpu-party | 228 ms | 223 ms | 230 ms | median | 160 |
| <a id="cpu-party-keygen-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>cpu-party-keygen | 68.1 ms | 67.2 ms | 68.8 ms | median | 4 |
| <a id="cpu-party-mean-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>cpu-party-mean | 212 ms | 208 ms | 215 ms | median | 160 |
| <a id="cpu-party-mean-keygen-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>cpu-party-mean-keygen | 67 ms | 66.8 ms | 67.1 ms | median | 4 |
| <a id="cpu-party-mean-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>cpu-party-mean-online | 212 ms | 208 ms | 215 ms | median | 160 |
| <a id="cpu-party-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>cpu-party-online | 228 ms | 223 ms | 230 ms | median | 160 |
| <a id="in-bytes-keygen-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>in-bytes-keygen | 387 kB | 387 kB | 387 kB | mean | 4 |
| <a id="in-bytes-later-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>in-bytes-later | 217 kB | 207 kB | 224 kB | mean | 160 |
| <a id="in-bytes-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>in-bytes-online | 217 kB | 207 kB | 224 kB | mean | 160 |
| <a id="rounds-keygen-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>rounds-keygen | 10 | 10 | 10 | mean | 4 |
| <a id="rounds-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>rounds-online | 59.8 | 57.2 | 61.8 | mean | 160 |
| <a id="rounds-online-p90-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>rounds-online-p90 | 116 | 45 | 219 | p90 | 160 |
| <a id="store-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>store | 597 kB | 597 kB | 597 kB | mean | 4 |
| <a id="wall-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>wall | 256 ms | 251 ms | 259 ms | median | 160 |
| <a id="wall-first-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>wall-first | 288 ms | 234 ms | 325 ms | median | 4 |
| <a id="wall-keygen-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>wall-keygen | 89.8 ms | 88.9 ms | 90.2 ms | median | 4 |
| <a id="wall-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>wall-online | 256 ms | 251 ms | 259 ms | median | 160 |
| <a id="wall-online-p90-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges-keys-generated"></a>wall-online-p90 | 502 ms | 189 ms | 955 ms | p90 | 160 |

<a id="t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>

## t = 3, n = 4, f = 1, nonces = 1, spare = 0, attempts = 2, plan = serial

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>accept | 0.151 | 0.12 | 0.183 | mean | 1060 |
| <a id="bytes-first-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>bytes-first | 53.6 kB | 35.7 kB | 83.2 kB | mean | 4 |
| <a id="bytes-later-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>bytes-later | 108 kB | 88.9 kB | 133 kB | mean | 160 |
| <a id="bytes-online-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>bytes-online | 108 kB | 88.9 kB | 133 kB | mean | 160 |
| <a id="coordinator-bytes-later-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>coordinator-bytes-later | 311 kB | 258 kB | 382 kB | mean | 160 |
| <a id="coordinator-bytes-online-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>coordinator-bytes-online | 311 kB | 258 kB | 382 kB | mean | 160 |
| <a id="cpu-coordinator-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>cpu-coordinator | 3.24 ms | 2.81 ms | 3.76 ms | median | 160 |
| <a id="cpu-coordinator-online-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>cpu-coordinator-online | 3.24 ms | 2.81 ms | 3.76 ms | median | 160 |
| <a id="cpu-party-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>cpu-party | 180 ms | 155 ms | 211 ms | median | 160 |
| <a id="cpu-party-mean-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>cpu-party-mean | 169 ms | 146 ms | 198 ms | median | 160 |
| <a id="cpu-party-mean-online-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>cpu-party-mean-online | 169 ms | 146 ms | 198 ms | median | 160 |
| <a id="cpu-party-online-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>cpu-party-online | 180 ms | 155 ms | 211 ms | median | 160 |
| <a id="in-bytes-later-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>in-bytes-later | 184 kB | 152 kB | 227 kB | mean | 160 |
| <a id="in-bytes-online-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>in-bytes-online | 184 kB | 152 kB | 227 kB | mean | 160 |
| <a id="rounds-online-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>rounds-online | 66.1 | 54.8 | 80.9 | mean | 160 |
| <a id="rounds-online-p90-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>rounds-online-p90 | 126 | 50 | 291 | p90 | 160 |
| <a id="store-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>store | 259 kB | 259 kB | 259 kB | mean | 4 |
| <a id="wall-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>wall | 204 ms | 176 ms | 238 ms | median | 160 |
| <a id="wall-first-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>wall-first | 93.2 ms | 70.5 ms | 127 ms | median | 4 |
| <a id="wall-online-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>wall-online | 204 ms | 176 ms | 238 ms | median | 160 |
| <a id="wall-online-p90-t3-n4-f1-nonces1-spare0-attempts2-plan-serial"></a>wall-online-p90 | 414 ms | 162 ms | 963 ms | p90 | 160 |

<a id="t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>

## t = 3, n = 4, f = 1, nonces = 1, spare = 0, attempts = 2, plan = two-exchanges

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>accept | 0.151 | 0.12 | 0.183 | mean | 1060 |
| <a id="bytes-first-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>bytes-first | 57.9 kB | 38.4 kB | 90.2 kB | mean | 4 |
| <a id="bytes-later-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>bytes-later | 117 kB | 96.2 kB | 144 kB | mean | 160 |
| <a id="bytes-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>bytes-online | 117 kB | 96.2 kB | 144 kB | mean | 160 |
| <a id="coordinator-bytes-later-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>coordinator-bytes-later | 311 kB | 257 kB | 382 kB | mean | 160 |
| <a id="coordinator-bytes-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>coordinator-bytes-online | 311 kB | 257 kB | 382 kB | mean | 160 |
| <a id="cpu-coordinator-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>cpu-coordinator | 3.12 ms | 2.7 ms | 3.61 ms | median | 160 |
| <a id="cpu-coordinator-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>cpu-coordinator-online | 3.12 ms | 2.7 ms | 3.61 ms | median | 160 |
| <a id="cpu-party-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>cpu-party | 196 ms | 170 ms | 229 ms | median | 160 |
| <a id="cpu-party-mean-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>cpu-party-mean | 184 ms | 159 ms | 214 ms | median | 160 |
| <a id="cpu-party-mean-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>cpu-party-mean-online | 184 ms | 159 ms | 214 ms | median | 160 |
| <a id="cpu-party-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>cpu-party-online | 196 ms | 170 ms | 229 ms | median | 160 |
| <a id="in-bytes-later-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>in-bytes-later | 191 kB | 158 kB | 235 kB | mean | 160 |
| <a id="in-bytes-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>in-bytes-online | 191 kB | 158 kB | 235 kB | mean | 160 |
| <a id="rounds-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>rounds-online | 53.8 | 44.5 | 66.1 | mean | 160 |
| <a id="rounds-online-p90-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>rounds-online-p90 | 104 | 41 | 241 | p90 | 160 |
| <a id="store-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>store | 259 kB | 259 kB | 259 kB | mean | 4 |
| <a id="wall-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>wall | 220 ms | 190 ms | 257 ms | median | 160 |
| <a id="wall-first-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>wall-first | 101 ms | 75.7 ms | 138 ms | median | 4 |
| <a id="wall-online-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>wall-online | 220 ms | 190 ms | 257 ms | median | 160 |
| <a id="wall-online-p90-t3-n4-f1-nonces1-spare0-attempts2-plan-two-exchanges"></a>wall-online-p90 | 450 ms | 178 ms | 1.04 s | p90 | 160 |

<a id="t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>

## t = 3, n = 4, f = 1, nonces = 1, spare = 1, attempts = 4, plan = two-exchanges

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>accept | 0.151 | 0.12 | 0.183 | mean | 1060 |
| <a id="bytes-first-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>bytes-first | 80.8 kB | 68.9 kB | 116 kB | mean | 4 |
| <a id="bytes-later-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>bytes-later | 139 kB | 116 kB | 168 kB | mean | 160 |
| <a id="bytes-online-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>bytes-online | 139 kB | 116 kB | 168 kB | mean | 160 |
| <a id="coordinator-bytes-later-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>coordinator-bytes-later | 338 kB | 283 kB | 408 kB | mean | 160 |
| <a id="coordinator-bytes-online-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>coordinator-bytes-online | 338 kB | 283 kB | 408 kB | mean | 160 |
| <a id="cpu-coordinator-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>cpu-coordinator | 3.82 ms | 3.31 ms | 4.28 ms | median | 160 |
| <a id="cpu-coordinator-online-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>cpu-coordinator-online | 3.82 ms | 3.31 ms | 4.28 ms | median | 160 |
| <a id="cpu-party-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>cpu-party | 232 ms | 202 ms | 266 ms | median | 160 |
| <a id="cpu-party-mean-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>cpu-party-mean | 213 ms | 186 ms | 244 ms | median | 160 |
| <a id="cpu-party-mean-online-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>cpu-party-mean-online | 213 ms | 186 ms | 244 ms | median | 160 |
| <a id="cpu-party-online-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>cpu-party-online | 232 ms | 202 ms | 266 ms | median | 160 |
| <a id="in-bytes-later-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>in-bytes-later | 214 kB | 179 kB | 258 kB | mean | 160 |
| <a id="in-bytes-online-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>in-bytes-online | 214 kB | 179 kB | 258 kB | mean | 160 |
| <a id="rounds-online-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>rounds-online | 35.6 | 29.9 | 42.6 | mean | 160 |
| <a id="rounds-online-p90-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>rounds-online-p90 | 60.3 | 30 | 137 | p90 | 160 |
| <a id="store-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>store | 259 kB | 259 kB | 259 kB | mean | 4 |
| <a id="wall-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>wall | 258 ms | 225 ms | 296 ms | median | 160 |
| <a id="wall-first-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>wall-first | 130 ms | 129 ms | 153 ms | median | 4 |
| <a id="wall-online-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>wall-online | 258 ms | 225 ms | 296 ms | median | 160 |
| <a id="wall-online-p90-t3-n4-f1-nonces1-spare1-attempts4-plan-two-exchanges"></a>wall-online-p90 | 452 ms | 221 ms | 1.07 s | p90 | 160 |

<a id="t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>

## t = 3, n = 4, f = 1, nonces = 2, spare = 0, attempts = 4, plan = two-exchanges

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>accept | 0.151 | 0.12 | 0.183 | mean | 1060 |
| <a id="bytes-first-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>bytes-first | 135 kB | 112 kB | 202 kB | mean | 4 |
| <a id="bytes-later-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>bytes-later | 190 kB | 163 kB | 231 kB | mean | 160 |
| <a id="bytes-online-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>bytes-online | 190 kB | 163 kB | 231 kB | mean | 160 |
| <a id="coordinator-bytes-later-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>coordinator-bytes-later | 448 kB | 386 kB | 545 kB | mean | 160 |
| <a id="coordinator-bytes-online-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>coordinator-bytes-online | 448 kB | 386 kB | 545 kB | mean | 160 |
| <a id="cpu-coordinator-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>cpu-coordinator | 4.63 ms | 3.93 ms | 5.4 ms | median | 160 |
| <a id="cpu-coordinator-online-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>cpu-coordinator-online | 4.63 ms | 3.93 ms | 5.4 ms | median | 160 |
| <a id="cpu-party-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>cpu-party | 307 ms | 278 ms | 349 ms | median | 160 |
| <a id="cpu-party-mean-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>cpu-party-mean | 278 ms | 251 ms | 315 ms | median | 160 |
| <a id="cpu-party-mean-online-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>cpu-party-mean-online | 278 ms | 251 ms | 315 ms | median | 160 |
| <a id="cpu-party-online-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>cpu-party-online | 307 ms | 278 ms | 349 ms | median | 160 |
| <a id="in-bytes-later-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>in-bytes-later | 288 kB | 248 kB | 351 kB | mean | 160 |
| <a id="in-bytes-online-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>in-bytes-online | 288 kB | 248 kB | 351 kB | mean | 160 |
| <a id="rounds-online-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>rounds-online | 30.3 | 26.6 | 35.6 | mean | 160 |
| <a id="rounds-online-p90-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>rounds-online-p90 | 49 | 19 | 107 | p90 | 160 |
| <a id="store-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>store | 259 kB | 259 kB | 259 kB | mean | 4 |
| <a id="wall-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>wall | 343 ms | 310 ms | 390 ms | median | 160 |
| <a id="wall-first-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>wall-first | 211 ms | 210 ms | 254 ms | median | 4 |
| <a id="wall-online-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>wall-online | 343 ms | 310 ms | 390 ms | median | 160 |
| <a id="wall-online-p90-t3-n4-f1-nonces2-spare0-attempts4-plan-two-exchanges"></a>wall-online-p90 | 584 ms | 215 ms | 1.56 s | p90 | 160 |

<a id="t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>

## t = 3, n = 4, f = 1, nonces = 2, spare = 0, attempts = 8, plan = two-exchanges

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>accept | 0.151 | 0.12 | 0.183 | mean | 1060 |
| <a id="bytes-first-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>bytes-first | 197 kB | 197 kB | 197 kB | mean | 4 |
| <a id="bytes-later-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>bytes-later | 254 kB | 217 kB | 300 kB | mean | 160 |
| <a id="bytes-online-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>bytes-online | 254 kB | 217 kB | 300 kB | mean | 160 |
| <a id="coordinator-bytes-later-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>coordinator-bytes-later | 572 kB | 490 kB | 673 kB | mean | 160 |
| <a id="coordinator-bytes-online-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>coordinator-bytes-online | 572 kB | 490 kB | 673 kB | mean | 160 |
| <a id="cpu-coordinator-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>cpu-coordinator | 4.52 ms | 3.85 ms | 5.24 ms | median | 160 |
| <a id="cpu-coordinator-online-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>cpu-coordinator-online | 4.52 ms | 3.85 ms | 5.24 ms | median | 160 |
| <a id="cpu-party-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>cpu-party | 422 ms | 370 ms | 480 ms | median | 160 |
| <a id="cpu-party-mean-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>cpu-party-mean | 374 ms | 328 ms | 426 ms | median | 160 |
| <a id="cpu-party-mean-online-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>cpu-party-mean-online | 374 ms | 328 ms | 426 ms | median | 160 |
| <a id="cpu-party-online-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>cpu-party-online | 422 ms | 370 ms | 480 ms | median | 160 |
| <a id="in-bytes-later-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>in-bytes-later | 367 kB | 315 kB | 432 kB | mean | 160 |
| <a id="in-bytes-online-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>in-bytes-online | 367 kB | 315 kB | 432 kB | mean | 160 |
| <a id="rounds-online-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>rounds-online | 23.9 | 20.8 | 27.1 | mean | 160 |
| <a id="rounds-online-p90-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>rounds-online-p90 | 38 | 19 | 68 | p90 | 160 |
| <a id="store-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>store | 259 kB | 259 kB | 259 kB | mean | 4 |
| <a id="wall-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>wall | 465 ms | 409 ms | 530 ms | median | 160 |
| <a id="wall-first-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>wall-first | 365 ms | 364 ms | 367 ms | median | 4 |
| <a id="wall-online-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>wall-online | 465 ms | 409 ms | 530 ms | median | 160 |
| <a id="wall-online-p90-t3-n4-f1-nonces2-spare0-attempts8-plan-two-exchanges"></a>wall-online-p90 | 729 ms | 367 ms | 1.67 s | p90 | 160 |

<a id="t3-n4-f1"></a>

## t = 3, n = 4, f = 1

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="verify-bytes-t3-n4-f1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t3-n4-f1"></a>verify-time | 99 µs | 98.9 µs | 99.1 µs | median | 1984 |
