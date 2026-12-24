# Measured costs: Announced lists

Signatures have the size of ML-DSA-65 and cost no processor time, and blocks are not carried. See the [page](../../ideas/chain/announced-lists.md), [specification](../../specs/certificate-relay.md), [chain-relay](../../commonware/relay).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-11 bash code/bench.sh chain-relay` | measured, 12 | `ebfede94ac57` |

<a id="t7-n10-f3-scene-calm-form-plain"></a>

## t = 7, n = 10, f = 3, scene = calm, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-calm-form-plain"></a>blocks | 92 | 92 | 92 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-calm-form-plain"></a>cert-bytes-view | 418 kB | 415 kB | 420 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-calm-form-plain"></a>cert-bytes-view-busiest | 418 kB | 415 kB | 420 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-calm-form-plain"></a>spread-longest | 12.2 ms | 11.3 ms | 12.8 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-calm-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-calm-form-plain"></a>view-time | 108 ms | 108 ms | 109 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-calm-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-calm-form-plain"></a>vote-bytes-view | 60.2 kB | 59.9 kB | 60.6 kB | mean | 3 |

<a id="t7-n10-f3-scene-flood-form-plain"></a>

## t = 7, n = 10, f = 3, scene = flood, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-flood-form-plain"></a>blocks | 70.7 | 70 | 71 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-flood-form-plain"></a>cert-bytes-view | 355 kB | 353 kB | 356 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-flood-form-plain"></a>cert-bytes-view-busiest | 355 kB | 353 kB | 356 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-flood-form-plain"></a>spread-longest | 19.6 ms | 17.4 ms | 21 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-flood-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-flood-form-plain"></a>view-time | 99 ms | 99 ms | 99 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-flood-form-plain"></a>views-nullified | 0.297 | 0.297 | 0.297 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-flood-form-plain"></a>vote-bytes-view | 51.2 kB | 51.2 kB | 51.2 kB | mean | 3 |

<a id="t7-n10-f3-scene-flood-narrow-form-plain"></a>

## t = 7, n = 10, f = 3, scene = flood-narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-flood-narrow-form-plain"></a>blocks | 57 | 56 | 58 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-flood-narrow-form-plain"></a>cert-bytes-view | 356 kB | 353 kB | 358 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-flood-narrow-form-plain"></a>cert-bytes-view-busiest | 357 kB | 356 kB | 358 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-flood-narrow-form-plain"></a>spread-longest | 21.1 ms | 18.5 ms | 22.9 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-flood-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-flood-narrow-form-plain"></a>view-time | 123 ms | 123 ms | 123 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-flood-narrow-form-plain"></a>views-nullified | 0.296 | 0.296 | 0.296 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-flood-narrow-form-plain"></a>vote-bytes-view | 51.4 kB | 51.1 kB | 51.5 kB | mean | 3 |

<a id="t7-n10-f3-scene-loss-form-plain"></a>

## t = 7, n = 10, f = 3, scene = loss, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-loss-form-plain"></a>blocks | 90.3 | 90 | 91 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-loss-form-plain"></a>cert-bytes-view | 416 kB | 415 kB | 418 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-loss-form-plain"></a>cert-bytes-view-busiest | 416 kB | 415 kB | 418 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-loss-form-plain"></a>spread-longest | 53.7 ms | 51.2 ms | 57.3 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-loss-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-loss-form-plain"></a>view-time | 110 ms | 109 ms | 111 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-loss-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-loss-form-plain"></a>vote-bytes-view | 60 kB | 59.9 kB | 60.2 kB | mean | 3 |

<a id="t7-n10-f3-scene-narrow-form-plain"></a>

## t = 7, n = 10, f = 3, scene = narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-narrow-form-plain"></a>blocks | 74 | 74 | 74 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-narrow-form-plain"></a>cert-bytes-view | 419 kB | 418 kB | 421 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-narrow-form-plain"></a>cert-bytes-view-busiest | 419 kB | 418 kB | 421 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-narrow-form-plain"></a>spread-longest | 16.9 ms | 13.4 ms | 18.8 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-narrow-form-plain"></a>view-time | 136 ms | 135 ms | 137 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-narrow-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-narrow-form-plain"></a>vote-bytes-view | 60.3 kB | 60.2 kB | 60.6 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-form-plain"></a>

## t = 7, n = 10, f = 3, scene = one-holder, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-form-plain"></a>blocks | 78.7 | 78 | 79 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-form-plain"></a>cert-bytes-view | 416 kB | 415 kB | 419 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-form-plain"></a>cert-bytes-view-busiest | 417 kB | 415 kB | 420 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-form-plain"></a>spread-longest | 63.4 ms | 61.1 ms | 65.9 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-form-plain"></a>view-time | 126 ms | 125 ms | 127 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-form-plain"></a>vote-bytes-view | 60.2 kB | 60 kB | 60.6 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-false-form-plain"></a>

## t = 7, n = 10, f = 3, scene = one-holder-false, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-false-form-plain"></a>blocks | 97.7 | 97 | 98 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-false-form-plain"></a>cert-bytes-view | 416 kB | 416 kB | 418 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-false-form-plain"></a>cert-bytes-view-busiest | 417 kB | 416 kB | 418 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-false-form-plain"></a>spread-longest | 65.6 ms | 64.6 ms | 66.2 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-false-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-false-form-plain"></a>view-time | 127 ms | 126 ms | 128 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-false-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-false-form-plain"></a>vote-bytes-view | 60.3 kB | 60.3 kB | 60.4 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-false-shown-form-plain"></a>

## t = 7, n = 10, f = 3, scene = one-holder-false-shown, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-false-shown-form-plain"></a>blocks | 98 | 98 | 98 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-false-shown-form-plain"></a>cert-bytes-view | 416 kB | 414 kB | 418 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-false-shown-form-plain"></a>cert-bytes-view-busiest | 417 kB | 416 kB | 420 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-false-shown-form-plain"></a>spread-longest | 64.1 ms | 62.6 ms | 64.9 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-false-shown-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-false-shown-form-plain"></a>view-time | 127 ms | 126 ms | 128 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-false-shown-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-false-shown-form-plain"></a>vote-bytes-view | 60.2 kB | 60 kB | 60.4 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-flood-form-plain"></a>

## t = 7, n = 10, f = 3, scene = one-holder-flood, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-flood-form-plain"></a>blocks | 78.7 | 78 | 79 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-flood-form-plain"></a>cert-bytes-view | 416 kB | 415 kB | 419 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-flood-form-plain"></a>cert-bytes-view-busiest | 417 kB | 415 kB | 420 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-flood-form-plain"></a>spread-longest | 63.4 ms | 61.1 ms | 65.9 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-flood-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-flood-form-plain"></a>view-time | 126 ms | 125 ms | 127 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-flood-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-flood-form-plain"></a>vote-bytes-view | 60.2 kB | 60 kB | 60.6 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-flood-narrow-form-plain"></a>

## t = 7, n = 10, f = 3, scene = one-holder-flood-narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-flood-narrow-form-plain"></a>blocks | 68.3 | 68 | 69 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-flood-narrow-form-plain"></a>cert-bytes-view | 419 kB | 414 kB | 423 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-flood-narrow-form-plain"></a>cert-bytes-view-busiest | 420 kB | 415 kB | 424 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-flood-narrow-form-plain"></a>spread-longest | 75.3 ms | 74 ms | 77.8 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-flood-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-flood-narrow-form-plain"></a>view-time | 147 ms | 145 ms | 149 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-flood-narrow-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-flood-narrow-form-plain"></a>vote-bytes-view | 60.4 kB | 59.7 kB | 60.9 kB | mean | 3 |

<a id="t7-n10-f3-scene-regions-form-plain"></a>

## t = 7, n = 10, f = 3, scene = regions, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-regions-form-plain"></a>blocks | 88.7 | 84 | 95 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-regions-form-plain"></a>cert-bytes-view | 417 kB | 415 kB | 419 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-regions-form-plain"></a>cert-bytes-view-busiest | 419 kB | 415 kB | 422 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-regions-form-plain"></a>spread-longest | 108 ms | 107 ms | 108 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-regions-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-regions-form-plain"></a>view-time | 113 ms | 105 ms | 118 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-regions-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-regions-form-plain"></a>vote-bytes-view | 60.3 kB | 60.2 kB | 60.4 kB | mean | 3 |

<a id="t7-n10-f3-scene-silent-form-plain"></a>

## t = 7, n = 10, f = 3, scene = silent, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-silent-form-plain"></a>blocks | 71.3 | 71 | 72 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-silent-form-plain"></a>cert-bytes-view | 237 kB | 236 kB | 237 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-silent-form-plain"></a>cert-bytes-view-busiest | 237 kB | 236 kB | 237 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-silent-form-plain"></a>spread-longest | 17.6 ms | 16.9 ms | 18 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-silent-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-silent-form-plain"></a>view-time | 98.4 ms | 98 ms | 99 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-silent-form-plain"></a>views-nullified | 0.295 | 0.294 | 0.297 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-silent-form-plain"></a>vote-bytes-view | 34.2 kB | 34 kB | 34.3 kB | mean | 3 |

<a id="t7-n10-f3-scene-starved-form-plain"></a>

## t = 7, n = 10, f = 3, scene = starved, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-starved-form-plain"></a>blocks | 86 | 84 | 87 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-starved-form-plain"></a>cert-bytes-view | 418 kB | 415 kB | 419 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-starved-form-plain"></a>cert-bytes-view-busiest | 418 kB | 415 kB | 420 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-starved-form-plain"></a>spread-longest | 56.9 ms | 55.2 ms | 59 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-starved-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-starved-form-plain"></a>view-time | 116 ms | 114 ms | 119 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-starved-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-starved-form-plain"></a>vote-bytes-view | 56.4 kB | 56.2 kB | 56.7 kB | mean | 3 |

<a id="t7-n10-f3-scene-starved-far-form-plain"></a>

## t = 7, n = 10, f = 3, scene = starved-far, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-starved-far-form-plain"></a>blocks | 10 | 10 | 10 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-starved-far-form-plain"></a>cert-bytes-view | 418 kB | 418 kB | 418 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-starved-far-form-plain"></a>cert-bytes-view-busiest | 418 kB | 418 kB | 418 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-starved-far-form-plain"></a>spread-longest | 154 ms | 153 ms | 155 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-starved-far-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-starved-far-form-plain"></a>view-time | 246 ms | 245 ms | 247 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-starved-far-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-starved-far-form-plain"></a>vote-bytes-view | 56.3 kB | 56.3 kB | 56.3 kB | mean | 3 |

<a id="t7-n10-f3-scene-starved-primed-form-plain"></a>

## t = 7, n = 10, f = 3, scene = starved-primed, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-starved-primed-form-plain"></a>blocks | 86 | 84 | 87 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-starved-primed-form-plain"></a>cert-bytes-view | 418 kB | 415 kB | 419 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-starved-primed-form-plain"></a>cert-bytes-view-busiest | 418 kB | 415 kB | 420 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-starved-primed-form-plain"></a>spread-longest | 56.9 ms | 55.2 ms | 59 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-starved-primed-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-starved-primed-form-plain"></a>view-time | 116 ms | 114 ms | 119 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-starved-primed-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-starved-primed-form-plain"></a>vote-bytes-view | 56.4 kB | 56.2 kB | 56.7 kB | mean | 3 |

<a id="t7-n10-f3-scene-calm-form-relay"></a>

## t = 7, n = 10, f = 3, scene = calm, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-calm-form-relay"></a>blocks | 93 | 93 | 93 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-calm-form-relay"></a>cert-bytes-view | 1.32 kB | 1.31 kB | 1.32 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-calm-form-relay"></a>cert-bytes-view-busiest | 1.32 kB | 1.31 kB | 1.33 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-calm-form-relay"></a>spread-longest | 12.1 ms | 11.1 ms | 12.9 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-calm-form-relay"></a>store | 888 kB | 888 kB | 888 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-calm-form-relay"></a>view-time | 108 ms | 108 ms | 109 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-calm-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-calm-form-relay"></a>vote-bytes-view | 60.3 kB | 60.2 kB | 60.6 kB | mean | 3 |

<a id="t7-n10-f3-scene-flood-form-relay"></a>

## t = 7, n = 10, f = 3, scene = flood, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-flood-form-relay"></a>blocks | 72 | 72 | 72 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-flood-form-relay"></a>cert-bytes-view | 77.8 kB | 77.6 kB | 78.2 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-flood-form-relay"></a>cert-bytes-view-busiest | 78.2 kB | 77.9 kB | 78.4 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-flood-form-relay"></a>spread-longest | 19.8 ms | 17.3 ms | 21 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-flood-form-relay"></a>store | 864 kB | 858 kB | 875 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-flood-form-relay"></a>view-time | 97.7 ms | 97.1 ms | 98 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-flood-form-relay"></a>views-nullified | 0.296 | 0.294 | 0.301 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-flood-form-relay"></a>vote-bytes-view | 51.2 kB | 51.1 kB | 51.3 kB | mean | 3 |

<a id="t7-n10-f3-scene-flood-narrow-form-relay"></a>

## t = 7, n = 10, f = 3, scene = flood-narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-flood-narrow-form-relay"></a>blocks | 69.3 | 69 | 70 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-flood-narrow-form-relay"></a>cert-bytes-view | 77.4 kB | 76.9 kB | 78.4 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-flood-narrow-form-relay"></a>cert-bytes-view-busiest | 77.7 kB | 76.9 kB | 78.6 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-flood-narrow-form-relay"></a>spread-longest | 21.3 ms | 18.9 ms | 24.1 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-flood-narrow-form-relay"></a>store | 835 kB | 835 kB | 835 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-flood-narrow-form-relay"></a>view-time | 100 ms | 100 ms | 101 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-flood-narrow-form-relay"></a>views-nullified | 0.298 | 0.293 | 0.3 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-flood-narrow-form-relay"></a>vote-bytes-view | 51.2 kB | 50.9 kB | 51.6 kB | mean | 3 |

<a id="t7-n10-f3-scene-loss-form-relay"></a>

## t = 7, n = 10, f = 3, scene = loss, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-loss-form-relay"></a>blocks | 85.3 | 81 | 88 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-loss-form-relay"></a>cert-bytes-view | 2.13 kB | 1.93 kB | 2.28 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-loss-form-relay"></a>cert-bytes-view-busiest | 2.4 kB | 2.11 kB | 2.59 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-loss-form-relay"></a>spread-longest | 175 ms | 173 ms | 176 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-loss-form-relay"></a>store | 915 kB | 882 kB | 935 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-loss-form-relay"></a>view-time | 117 ms | 114 ms | 123 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-loss-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-loss-form-relay"></a>vote-bytes-view | 57.9 kB | 57.5 kB | 58.3 kB | mean | 3 |

<a id="t7-n10-f3-scene-narrow-form-relay"></a>

## t = 7, n = 10, f = 3, scene = narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-narrow-form-relay"></a>blocks | 90 | 90 | 90 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-narrow-form-relay"></a>cert-bytes-view | 1.31 kB | 1.31 kB | 1.32 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-narrow-form-relay"></a>cert-bytes-view-busiest | 1.31 kB | 1.31 kB | 1.32 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-narrow-form-relay"></a>spread-longest | 12.6 ms | 11 ms | 13.5 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-narrow-form-relay"></a>store | 865 kB | 865 kB | 865 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-narrow-form-relay"></a>view-time | 110 ms | 110 ms | 111 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-narrow-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-narrow-form-relay"></a>vote-bytes-view | 60.1 kB | 59.9 kB | 60.3 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-form-relay"></a>

## t = 7, n = 10, f = 3, scene = one-holder, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-form-relay"></a>blocks | 61.3 | 61 | 62 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-form-relay"></a>cert-bytes-view | 3.4 kB | 3.36 kB | 3.44 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-form-relay"></a>cert-bytes-view-busiest | 15.8 kB | 15.5 kB | 16 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-form-relay"></a>spread-longest | 197 ms | 193 ms | 199 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-form-relay"></a>store | 656 kB | 656 kB | 656 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-form-relay"></a>view-time | 161 ms | 159 ms | 164 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-form-relay"></a>vote-bytes-view | 60.2 kB | 59.8 kB | 60.7 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-false-form-relay"></a>

## t = 7, n = 10, f = 3, scene = one-holder-false, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-false-form-relay"></a>blocks | 76.7 | 76 | 77 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-false-form-relay"></a>cert-bytes-view | 57.7 kB | 57 kB | 58.3 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-false-form-relay"></a>cert-bytes-view-busiest | 89.3 kB | 87.9 kB | 90.4 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-false-form-relay"></a>spread-longest | 200 ms | 187 ms | 223 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-false-form-relay"></a>store | 655 kB | 653 kB | 656 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-false-form-relay"></a>view-time | 162 ms | 162 ms | 162 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-false-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-false-form-relay"></a>vote-bytes-view | 60.4 kB | 60.3 kB | 60.6 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-false-shown-form-relay"></a>

## t = 7, n = 10, f = 3, scene = one-holder-false-shown, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-false-shown-form-relay"></a>blocks | 76.3 | 76 | 77 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-false-shown-form-relay"></a>cert-bytes-view | 2.67 kB | 2.65 kB | 2.7 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-false-shown-form-relay"></a>cert-bytes-view-busiest | 10.2 kB | 10.2 kB | 10.3 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-false-shown-form-relay"></a>spread-longest | 226 ms | 188 ms | 285 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-false-shown-form-relay"></a>store | 656 kB | 656 kB | 656 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-false-shown-form-relay"></a>view-time | 162 ms | 162 ms | 162 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-false-shown-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-false-shown-form-relay"></a>vote-bytes-view | 60.4 kB | 60.3 kB | 60.5 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-flood-form-relay"></a>

## t = 7, n = 10, f = 3, scene = one-holder-flood, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-flood-form-relay"></a>blocks | 62 | 62 | 62 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-flood-form-relay"></a>cert-bytes-view | 98 kB | 96.5 kB | 99.5 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-flood-form-relay"></a>cert-bytes-view-busiest | 128 kB | 125 kB | 131 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-flood-form-relay"></a>spread-longest | 193 ms | 192 ms | 194 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-flood-form-relay"></a>store | 649 kB | 633 kB | 656 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-flood-form-relay"></a>view-time | 161 ms | 159 ms | 164 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-flood-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-flood-form-relay"></a>vote-bytes-view | 60.2 kB | 59.6 kB | 60.8 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-flood-narrow-form-relay"></a>

## t = 7, n = 10, f = 3, scene = one-holder-flood-narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-flood-narrow-form-relay"></a>blocks | 60 | 60 | 60 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-flood-narrow-form-relay"></a>cert-bytes-view | 98.8 kB | 98 kB | 99.4 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-flood-narrow-form-relay"></a>cert-bytes-view-busiest | 130 kB | 128 kB | 131 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-flood-narrow-form-relay"></a>spread-longest | 196 ms | 191 ms | 199 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-flood-narrow-form-relay"></a>store | 631 kB | 626 kB | 633 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-flood-narrow-form-relay"></a>view-time | 167 ms | 167 ms | 167 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-flood-narrow-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-flood-narrow-form-relay"></a>vote-bytes-view | 60.2 kB | 60.2 kB | 60.2 kB | mean | 3 |

<a id="t7-n10-f3-scene-regions-form-relay"></a>

## t = 7, n = 10, f = 3, scene = regions, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-regions-form-relay"></a>blocks | 89.3 | 85 | 96 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-regions-form-relay"></a>cert-bytes-view | 1.31 kB | 1.31 kB | 1.31 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-regions-form-relay"></a>cert-bytes-view-busiest | 1.32 kB | 1.31 kB | 1.32 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-regions-form-relay"></a>spread-longest | 107 ms | 106 ms | 108 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-regions-form-relay"></a>store | 909 kB | 892 kB | 938 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-regions-form-relay"></a>view-time | 112 ms | 104 ms | 118 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-regions-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-regions-form-relay"></a>vote-bytes-view | 60.2 kB | 59.9 kB | 60.4 kB | mean | 3 |

<a id="t7-n10-f3-scene-silent-form-relay"></a>

## t = 7, n = 10, f = 3, scene = silent, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-silent-form-relay"></a>blocks | 72 | 72 | 72 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-silent-form-relay"></a>cert-bytes-view | 690 B | 689 B | 691 B | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-silent-form-relay"></a>cert-bytes-view-busiest | 690 B | 689 B | 691 B | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-silent-form-relay"></a>spread-longest | 19.7 ms | 17 ms | 21.1 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-silent-form-relay"></a>store | 858 kB | 858 kB | 858 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-silent-form-relay"></a>view-time | 98.4 ms | 98 ms | 99 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-silent-form-relay"></a>views-nullified | 0.295 | 0.294 | 0.297 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-silent-form-relay"></a>vote-bytes-view | 34.2 kB | 34.2 kB | 34.3 kB | mean | 3 |

<a id="t7-n10-f3-scene-starved-form-relay"></a>

## t = 7, n = 10, f = 3, scene = starved, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-starved-form-relay"></a>blocks | 71.7 | 71 | 72 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-starved-form-relay"></a>cert-bytes-view | 9.62 kB | 8.71 kB | 10.2 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-starved-form-relay"></a>cert-bytes-view-busiest | 15.9 kB | 14.3 kB | 17 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-starved-form-relay"></a>spread-longest | 186 ms | 184 ms | 189 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-starved-form-relay"></a>store | 768 kB | 752 kB | 776 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-starved-form-relay"></a>view-time | 140 ms | 139 ms | 143 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-starved-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-starved-form-relay"></a>vote-bytes-view | 56.4 kB | 56 kB | 57.2 kB | mean | 3 |

<a id="t7-n10-f3-scene-starved-far-form-relay"></a>

## t = 7, n = 10, f = 3, scene = starved-far, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-starved-far-form-relay"></a>blocks | 10 | 10 | 10 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-starved-far-form-relay"></a>cert-bytes-view | 8.59 kB | 8.59 kB | 8.59 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-starved-far-form-relay"></a>cert-bytes-view-busiest | 15.5 kB | 15.2 kB | 16.2 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-starved-far-form-relay"></a>spread-longest | 482 ms | 476 ms | 489 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-starved-far-form-relay"></a>store | 462 kB | 462 kB | 462 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-starved-far-form-relay"></a>view-time | 277 ms | 276 ms | 279 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-starved-far-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-starved-far-form-relay"></a>vote-bytes-view | 56.3 kB | 56.3 kB | 56.3 kB | mean | 3 |

<a id="t7-n10-f3-scene-starved-primed-form-relay"></a>

## t = 7, n = 10, f = 3, scene = starved-primed, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-starved-primed-form-relay"></a>blocks | 59 | 57 | 60 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-starved-primed-form-relay"></a>cert-bytes-view | 7.45 kB | 6.34 kB | 8.51 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-starved-primed-form-relay"></a>cert-bytes-view-busiest | 12.6 kB | 10.9 kB | 14.1 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-starved-primed-form-relay"></a>spread-longest | 407 ms | 400 ms | 412 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-starved-primed-form-relay"></a>store | 664 kB | 610 kB | 703 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-starved-primed-form-relay"></a>view-time | 170 ms | 167 ms | 175 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-starved-primed-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-starved-primed-form-relay"></a>vote-bytes-view | 50.1 kB | 49.2 kB | 50.8 kB | mean | 3 |

<a id="t7-n10-f3-scene-flood-narrow-form-relay-no-pace"></a>

## t = 7, n = 10, f = 3, scene = flood-narrow, form = relay-no-pace

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-flood-narrow-form-relay-no-pace"></a>blocks | 69.7 | 69 | 70 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-flood-narrow-form-relay-no-pace"></a>cert-bytes-view | 78 kB | 77.6 kB | 78.2 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-flood-narrow-form-relay-no-pace"></a>cert-bytes-view-busiest | 78.3 kB | 78.1 kB | 78.4 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-flood-narrow-form-relay-no-pace"></a>spread-longest | 20.2 ms | 18.6 ms | 21.5 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-flood-narrow-form-relay-no-pace"></a>store | 835 kB | 835 kB | 835 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-flood-narrow-form-relay-no-pace"></a>view-time | 100 ms | 100 ms | 101 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-flood-narrow-form-relay-no-pace"></a>views-nullified | 0.298 | 0.293 | 0.3 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-flood-narrow-form-relay-no-pace"></a>vote-bytes-view | 51.3 kB | 51.1 kB | 51.6 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-pace"></a>

## t = 7, n = 10, f = 3, scene = one-holder-flood-narrow, form = relay-no-pace

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-pace"></a>blocks | 60.3 | 60 | 61 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-pace"></a>cert-bytes-view | 99.3 kB | 98.9 kB | 99.9 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-pace"></a>cert-bytes-view-busiest | 130 kB | 130 kB | 132 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-pace"></a>spread-longest | 199 ms | 199 ms | 200 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-pace"></a>store | 631 kB | 626 kB | 633 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-pace"></a>view-time | 167 ms | 167 ms | 167 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-pace"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-pace"></a>vote-bytes-view | 60.4 kB | 60.2 kB | 60.7 kB | mean | 3 |

<a id="t7-n10-f3-scene-flood-form-relay-no-price"></a>

## t = 7, n = 10, f = 3, scene = flood, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-flood-form-relay-no-price"></a>blocks | 72 | 72 | 72 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-flood-form-relay-no-price"></a>cert-bytes-view | 119 kB | 119 kB | 120 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-flood-form-relay-no-price"></a>cert-bytes-view-busiest | 120 kB | 119 kB | 120 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-flood-form-relay-no-price"></a>spread-longest | 17.3 ms | 17 ms | 18 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-flood-form-relay-no-price"></a>store | 858 kB | 858 kB | 858 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-flood-form-relay-no-price"></a>view-time | 97.4 ms | 97.1 ms | 98 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-flood-form-relay-no-price"></a>views-nullified | 0.292 | 0.291 | 0.294 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-flood-form-relay-no-price"></a>vote-bytes-view | 51.3 kB | 51.1 kB | 51.5 kB | mean | 3 |

<a id="t7-n10-f3-scene-flood-narrow-form-relay-no-price"></a>

## t = 7, n = 10, f = 3, scene = flood-narrow, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-flood-narrow-form-relay-no-price"></a>blocks | 70 | 69 | 71 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-flood-narrow-form-relay-no-price"></a>cert-bytes-view | 120 kB | 119 kB | 121 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-flood-narrow-form-relay-no-price"></a>cert-bytes-view-busiest | 120 kB | 119 kB | 121 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-flood-narrow-form-relay-no-price"></a>spread-longest | 19.1 ms | 18.3 ms | 20.3 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-flood-narrow-form-relay-no-price"></a>store | 835 kB | 835 kB | 835 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-flood-narrow-form-relay-no-price"></a>view-time | 100 ms | 100 ms | 101 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-flood-narrow-form-relay-no-price"></a>views-nullified | 0.298 | 0.293 | 0.3 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-flood-narrow-form-relay-no-price"></a>vote-bytes-view | 51.3 kB | 51.1 kB | 51.6 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-flood-form-relay-no-price"></a>

## t = 7, n = 10, f = 3, scene = one-holder-flood, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-flood-form-relay-no-price"></a>blocks | 62 | 61 | 63 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-flood-form-relay-no-price"></a>cert-bytes-view | 141 kB | 140 kB | 143 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-flood-form-relay-no-price"></a>cert-bytes-view-busiest | 153 kB | 152 kB | 155 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-flood-form-relay-no-price"></a>spread-longest | 195 ms | 191 ms | 200 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-flood-form-relay-no-price"></a>store | 655 kB | 653 kB | 656 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-flood-form-relay-no-price"></a>view-time | 161 ms | 159 ms | 164 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-flood-form-relay-no-price"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-flood-form-relay-no-price"></a>vote-bytes-view | 60.3 kB | 60.2 kB | 60.4 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-price"></a>

## t = 7, n = 10, f = 3, scene = one-holder-flood-narrow, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-price"></a>blocks | 60.3 | 60 | 61 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-price"></a>cert-bytes-view | 143 kB | 143 kB | 143 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-price"></a>cert-bytes-view-busiest | 156 kB | 155 kB | 156 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-price"></a>spread-longest | 193 ms | 192 ms | 194 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-price"></a>store | 641 kB | 633 kB | 656 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-price"></a>view-time | 166 ms | 164 ms | 167 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-price"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-flood-narrow-form-relay-no-price"></a>vote-bytes-view | 60.2 kB | 60.2 kB | 60.2 kB | mean | 3 |

<a id="t7-n10-f3-scene-one-holder-form-relay-whole"></a>

## t = 7, n = 10, f = 3, scene = one-holder, form = relay-whole

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t7-n10-f3-scene-one-holder-form-relay-whole"></a>blocks | 62 | 62 | 62 | mean | 3 |
| <a id="cert-bytes-view-t7-n10-f3-scene-one-holder-form-relay-whole"></a>cert-bytes-view | 7.1 kB | 7.1 kB | 7.1 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t7-n10-f3-scene-one-holder-form-relay-whole"></a>cert-bytes-view-busiest | 41.7 kB | 41.7 kB | 41.7 kB | mean | 3 |
| <a id="spread-longest-t7-n10-f3-scene-one-holder-form-relay-whole"></a>spread-longest | 194 ms | 192 ms | 197 ms | mean | 3 |
| <a id="store-t7-n10-f3-scene-one-holder-form-relay-whole"></a>store | 650 kB | 650 kB | 650 kB | mean | 3 |
| <a id="view-time-t7-n10-f3-scene-one-holder-form-relay-whole"></a>view-time | 161 ms | 161 ms | 161 ms | mean | 3 |
| <a id="views-nullified-t7-n10-f3-scene-one-holder-form-relay-whole"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t7-n10-f3-scene-one-holder-form-relay-whole"></a>vote-bytes-view | 60.3 kB | 60.2 kB | 60.4 kB | mean | 3 |

<a id="t7-n10-f3"></a>

## t = 7, n = 10, f = 3

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-announce-t7-n10-f3"></a>cpu-announce | 18.9 µs | 18.8 µs | 19 µs | median | 15872 |
| <a id="cpu-announce-and-pull-t7-n10-f3"></a>cpu-announce-and-pull | 61.4 µs | 61.1 µs | 62.9 µs | median | 3968 |

<a id="t17-n25-f8-scene-calm-form-plain"></a>

## t = 17, n = 25, f = 8, scene = calm, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-calm-form-plain"></a>blocks | 81 | 81 | 81 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-calm-form-plain"></a>cert-bytes-view | 2.71 MB | 2.7 MB | 2.72 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-calm-form-plain"></a>cert-bytes-view-busiest | 2.71 MB | 2.7 MB | 2.72 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-calm-form-plain"></a>spread-longest | 9.45 ms | 9 ms | 9.72 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-calm-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-calm-form-plain"></a>view-time | 124 ms | 123 ms | 125 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-calm-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-calm-form-plain"></a>vote-bytes-view | 161 kB | 160 kB | 162 kB | mean | 3 |

<a id="t17-n25-f8-scene-flood-form-plain"></a>

## t = 17, n = 25, f = 8, scene = flood, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-flood-form-plain"></a>blocks | 60 | 59 | 61 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-flood-form-plain"></a>cert-bytes-view | 2.27 MB | 2.25 MB | 2.3 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-flood-form-plain"></a>cert-bytes-view-busiest | 2.27 MB | 2.25 MB | 2.3 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-flood-form-plain"></a>spread-longest | 23.7 ms | 21.7 ms | 25.7 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-flood-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-flood-form-plain"></a>view-time | 113 ms | 112 ms | 115 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-flood-form-plain"></a>views-nullified | 0.317 | 0.299 | 0.337 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-flood-form-plain"></a>vote-bytes-view | 134 kB | 132 kB | 136 kB | mean | 3 |

<a id="t17-n25-f8-scene-flood-narrow-form-plain"></a>

## t = 17, n = 25, f = 8, scene = flood-narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-flood-narrow-form-plain"></a>blocks | 23.7 | 23 | 24 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-flood-narrow-form-plain"></a>cert-bytes-view | 2.27 MB | 2.25 MB | 2.28 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-flood-narrow-form-plain"></a>cert-bytes-view-busiest | 2.27 MB | 2.25 MB | 2.28 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-flood-narrow-form-plain"></a>spread-longest | 81.2 ms | 21.4 ms | 118 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-flood-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-flood-narrow-form-plain"></a>view-time | 283 ms | 278 ms | 286 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-flood-narrow-form-plain"></a>views-nullified | 0.33 | 0.314 | 0.361 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-flood-narrow-form-plain"></a>vote-bytes-view | 135 kB | 135 kB | 136 kB | mean | 3 |

<a id="t17-n25-f8-scene-loss-form-plain"></a>

## t = 17, n = 25, f = 8, scene = loss, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-loss-form-plain"></a>blocks | 79.3 | 79 | 80 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-loss-form-plain"></a>cert-bytes-view | 2.7 MB | 2.68 MB | 2.72 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-loss-form-plain"></a>cert-bytes-view-busiest | 2.71 MB | 2.69 MB | 2.74 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-loss-form-plain"></a>spread-longest | 56.3 ms | 55.8 ms | 56.8 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-loss-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-loss-form-plain"></a>view-time | 126 ms | 125 ms | 128 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-loss-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-loss-form-plain"></a>vote-bytes-view | 161 kB | 159 kB | 162 kB | mean | 3 |

<a id="t17-n25-f8-scene-narrow-form-plain"></a>

## t = 17, n = 25, f = 8, scene = narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-narrow-form-plain"></a>blocks | 31 | 31 | 31 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-narrow-form-plain"></a>cert-bytes-view | 2.7 MB | 2.7 MB | 2.7 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-narrow-form-plain"></a>cert-bytes-view-busiest | 2.7 MB | 2.7 MB | 2.7 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-narrow-form-plain"></a>spread-longest | 11.7 ms | 10.4 ms | 12.8 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-narrow-form-plain"></a>view-time | 323 ms | 323 ms | 323 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-narrow-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-narrow-form-plain"></a>vote-bytes-view | 161 kB | 161 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-form-plain"></a>

## t = 17, n = 25, f = 8, scene = one-holder, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-form-plain"></a>blocks | 72.3 | 72 | 73 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-form-plain"></a>cert-bytes-view | 2.68 MB | 2.67 MB | 2.69 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-form-plain"></a>cert-bytes-view-busiest | 2.69 MB | 2.68 MB | 2.7 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-form-plain"></a>spread-longest | 73.2 ms | 70 ms | 75.1 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-form-plain"></a>view-time | 137 ms | 135 ms | 139 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-form-plain"></a>vote-bytes-view | 160 kB | 159 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-false-form-plain"></a>

## t = 17, n = 25, f = 8, scene = one-holder-false, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-false-form-plain"></a>blocks | 86.3 | 78 | 91 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-false-form-plain"></a>cert-bytes-view | 2.69 MB | 2.69 MB | 2.7 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-false-form-plain"></a>cert-bytes-view-busiest | 2.7 MB | 2.69 MB | 2.72 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-false-form-plain"></a>spread-longest | 75.6 ms | 72.7 ms | 80.1 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-false-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-false-form-plain"></a>view-time | 144 ms | 137 ms | 158 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-false-form-plain"></a>views-nullified | 0.00788 | 0 | 0.0127 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-false-form-plain"></a>vote-bytes-view | 161 kB | 161 kB | 162 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-false-shown-form-plain"></a>

## t = 17, n = 25, f = 8, scene = one-holder-false-shown, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-false-shown-form-plain"></a>blocks | 89.7 | 88 | 91 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-false-shown-form-plain"></a>cert-bytes-view | 2.69 MB | 2.67 MB | 2.7 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-false-shown-form-plain"></a>cert-bytes-view-busiest | 2.69 MB | 2.69 MB | 2.7 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-false-shown-form-plain"></a>spread-longest | 73.4 ms | 70.6 ms | 77.4 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-false-shown-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-false-shown-form-plain"></a>view-time | 138 ms | 136 ms | 140 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-false-shown-form-plain"></a>views-nullified | 0.00737 | 0 | 0.0112 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-false-shown-form-plain"></a>vote-bytes-view | 161 kB | 160 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-flood-form-plain"></a>

## t = 17, n = 25, f = 8, scene = one-holder-flood, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-flood-form-plain"></a>blocks | 72.3 | 72 | 73 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-flood-form-plain"></a>cert-bytes-view | 2.68 MB | 2.67 MB | 2.69 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-flood-form-plain"></a>cert-bytes-view-busiest | 2.69 MB | 2.68 MB | 2.7 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-flood-form-plain"></a>spread-longest | 73.2 ms | 70 ms | 75.1 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-flood-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-flood-form-plain"></a>view-time | 137 ms | 135 ms | 139 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-flood-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-flood-form-plain"></a>vote-bytes-view | 160 kB | 159 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-flood-narrow-form-plain"></a>

## t = 17, n = 25, f = 8, scene = one-holder-flood-narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-flood-narrow-form-plain"></a>blocks | 29.3 | 29 | 30 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-flood-narrow-form-plain"></a>cert-bytes-view | 2.7 MB | 2.66 MB | 2.75 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-flood-narrow-form-plain"></a>cert-bytes-view-busiest | 2.72 MB | 2.66 MB | 2.8 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-flood-narrow-form-plain"></a>spread-longest | 261 ms | 255 ms | 272 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-flood-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-flood-narrow-form-plain"></a>view-time | 341 ms | 333 ms | 345 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-flood-narrow-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-flood-narrow-form-plain"></a>vote-bytes-view | 161 kB | 159 kB | 162 kB | mean | 3 |

<a id="t17-n25-f8-scene-regions-form-plain"></a>

## t = 17, n = 25, f = 8, scene = regions, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-regions-form-plain"></a>blocks | 72 | 70 | 74 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-regions-form-plain"></a>cert-bytes-view | 2.69 MB | 2.67 MB | 2.72 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-regions-form-plain"></a>cert-bytes-view-busiest | 2.71 MB | 2.68 MB | 2.74 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-regions-form-plain"></a>spread-longest | 108 ms | 108 ms | 108 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-regions-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-regions-form-plain"></a>view-time | 139 ms | 137 ms | 143 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-regions-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-regions-form-plain"></a>vote-bytes-view | 160 kB | 159 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8-scene-silent-form-plain"></a>

## t = 17, n = 25, f = 8, scene = silent, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-silent-form-plain"></a>blocks | 63.3 | 63 | 64 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-silent-form-plain"></a>cert-bytes-view | 1.51 MB | 1.5 MB | 1.53 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-silent-form-plain"></a>cert-bytes-view-busiest | 1.51 MB | 1.5 MB | 1.53 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-silent-form-plain"></a>spread-longest | 20.1 ms | 19.2 ms | 20.8 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-silent-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-silent-form-plain"></a>view-time | 108 ms | 106 ms | 109 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-silent-form-plain"></a>views-nullified | 0.312 | 0.293 | 0.323 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-silent-form-plain"></a>vote-bytes-view | 89.9 kB | 89.1 kB | 91.2 kB | mean | 3 |

<a id="t17-n25-f8-scene-starved-form-plain"></a>

## t = 17, n = 25, f = 8, scene = starved, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-starved-form-plain"></a>blocks | 79.3 | 78 | 81 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-starved-form-plain"></a>cert-bytes-view | 2.71 MB | 2.7 MB | 2.71 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-starved-form-plain"></a>cert-bytes-view-busiest | 2.71 MB | 2.7 MB | 2.72 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-starved-form-plain"></a>spread-longest | 63.1 ms | 62.3 ms | 63.7 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-starved-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-starved-form-plain"></a>view-time | 126 ms | 123 ms | 128 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-starved-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-starved-form-plain"></a>vote-bytes-view | 149 kB | 148 kB | 150 kB | mean | 3 |

<a id="t17-n25-f8-scene-starved-far-form-plain"></a>

## t = 17, n = 25, f = 8, scene = starved-far, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-starved-far-form-plain"></a>blocks | 25 | 25 | 25 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-starved-far-form-plain"></a>cert-bytes-view | 2.7 MB | 2.7 MB | 2.7 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-starved-far-form-plain"></a>cert-bytes-view-busiest | 2.7 MB | 2.7 MB | 2.7 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-starved-far-form-plain"></a>spread-longest | 158 ms | 157 ms | 159 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-starved-far-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-starved-far-form-plain"></a>view-time | 253 ms | 252 ms | 254 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-starved-far-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-starved-far-form-plain"></a>vote-bytes-view | 156 kB | 156 kB | 156 kB | mean | 3 |

<a id="t17-n25-f8-scene-starved-primed-form-plain"></a>

## t = 17, n = 25, f = 8, scene = starved-primed, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-starved-primed-form-plain"></a>blocks | 79.3 | 78 | 81 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-starved-primed-form-plain"></a>cert-bytes-view | 2.71 MB | 2.7 MB | 2.71 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-starved-primed-form-plain"></a>cert-bytes-view-busiest | 2.71 MB | 2.7 MB | 2.72 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-starved-primed-form-plain"></a>spread-longest | 63.1 ms | 62.3 ms | 63.7 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-starved-primed-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-starved-primed-form-plain"></a>view-time | 126 ms | 123 ms | 128 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-starved-primed-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-starved-primed-form-plain"></a>vote-bytes-view | 149 kB | 148 kB | 150 kB | mean | 3 |

<a id="t17-n25-f8-scene-calm-form-relay"></a>

## t = 17, n = 25, f = 8, scene = calm, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-calm-form-relay"></a>blocks | 91.7 | 91 | 92 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-calm-form-relay"></a>cert-bytes-view | 3.6 kB | 3.58 kB | 3.62 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-calm-form-relay"></a>cert-bytes-view-busiest | 3.6 kB | 3.58 kB | 3.62 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-calm-form-relay"></a>spread-longest | 8.44 ms | 7.94 ms | 9.15 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-calm-form-relay"></a>store | 2.11 MB | 2.09 MB | 2.14 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-calm-form-relay"></a>view-time | 109 ms | 109 ms | 110 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-calm-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-calm-form-relay"></a>vote-bytes-view | 161 kB | 160 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8-scene-flood-form-relay"></a>

## t = 17, n = 25, f = 8, scene = flood, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-flood-form-relay"></a>blocks | 68 | 68 | 68 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-flood-form-relay"></a>cert-bytes-view | 192 kB | 192 kB | 192 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-flood-form-relay"></a>cert-bytes-view-busiest | 192 kB | 192 kB | 192 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-flood-form-relay"></a>spread-longest | 19.5 ms | 18.4 ms | 21 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-flood-form-relay"></a>store | 2.03 MB | 2.03 MB | 2.03 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-flood-form-relay"></a>view-time | 100 ms | 100 ms | 100 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-flood-form-relay"></a>views-nullified | 0.32 | 0.32 | 0.32 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-flood-form-relay"></a>vote-bytes-view | 135 kB | 135 kB | 135 kB | mean | 3 |

<a id="t17-n25-f8-scene-flood-narrow-form-relay"></a>

## t = 17, n = 25, f = 8, scene = flood-narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-flood-narrow-form-relay"></a>blocks | 63.3 | 62 | 64 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-flood-narrow-form-relay"></a>cert-bytes-view | 192 kB | 190 kB | 194 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-flood-narrow-form-relay"></a>cert-bytes-view-busiest | 193 kB | 191 kB | 195 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-flood-narrow-form-relay"></a>spread-longest | 21.4 ms | 19.4 ms | 22.5 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-flood-narrow-form-relay"></a>store | 1.86 MB | 1.86 MB | 1.86 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-flood-narrow-form-relay"></a>view-time | 109 ms | 108 ms | 110 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-flood-narrow-form-relay"></a>views-nullified | 0.315 | 0.297 | 0.326 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-flood-narrow-form-relay"></a>vote-bytes-view | 135 kB | 133 kB | 137 kB | mean | 3 |

<a id="t17-n25-f8-scene-loss-form-relay"></a>

## t = 17, n = 25, f = 8, scene = loss, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-loss-form-relay"></a>blocks | 81.7 | 80 | 83 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-loss-form-relay"></a>cert-bytes-view | 4.68 kB | 4.59 kB | 4.83 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-loss-form-relay"></a>cert-bytes-view-busiest | 5.12 kB | 4.9 kB | 5.34 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-loss-form-relay"></a>spread-longest | 172 ms | 170 ms | 176 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-loss-form-relay"></a>store | 2.2 MB | 2.2 MB | 2.2 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-loss-form-relay"></a>view-time | 123 ms | 120 ms | 127 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-loss-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-loss-form-relay"></a>vote-bytes-view | 153 kB | 151 kB | 154 kB | mean | 3 |

<a id="t17-n25-f8-scene-narrow-form-relay"></a>

## t = 17, n = 25, f = 8, scene = narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-narrow-form-relay"></a>blocks | 85 | 85 | 85 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-narrow-form-relay"></a>cert-bytes-view | 3.6 kB | 3.6 kB | 3.6 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-narrow-form-relay"></a>cert-bytes-view-busiest | 3.6 kB | 3.6 kB | 3.6 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-narrow-form-relay"></a>spread-longest | 12.4 ms | 11.7 ms | 13.4 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-narrow-form-relay"></a>store | 1.98 MB | 1.98 MB | 1.98 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-narrow-form-relay"></a>view-time | 118 ms | 118 ms | 118 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-narrow-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-narrow-form-relay"></a>vote-bytes-view | 161 kB | 161 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-form-relay"></a>

## t = 17, n = 25, f = 8, scene = one-holder, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-form-relay"></a>blocks | 60 | 58 | 62 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-form-relay"></a>cert-bytes-view | 11.2 kB | 10.4 kB | 12.1 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-form-relay"></a>cert-bytes-view-busiest | 132 kB | 119 kB | 148 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-form-relay"></a>spread-longest | 199 ms | 196 ms | 200 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-form-relay"></a>store | 1.63 MB | 1.58 MB | 1.71 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-form-relay"></a>view-time | 167 ms | 161 ms | 172 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-form-relay"></a>vote-bytes-view | 161 kB | 160 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-false-form-relay"></a>

## t = 17, n = 25, f = 8, scene = one-holder-false, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-false-form-relay"></a>blocks | 71.3 | 67 | 74 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-false-form-relay"></a>cert-bytes-view | 141 kB | 140 kB | 141 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-false-form-relay"></a>cert-bytes-view-busiest | 401 kB | 395 kB | 406 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-false-form-relay"></a>spread-longest | 330 ms | 279 ms | 426 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-false-form-relay"></a>store | 1.64 MB | 1.58 MB | 1.75 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-false-form-relay"></a>view-time | 174 ms | 169 ms | 184 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-false-form-relay"></a>views-nullified | 0.00941 | 0 | 0.0147 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-false-form-relay"></a>vote-bytes-view | 161 kB | 160 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-false-shown-form-relay"></a>

## t = 17, n = 25, f = 8, scene = one-holder-false-shown, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-false-shown-form-relay"></a>blocks | 70 | 64 | 74 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-false-shown-form-relay"></a>cert-bytes-view | 5.53 kB | 5.36 kB | 5.7 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-false-shown-form-relay"></a>cert-bytes-view-busiest | 30.9 kB | 27.3 kB | 33.5 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-false-shown-form-relay"></a>spread-longest | 338 ms | 292 ms | 376 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-false-shown-form-relay"></a>store | 1.64 MB | 1.58 MB | 1.75 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-false-shown-form-relay"></a>view-time | 177 ms | 169 ms | 192 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-false-shown-form-relay"></a>views-nullified | 0.00969 | 0 | 0.0154 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-false-shown-form-relay"></a>vote-bytes-view | 160 kB | 159 kB | 162 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-flood-form-relay"></a>

## t = 17, n = 25, f = 8, scene = one-holder-flood, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-flood-form-relay"></a>blocks | 60 | 58 | 63 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-flood-form-relay"></a>cert-bytes-view | 246 kB | 243 kB | 249 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-flood-form-relay"></a>cert-bytes-view-busiest | 500 kB | 480 kB | 521 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-flood-form-relay"></a>spread-longest | 199 ms | 198 ms | 200 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-flood-form-relay"></a>store | 1.62 MB | 1.58 MB | 1.7 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-flood-form-relay"></a>view-time | 166 ms | 161 ms | 169 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-flood-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-flood-form-relay"></a>vote-bytes-view | 160 kB | 159 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-flood-narrow-form-relay"></a>

## t = 17, n = 25, f = 8, scene = one-holder-flood-narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-flood-narrow-form-relay"></a>blocks | 51.7 | 51 | 52 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-flood-narrow-form-relay"></a>cert-bytes-view | 262 kB | 258 kB | 267 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-flood-narrow-form-relay"></a>cert-bytes-view-busiest | 507 kB | 497 kB | 512 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-flood-narrow-form-relay"></a>spread-longest | 289 ms | 284 ms | 295 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-flood-narrow-form-relay"></a>store | 1.56 MB | 1.47 MB | 1.7 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-flood-narrow-form-relay"></a>view-time | 194 ms | 189 ms | 200 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-flood-narrow-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-flood-narrow-form-relay"></a>vote-bytes-view | 158 kB | 156 kB | 160 kB | mean | 3 |

<a id="t17-n25-f8-scene-regions-form-relay"></a>

## t = 17, n = 25, f = 8, scene = regions, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-regions-form-relay"></a>blocks | 80.7 | 79 | 83 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-regions-form-relay"></a>cert-bytes-view | 3.61 kB | 3.59 kB | 3.63 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-regions-form-relay"></a>cert-bytes-view-busiest | 3.63 kB | 3.6 kB | 3.67 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-regions-form-relay"></a>spread-longest | 108 ms | 107 ms | 108 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-regions-form-relay"></a>store | 2.04 MB | 1.93 MB | 2.09 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-regions-form-relay"></a>view-time | 125 ms | 120 ms | 128 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-regions-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-regions-form-relay"></a>vote-bytes-view | 161 kB | 160 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8-scene-silent-form-relay"></a>

## t = 17, n = 25, f = 8, scene = silent, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-silent-form-relay"></a>blocks | 68.7 | 68 | 69 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-silent-form-relay"></a>cert-bytes-view | 1.85 kB | 1.85 kB | 1.86 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-silent-form-relay"></a>cert-bytes-view-busiest | 1.86 kB | 1.85 kB | 1.87 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-silent-form-relay"></a>spread-longest | 17.5 ms | 16.4 ms | 18 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-silent-form-relay"></a>store | 2.03 MB | 2.03 MB | 2.03 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-silent-form-relay"></a>view-time | 99.7 ms | 99 ms | 100 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-silent-form-relay"></a>views-nullified | 0.319 | 0.317 | 0.32 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-silent-form-relay"></a>vote-bytes-view | 90 kB | 89.8 kB | 90.4 kB | mean | 3 |

<a id="t17-n25-f8-scene-starved-form-relay"></a>

## t = 17, n = 25, f = 8, scene = starved, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-starved-form-relay"></a>blocks | 72.3 | 69 | 75 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-starved-form-relay"></a>cert-bytes-view | 25.5 kB | 23.5 kB | 27.8 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-starved-form-relay"></a>cert-bytes-view-busiest | 45.7 kB | 42.1 kB | 49.5 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-starved-form-relay"></a>spread-longest | 184 ms | 182 ms | 185 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-starved-form-relay"></a>store | 1.93 MB | 1.89 MB | 1.97 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-starved-form-relay"></a>view-time | 138 ms | 133 ms | 143 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-starved-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-starved-form-relay"></a>vote-bytes-view | 148 kB | 148 kB | 149 kB | mean | 3 |

<a id="t17-n25-f8-scene-starved-far-form-relay"></a>

## t = 17, n = 25, f = 8, scene = starved-far, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-starved-far-form-relay"></a>blocks | 25 | 25 | 25 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-starved-far-form-relay"></a>cert-bytes-view | 15 kB | 14.9 kB | 15.1 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-starved-far-form-relay"></a>cert-bytes-view-busiest | 20.4 kB | 19.6 kB | 21.2 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-starved-far-form-relay"></a>spread-longest | 476 ms | 476 ms | 477 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-starved-far-form-relay"></a>store | 1.36 MB | 1.36 MB | 1.36 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-starved-far-form-relay"></a>view-time | 258 ms | 257 ms | 259 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-starved-far-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-starved-far-form-relay"></a>vote-bytes-view | 156 kB | 156 kB | 156 kB | mean | 3 |

<a id="t17-n25-f8-scene-starved-primed-form-relay"></a>

## t = 17, n = 25, f = 8, scene = starved-primed, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-starved-primed-form-relay"></a>blocks | 61.3 | 53 | 67 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-starved-primed-form-relay"></a>cert-bytes-view | 21.3 kB | 20.3 kB | 22.7 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-starved-primed-form-relay"></a>cert-bytes-view-busiest | 39.8 kB | 37.8 kB | 42.9 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-starved-primed-form-relay"></a>spread-longest | 409 ms | 407 ms | 412 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-starved-primed-form-relay"></a>store | 1.79 MB | 1.75 MB | 1.81 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-starved-primed-form-relay"></a>view-time | 167 ms | 149 ms | 192 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-starved-primed-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-starved-primed-form-relay"></a>vote-bytes-view | 131 kB | 130 kB | 132 kB | mean | 3 |

<a id="t17-n25-f8-scene-flood-narrow-form-relay-no-pace"></a>

## t = 17, n = 25, f = 8, scene = flood-narrow, form = relay-no-pace

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-flood-narrow-form-relay-no-pace"></a>blocks | 62 | 61 | 63 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-flood-narrow-form-relay-no-pace"></a>cert-bytes-view | 194 kB | 190 kB | 195 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-flood-narrow-form-relay-no-pace"></a>cert-bytes-view-busiest | 194 kB | 191 kB | 195 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-flood-narrow-form-relay-no-pace"></a>spread-longest | 20.9 ms | 18.1 ms | 22.6 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-flood-narrow-form-relay-no-pace"></a>store | 1.8 MB | 1.8 MB | 1.8 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-flood-narrow-form-relay-no-pace"></a>view-time | 112 ms | 110 ms | 112 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-flood-narrow-form-relay-no-pace"></a>views-nullified | 0.312 | 0.292 | 0.33 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-flood-narrow-form-relay-no-pace"></a>vote-bytes-view | 136 kB | 134 kB | 137 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-pace"></a>

## t = 17, n = 25, f = 8, scene = one-holder-flood-narrow, form = relay-no-pace

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-pace"></a>blocks | 52.7 | 52 | 53 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-pace"></a>cert-bytes-view | 243 kB | 242 kB | 245 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-pace"></a>cert-bytes-view-busiest | 504 kB | 497 kB | 513 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-pace"></a>spread-longest | 238 ms | 234 ms | 242 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-pace"></a>store | 1.54 MB | 1.47 MB | 1.63 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-pace"></a>view-time | 188 ms | 185 ms | 189 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-pace"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-pace"></a>vote-bytes-view | 160 kB | 159 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8-scene-flood-form-relay-no-price"></a>

## t = 17, n = 25, f = 8, scene = flood, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-flood-form-relay-no-price"></a>blocks | 68 | 68 | 68 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-flood-form-relay-no-price"></a>cert-bytes-view | 764 kB | 762 kB | 765 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-flood-form-relay-no-price"></a>cert-bytes-view-busiest | 765 kB | 762 kB | 768 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-flood-form-relay-no-price"></a>spread-longest | 18.6 ms | 16.5 ms | 20.6 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-flood-form-relay-no-price"></a>store | 2.01 MB | 1.97 MB | 2.03 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-flood-form-relay-no-price"></a>view-time | 100 ms | 100 ms | 101 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-flood-form-relay-no-price"></a>views-nullified | 0.321 | 0.32 | 0.323 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-flood-form-relay-no-price"></a>vote-bytes-view | 135 kB | 135 kB | 136 kB | mean | 3 |

<a id="t17-n25-f8-scene-flood-narrow-form-relay-no-price"></a>

## t = 17, n = 25, f = 8, scene = flood-narrow, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-flood-narrow-form-relay-no-price"></a>blocks | 62 | 61 | 63 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-flood-narrow-form-relay-no-price"></a>cert-bytes-view | 700 kB | 690 kB | 713 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-flood-narrow-form-relay-no-price"></a>cert-bytes-view-busiest | 700 kB | 690 kB | 714 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-flood-narrow-form-relay-no-price"></a>spread-longest | 21.6 ms | 19.2 ms | 24.7 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-flood-narrow-form-relay-no-price"></a>store | 1.8 MB | 1.8 MB | 1.8 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-flood-narrow-form-relay-no-price"></a>view-time | 112 ms | 110 ms | 114 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-flood-narrow-form-relay-no-price"></a>views-nullified | 0.308 | 0.284 | 0.33 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-flood-narrow-form-relay-no-price"></a>vote-bytes-view | 136 kB | 133 kB | 138 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-flood-form-relay-no-price"></a>

## t = 17, n = 25, f = 8, scene = one-holder-flood, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-flood-form-relay-no-price"></a>blocks | 60.3 | 59 | 62 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-flood-form-relay-no-price"></a>cert-bytes-view | 908 kB | 903 kB | 912 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-flood-form-relay-no-price"></a>cert-bytes-view-busiest | 1.03 MB | 1.02 MB | 1.03 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-flood-form-relay-no-price"></a>spread-longest | 201 ms | 194 ms | 208 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-flood-form-relay-no-price"></a>store | 1.63 MB | 1.58 MB | 1.73 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-flood-form-relay-no-price"></a>view-time | 165 ms | 161 ms | 167 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-flood-form-relay-no-price"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-flood-form-relay-no-price"></a>vote-bytes-view | 161 kB | 160 kB | 162 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-price"></a>

## t = 17, n = 25, f = 8, scene = one-holder-flood-narrow, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-price"></a>blocks | 52.7 | 52 | 53 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-price"></a>cert-bytes-view | 908 kB | 894 kB | 933 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-price"></a>cert-bytes-view-busiest | 1.03 MB | 1.02 MB | 1.05 MB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-price"></a>spread-longest | 291 ms | 280 ms | 301 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-price"></a>store | 1.55 MB | 1.47 MB | 1.69 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-price"></a>view-time | 189 ms | 185 ms | 192 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-price"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-flood-narrow-form-relay-no-price"></a>vote-bytes-view | 158 kB | 156 kB | 160 kB | mean | 3 |

<a id="t17-n25-f8-scene-one-holder-form-relay-whole"></a>

## t = 17, n = 25, f = 8, scene = one-holder, form = relay-whole

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t17-n25-f8-scene-one-holder-form-relay-whole"></a>blocks | 60.3 | 59 | 63 | mean | 3 |
| <a id="cert-bytes-view-t17-n25-f8-scene-one-holder-form-relay-whole"></a>cert-bytes-view | 20.6 kB | 18.9 kB | 22.4 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t17-n25-f8-scene-one-holder-form-relay-whole"></a>cert-bytes-view-busiest | 294 kB | 265 kB | 324 kB | mean | 3 |
| <a id="spread-longest-t17-n25-f8-scene-one-holder-form-relay-whole"></a>spread-longest | 196 ms | 193 ms | 201 ms | mean | 3 |
| <a id="store-t17-n25-f8-scene-one-holder-form-relay-whole"></a>store | 1.61 MB | 1.58 MB | 1.69 MB | mean | 3 |
| <a id="view-time-t17-n25-f8-scene-one-holder-form-relay-whole"></a>view-time | 167 ms | 161 ms | 169 ms | mean | 3 |
| <a id="views-nullified-t17-n25-f8-scene-one-holder-form-relay-whole"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t17-n25-f8-scene-one-holder-form-relay-whole"></a>vote-bytes-view | 161 kB | 161 kB | 161 kB | mean | 3 |

<a id="t17-n25-f8"></a>

## t = 17, n = 25, f = 8

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-announce-t17-n25-f8"></a>cpu-announce | 47.9 µs | 47.8 µs | 48.3 µs | median | 3968 |
| <a id="cpu-announce-and-pull-t17-n25-f8"></a>cpu-announce-and-pull | 151 µs | 150 µs | 155 µs | median | 992 |

<a id="t25-n37-f12-scene-calm-form-plain"></a>

## t = 25, n = 37, f = 12, scene = calm, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-calm-form-plain"></a>blocks | 67.3 | 67 | 68 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-calm-form-plain"></a>cert-bytes-view | 5.97 MB | 5.96 MB | 6 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-calm-form-plain"></a>cert-bytes-view-busiest | 5.97 MB | 5.96 MB | 6 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-calm-form-plain"></a>spread-longest | 14.3 ms | 9.9 ms | 19.9 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-calm-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-calm-form-plain"></a>view-time | 149 ms | 149 ms | 149 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-calm-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-calm-form-plain"></a>vote-bytes-view | 241 kB | 241 kB | 242 kB | mean | 3 |

<a id="t25-n37-f12-scene-flood-form-plain"></a>

## t = 25, n = 37, f = 12, scene = flood, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-flood-form-plain"></a>blocks | 50.7 | 50 | 51 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-flood-form-plain"></a>cert-bytes-view | 5 MB | 4.97 MB | 5.03 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-flood-form-plain"></a>cert-bytes-view-busiest | 5 MB | 4.97 MB | 5.03 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-flood-form-plain"></a>spread-longest | 36.5 ms | 33 ms | 43.3 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-flood-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-flood-form-plain"></a>view-time | 134 ms | 133 ms | 135 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-flood-form-plain"></a>views-nullified | 0.321 | 0.32 | 0.324 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-flood-form-plain"></a>vote-bytes-view | 202 kB | 200 kB | 204 kB | mean | 3 |

<a id="t25-n37-f12-scene-flood-narrow-form-plain"></a>

## t = 25, n = 37, f = 12, scene = flood-narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-flood-narrow-form-plain"></a>blocks | 13 | 12 | 14 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-flood-narrow-form-plain"></a>cert-bytes-view | 4.92 MB | 4.68 MB | 5.17 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-flood-narrow-form-plain"></a>cert-bytes-view-busiest | 4.92 MB | 4.68 MB | 5.17 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-flood-narrow-form-plain"></a>spread-longest | 25.5 ms | 20.3 ms | 28.8 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-flood-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-flood-narrow-form-plain"></a>view-time | 501 ms | 476 ms | 526 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-flood-narrow-form-plain"></a>views-nullified | 0.347 | 0.263 | 0.429 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-flood-narrow-form-plain"></a>vote-bytes-view | 197 kB | 184 kB | 209 kB | mean | 3 |

<a id="t25-n37-f12-scene-loss-form-plain"></a>

## t = 25, n = 37, f = 12, scene = loss, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-loss-form-plain"></a>blocks | 65.3 | 65 | 66 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-loss-form-plain"></a>cert-bytes-view | 5.94 MB | 5.91 MB | 5.96 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-loss-form-plain"></a>cert-bytes-view-busiest | 5.94 MB | 5.91 MB | 5.96 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-loss-form-plain"></a>spread-longest | 64.7 ms | 63.7 ms | 65.6 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-loss-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-loss-form-plain"></a>view-time | 152 ms | 152 ms | 154 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-loss-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-loss-form-plain"></a>vote-bytes-view | 240 kB | 239 kB | 241 kB | mean | 3 |

<a id="t25-n37-f12-scene-narrow-form-plain"></a>

## t = 25, n = 37, f = 12, scene = narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-narrow-form-plain"></a>blocks | 17 | 17 | 17 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-narrow-form-plain"></a>cert-bytes-view | 6.03 MB | 5.96 MB | 6.18 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-narrow-form-plain"></a>cert-bytes-view-busiest | 6.08 MB | 5.96 MB | 6.33 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-narrow-form-plain"></a>spread-longest | 11.6 ms | 10.8 ms | 13 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-narrow-form-plain"></a>view-time | 600 ms | 588 ms | 625 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-narrow-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-narrow-form-plain"></a>vote-bytes-view | 244 kB | 241 kB | 249 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-form-plain"></a>

## t = 25, n = 37, f = 12, scene = one-holder, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-form-plain"></a>blocks | 63 | 63 | 63 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-form-plain"></a>cert-bytes-view | 5.95 MB | 5.94 MB | 5.96 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-form-plain"></a>cert-bytes-view-busiest | 5.96 MB | 5.96 MB | 5.96 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-form-plain"></a>spread-longest | 93.3 ms | 92.2 ms | 95.4 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-form-plain"></a>view-time | 159 ms | 159 ms | 159 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-form-plain"></a>vote-bytes-view | 240 kB | 240 kB | 241 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-false-form-plain"></a>

## t = 25, n = 37, f = 12, scene = one-holder-false, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-false-form-plain"></a>blocks | 78 | 77 | 79 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-false-form-plain"></a>cert-bytes-view | 5.95 MB | 5.92 MB | 5.96 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-false-form-plain"></a>cert-bytes-view-busiest | 5.95 MB | 5.92 MB | 5.96 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-false-form-plain"></a>spread-longest | 97.5 ms | 96.7 ms | 98.2 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-false-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-false-form-plain"></a>view-time | 160 ms | 158 ms | 160 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-false-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-false-form-plain"></a>vote-bytes-view | 242 kB | 241 kB | 242 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-false-shown-form-plain"></a>

## t = 25, n = 37, f = 12, scene = one-holder-false-shown, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-false-shown-form-plain"></a>blocks | 77.7 | 77 | 78 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-false-shown-form-plain"></a>cert-bytes-view | 5.93 MB | 5.92 MB | 5.96 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-false-shown-form-plain"></a>cert-bytes-view-busiest | 5.93 MB | 5.92 MB | 5.96 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-false-shown-form-plain"></a>spread-longest | 99.1 ms | 96.6 ms | 101 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-false-shown-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-false-shown-form-plain"></a>view-time | 160 ms | 158 ms | 160 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-false-shown-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-false-shown-form-plain"></a>vote-bytes-view | 241 kB | 241 kB | 242 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-flood-form-plain"></a>

## t = 25, n = 37, f = 12, scene = one-holder-flood, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-flood-form-plain"></a>blocks | 63 | 63 | 63 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-flood-form-plain"></a>cert-bytes-view | 5.95 MB | 5.94 MB | 5.96 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-flood-form-plain"></a>cert-bytes-view-busiest | 5.96 MB | 5.96 MB | 5.96 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-flood-form-plain"></a>spread-longest | 93.3 ms | 92.2 ms | 95.4 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-flood-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-flood-form-plain"></a>view-time | 159 ms | 159 ms | 159 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-flood-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-flood-form-plain"></a>vote-bytes-view | 240 kB | 240 kB | 241 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-flood-narrow-form-plain"></a>

## t = 25, n = 37, f = 12, scene = one-holder-flood-narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-flood-narrow-form-plain"></a>blocks | 16 | 16 | 16 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-flood-narrow-form-plain"></a>cert-bytes-view | 5.99 MB | 5.78 MB | 6.24 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-flood-narrow-form-plain"></a>cert-bytes-view-busiest | 6.03 MB | 5.78 MB | 6.36 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-flood-narrow-form-plain"></a>spread-longest | 492 ms | 459 ms | 509 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-flood-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-flood-narrow-form-plain"></a>view-time | 627 ms | 588 ms | 667 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-flood-narrow-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-flood-narrow-form-plain"></a>vote-bytes-view | 243 kB | 237 kB | 254 kB | mean | 3 |

<a id="t25-n37-f12-scene-regions-form-plain"></a>

## t = 25, n = 37, f = 12, scene = regions, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-regions-form-plain"></a>blocks | 62.7 | 61 | 64 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-regions-form-plain"></a>cert-bytes-view | 5.96 MB | 5.95 MB | 5.97 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-regions-form-plain"></a>cert-bytes-view-busiest | 5.98 MB | 5.96 MB | 6.01 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-regions-form-plain"></a>spread-longest | 108 ms | 107 ms | 108 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-regions-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-regions-form-plain"></a>view-time | 160 ms | 156 ms | 164 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-regions-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-regions-form-plain"></a>vote-bytes-view | 241 kB | 240 kB | 242 kB | mean | 3 |

<a id="t25-n37-f12-scene-silent-form-plain"></a>

## t = 25, n = 37, f = 12, scene = silent, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-silent-form-plain"></a>blocks | 55 | 54 | 56 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-silent-form-plain"></a>cert-bytes-view | 3.31 MB | 3.25 MB | 3.34 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-silent-form-plain"></a>cert-bytes-view-busiest | 3.32 MB | 3.26 MB | 3.34 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-silent-form-plain"></a>spread-longest | 24.7 ms | 23.7 ms | 26.2 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-silent-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-silent-form-plain"></a>view-time | 121 ms | 119 ms | 122 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-silent-form-plain"></a>views-nullified | 0.335 | 0.317 | 0.345 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-silent-form-plain"></a>vote-bytes-view | 134 kB | 132 kB | 135 kB | mean | 3 |

<a id="t25-n37-f12-scene-starved-form-plain"></a>

## t = 25, n = 37, f = 12, scene = starved, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-starved-form-plain"></a>blocks | 73 | 73 | 73 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-starved-form-plain"></a>cert-bytes-view | 5.96 MB | 5.95 MB | 5.96 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-starved-form-plain"></a>cert-bytes-view-busiest | 5.96 MB | 5.96 MB | 5.96 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-starved-form-plain"></a>spread-longest | 70.9 ms | 70 ms | 72.4 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-starved-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-starved-form-plain"></a>view-time | 137 ms | 137 ms | 137 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-starved-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-starved-form-plain"></a>vote-bytes-view | 222 kB | 222 kB | 222 kB | mean | 3 |

<a id="t25-n37-f12-scene-starved-far-form-plain"></a>

## t = 25, n = 37, f = 12, scene = starved-far, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-starved-far-form-plain"></a>blocks | 37 | 37 | 37 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-starved-far-form-plain"></a>cert-bytes-view | 5.96 MB | 5.96 MB | 5.96 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-starved-far-form-plain"></a>cert-bytes-view-busiest | 5.96 MB | 5.96 MB | 5.96 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-starved-far-form-plain"></a>spread-longest | 169 ms | 167 ms | 170 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-starved-far-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-starved-far-form-plain"></a>view-time | 263 ms | 262 ms | 264 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-starved-far-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-starved-far-form-plain"></a>vote-bytes-view | 236 kB | 236 kB | 236 kB | mean | 3 |

<a id="t25-n37-f12-scene-starved-primed-form-plain"></a>

## t = 25, n = 37, f = 12, scene = starved-primed, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-starved-primed-form-plain"></a>blocks | 73 | 73 | 73 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-starved-primed-form-plain"></a>cert-bytes-view | 5.96 MB | 5.95 MB | 5.96 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-starved-primed-form-plain"></a>cert-bytes-view-busiest | 5.96 MB | 5.96 MB | 5.96 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-starved-primed-form-plain"></a>spread-longest | 70.9 ms | 70 ms | 72.4 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-starved-primed-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-starved-primed-form-plain"></a>view-time | 137 ms | 137 ms | 137 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-starved-primed-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-starved-primed-form-plain"></a>vote-bytes-view | 222 kB | 222 kB | 222 kB | mean | 3 |

<a id="t25-n37-f12-scene-calm-form-relay"></a>

## t = 25, n = 37, f = 12, scene = calm, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-calm-form-relay"></a>blocks | 91 | 91 | 91 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-calm-form-relay"></a>cert-bytes-view | 5.44 kB | 5.44 kB | 5.44 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-calm-form-relay"></a>cert-bytes-view-busiest | 5.44 kB | 5.44 kB | 5.44 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-calm-form-relay"></a>spread-longest | 6.64 ms | 6.48 ms | 6.96 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-calm-form-relay"></a>store | 3.07 MB | 3.07 MB | 3.07 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-calm-form-relay"></a>view-time | 109 ms | 109 ms | 109 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-calm-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-calm-form-relay"></a>vote-bytes-view | 240 kB | 239 kB | 240 kB | mean | 3 |

<a id="t25-n37-f12-scene-flood-form-relay"></a>

## t = 25, n = 37, f = 12, scene = flood, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-flood-form-relay"></a>blocks | 67.3 | 67 | 68 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-flood-form-relay"></a>cert-bytes-view | 279 kB | 276 kB | 285 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-flood-form-relay"></a>cert-bytes-view-busiest | 280 kB | 276 kB | 286 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-flood-form-relay"></a>spread-longest | 19.8 ms | 16.3 ms | 22.4 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-flood-form-relay"></a>store | 2.9 MB | 2.9 MB | 2.9 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-flood-form-relay"></a>view-time | 101 ms | 101 ms | 101 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-flood-form-relay"></a>views-nullified | 0.323 | 0.323 | 0.323 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-flood-form-relay"></a>vote-bytes-view | 201 kB | 200 kB | 202 kB | mean | 3 |

<a id="t25-n37-f12-scene-flood-narrow-form-relay"></a>

## t = 25, n = 37, f = 12, scene = flood-narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-flood-narrow-form-relay"></a>blocks | 58.7 | 58 | 59 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-flood-narrow-form-relay"></a>cert-bytes-view | 277 kB | 275 kB | 279 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-flood-narrow-form-relay"></a>cert-bytes-view-busiest | 278 kB | 277 kB | 279 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-flood-narrow-form-relay"></a>spread-longest | 28.2 ms | 22.3 ms | 33.3 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-flood-narrow-form-relay"></a>store | 2.57 MB | 2.57 MB | 2.57 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-flood-narrow-form-relay"></a>view-time | 114 ms | 112 ms | 115 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-flood-narrow-form-relay"></a>views-nullified | 0.333 | 0.33 | 0.337 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-flood-narrow-form-relay"></a>vote-bytes-view | 200 kB | 200 kB | 200 kB | mean | 3 |

<a id="t25-n37-f12-scene-loss-form-relay"></a>

## t = 25, n = 37, f = 12, scene = loss, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-loss-form-relay"></a>blocks | 83 | 81 | 85 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-loss-form-relay"></a>cert-bytes-view | 6.57 kB | 6.52 kB | 6.6 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-loss-form-relay"></a>cert-bytes-view-busiest | 7.13 kB | 7.06 kB | 7.2 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-loss-form-relay"></a>spread-longest | 171 ms | 170 ms | 171 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-loss-form-relay"></a>store | 3.23 MB | 3.23 MB | 3.23 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-loss-form-relay"></a>view-time | 120 ms | 116 ms | 122 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-loss-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-loss-form-relay"></a>vote-bytes-view | 228 kB | 228 kB | 229 kB | mean | 3 |

<a id="t25-n37-f12-scene-narrow-form-relay"></a>

## t = 25, n = 37, f = 12, scene = narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-narrow-form-relay"></a>blocks | 80.7 | 80 | 81 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-narrow-form-relay"></a>cert-bytes-view | 5.47 kB | 5.44 kB | 5.51 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-narrow-form-relay"></a>cert-bytes-view-busiest | 5.47 kB | 5.44 kB | 5.51 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-narrow-form-relay"></a>spread-longest | 13.6 ms | 12.9 ms | 14.9 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-narrow-form-relay"></a>store | 2.74 MB | 2.74 MB | 2.74 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-narrow-form-relay"></a>view-time | 124 ms | 123 ms | 125 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-narrow-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-narrow-form-relay"></a>vote-bytes-view | 241 kB | 239 kB | 242 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-form-relay"></a>

## t = 25, n = 37, f = 12, scene = one-holder, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-form-relay"></a>blocks | 59 | 58 | 60 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-form-relay"></a>cert-bytes-view | 17.6 kB | 16.9 kB | 18.8 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-form-relay"></a>cert-bytes-view-busiest | 309 kB | 290 kB | 336 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-form-relay"></a>spread-longest | 199 ms | 197 ms | 203 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-form-relay"></a>store | 2.41 MB | 2.32 MB | 2.49 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-form-relay"></a>view-time | 169 ms | 164 ms | 172 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-form-relay"></a>vote-bytes-view | 241 kB | 239 kB | 242 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-false-form-relay"></a>

## t = 25, n = 37, f = 12, scene = one-holder-false, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-false-form-relay"></a>blocks | 71.3 | 71 | 72 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-false-form-relay"></a>cert-bytes-view | 209 kB | 208 kB | 212 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-false-form-relay"></a>cert-bytes-view-busiest | 843 kB | 809 kB | 869 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-false-form-relay"></a>spread-longest | 523 ms | 366 ms | 638 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-false-form-relay"></a>store | 2.41 MB | 2.32 MB | 2.49 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-false-form-relay"></a>view-time | 175 ms | 174 ms | 176 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-false-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-false-form-relay"></a>vote-bytes-view | 241 kB | 241 kB | 242 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-false-shown-form-relay"></a>

## t = 25, n = 37, f = 12, scene = one-holder-false-shown, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-false-shown-form-relay"></a>blocks | 69.3 | 68 | 70 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-false-shown-form-relay"></a>cert-bytes-view | 8.26 kB | 8.04 kB | 8.48 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-false-shown-form-relay"></a>cert-bytes-view-busiest | 55.2 kB | 50 kB | 65.3 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-false-shown-form-relay"></a>spread-longest | 568 ms | 366 ms | 766 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-false-shown-form-relay"></a>store | 2.37 MB | 2.32 MB | 2.41 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-false-shown-form-relay"></a>view-time | 179 ms | 176 ms | 184 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-false-shown-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-false-shown-form-relay"></a>vote-bytes-view | 241 kB | 239 kB | 242 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-flood-form-relay"></a>

## t = 25, n = 37, f = 12, scene = one-holder-flood, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-flood-form-relay"></a>blocks | 59 | 58 | 60 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-flood-form-relay"></a>cert-bytes-view | 367 kB | 364 kB | 369 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-flood-form-relay"></a>cert-bytes-view-busiest | 973 kB | 954 kB | 1.01 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-flood-form-relay"></a>spread-longest | 204 ms | 203 ms | 205 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-flood-form-relay"></a>store | 2.41 MB | 2.32 MB | 2.49 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-flood-form-relay"></a>view-time | 169 ms | 167 ms | 169 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-flood-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-flood-form-relay"></a>vote-bytes-view | 241 kB | 240 kB | 241 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-flood-narrow-form-relay"></a>

## t = 25, n = 37, f = 12, scene = one-holder-flood-narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-flood-narrow-form-relay"></a>blocks | 42.7 | 42 | 43 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-flood-narrow-form-relay"></a>cert-bytes-view | 492 kB | 490 kB | 493 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-flood-narrow-form-relay"></a>cert-bytes-view-busiest | 978 kB | 961 kB | 994 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-flood-narrow-form-relay"></a>spread-longest | 429 ms | 415 ms | 450 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-flood-narrow-form-relay"></a>store | 2.05 MB | 1.99 MB | 2.15 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-flood-narrow-form-relay"></a>view-time | 236 ms | 233 ms | 238 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-flood-narrow-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-flood-narrow-form-relay"></a>vote-bytes-view | 225 kB | 225 kB | 227 kB | mean | 3 |

<a id="t25-n37-f12-scene-regions-form-relay"></a>

## t = 25, n = 37, f = 12, scene = regions, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-regions-form-relay"></a>blocks | 80 | 78 | 82 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-regions-form-relay"></a>cert-bytes-view | 5.5 kB | 5.48 kB | 5.52 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-regions-form-relay"></a>cert-bytes-view-busiest | 5.52 kB | 5.51 kB | 5.54 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-regions-form-relay"></a>spread-longest | 108 ms | 108 ms | 108 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-regions-form-relay"></a>store | 3.04 MB | 2.9 MB | 3.26 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-regions-form-relay"></a>view-time | 126 ms | 123 ms | 128 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-regions-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-regions-form-relay"></a>vote-bytes-view | 242 kB | 241 kB | 244 kB | mean | 3 |

<a id="t25-n37-f12-scene-silent-form-relay"></a>

## t = 25, n = 37, f = 12, scene = silent, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-silent-form-relay"></a>blocks | 67.3 | 67 | 68 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-silent-form-relay"></a>cert-bytes-view | 2.81 kB | 2.8 kB | 2.82 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-silent-form-relay"></a>cert-bytes-view-busiest | 2.82 kB | 2.8 kB | 2.83 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-silent-form-relay"></a>spread-longest | 18.9 ms | 17 ms | 20.9 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-silent-form-relay"></a>store | 2.9 MB | 2.9 MB | 2.9 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-silent-form-relay"></a>view-time | 101 ms | 101 ms | 102 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-silent-form-relay"></a>views-nullified | 0.324 | 0.323 | 0.327 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-silent-form-relay"></a>vote-bytes-view | 134 kB | 134 kB | 135 kB | mean | 3 |

<a id="t25-n37-f12-scene-starved-form-relay"></a>

## t = 25, n = 37, f = 12, scene = starved, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-starved-form-relay"></a>blocks | 74.3 | 73 | 77 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-starved-form-relay"></a>cert-bytes-view | 40.2 kB | 38.8 kB | 41.2 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-starved-form-relay"></a>cert-bytes-view-busiest | 73.5 kB | 71 kB | 75.2 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-starved-form-relay"></a>spread-longest | 184 ms | 183 ms | 184 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-starved-form-relay"></a>store | 2.87 MB | 2.74 MB | 3.02 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-starved-form-relay"></a>view-time | 134 ms | 130 ms | 137 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-starved-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-starved-form-relay"></a>vote-bytes-view | 221 kB | 220 kB | 222 kB | mean | 3 |

<a id="t25-n37-f12-scene-starved-far-form-relay"></a>

## t = 25, n = 37, f = 12, scene = starved-far, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-starved-far-form-relay"></a>blocks | 37 | 37 | 37 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-starved-far-form-relay"></a>cert-bytes-view | 16.8 kB | 16.6 kB | 17.2 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-starved-far-form-relay"></a>cert-bytes-view-busiest | 24.8 kB | 23.9 kB | 25.7 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-starved-far-form-relay"></a>spread-longest | 477 ms | 474 ms | 478 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-starved-far-form-relay"></a>store | 2.44 MB | 2.44 MB | 2.44 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-starved-far-form-relay"></a>view-time | 254 ms | 253 ms | 255 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-starved-far-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-starved-far-form-relay"></a>vote-bytes-view | 236 kB | 236 kB | 236 kB | mean | 3 |

<a id="t25-n37-f12-scene-starved-primed-form-relay"></a>

## t = 25, n = 37, f = 12, scene = starved-primed, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-starved-primed-form-relay"></a>blocks | 62 | 56 | 69 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-starved-primed-form-relay"></a>cert-bytes-view | 31.9 kB | 29.6 kB | 35.4 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-starved-primed-form-relay"></a>cert-bytes-view-busiest | 61.1 kB | 56.5 kB | 67.2 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-starved-primed-form-relay"></a>spread-longest | 413 ms | 409 ms | 416 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-starved-primed-form-relay"></a>store | 2.54 MB | 2.48 MB | 2.66 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-starved-primed-form-relay"></a>view-time | 162 ms | 147 ms | 175 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-starved-primed-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-starved-primed-form-relay"></a>vote-bytes-view | 195 kB | 191 kB | 197 kB | mean | 3 |

<a id="t25-n37-f12-scene-flood-narrow-form-relay-no-pace"></a>

## t = 25, n = 37, f = 12, scene = flood-narrow, form = relay-no-pace

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-flood-narrow-form-relay-no-pace"></a>blocks | 53.3 | 53 | 54 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-flood-narrow-form-relay-no-pace"></a>cert-bytes-view | 281 kB | 274 kB | 290 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-flood-narrow-form-relay-no-pace"></a>cert-bytes-view-busiest | 282 kB | 274 kB | 290 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-flood-narrow-form-relay-no-pace"></a>spread-longest | 26.6 ms | 23.6 ms | 31.3 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-flood-narrow-form-relay-no-pace"></a>store | 2.4 MB | 2.4 MB | 2.4 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-flood-narrow-form-relay-no-pace"></a>view-time | 124 ms | 123 ms | 125 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-flood-narrow-form-relay-no-pace"></a>views-nullified | 0.34 | 0.325 | 0.358 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-flood-narrow-form-relay-no-pace"></a>vote-bytes-view | 200 kB | 197 kB | 201 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-pace"></a>

## t = 25, n = 37, f = 12, scene = one-holder-flood-narrow, form = relay-no-pace

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-pace"></a>blocks | 42.3 | 42 | 43 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-pace"></a>cert-bytes-view | 408 kB | 400 kB | 413 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-pace"></a>cert-bytes-view-busiest | 1.17 MB | 1.15 MB | 1.21 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-pace"></a>spread-longest | 391 ms | 387 ms | 395 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-pace"></a>store | 2.05 MB | 1.99 MB | 2.16 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-pace"></a>view-time | 234 ms | 233 ms | 238 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-pace"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-pace"></a>vote-bytes-view | 240 kB | 238 kB | 242 kB | mean | 3 |

<a id="t25-n37-f12-scene-flood-form-relay-no-price"></a>

## t = 25, n = 37, f = 12, scene = flood, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-flood-form-relay-no-price"></a>blocks | 67.3 | 67 | 68 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-flood-form-relay-no-price"></a>cert-bytes-view | 1.67 MB | 1.66 MB | 1.68 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-flood-form-relay-no-price"></a>cert-bytes-view-busiest | 1.67 MB | 1.66 MB | 1.68 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-flood-form-relay-no-price"></a>spread-longest | 18 ms | 17.6 ms | 18.4 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-flood-form-relay-no-price"></a>store | 2.9 MB | 2.9 MB | 2.9 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-flood-form-relay-no-price"></a>view-time | 101 ms | 101 ms | 102 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-flood-form-relay-no-price"></a>views-nullified | 0.321 | 0.316 | 0.323 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-flood-form-relay-no-price"></a>vote-bytes-view | 202 kB | 201 kB | 202 kB | mean | 3 |

<a id="t25-n37-f12-scene-flood-narrow-form-relay-no-price"></a>

## t = 25, n = 37, f = 12, scene = flood-narrow, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-flood-narrow-form-relay-no-price"></a>blocks | 57.3 | 57 | 58 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-flood-narrow-form-relay-no-price"></a>cert-bytes-view | 740 kB | 731 kB | 749 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-flood-narrow-form-relay-no-price"></a>cert-bytes-view-busiest | 741 kB | 732 kB | 749 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-flood-narrow-form-relay-no-price"></a>spread-longest | 23.5 ms | 22.5 ms | 25.4 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-flood-narrow-form-relay-no-price"></a>store | 2.5 MB | 2.48 MB | 2.55 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-flood-narrow-form-relay-no-price"></a>view-time | 118 ms | 116 ms | 119 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-flood-narrow-form-relay-no-price"></a>views-nullified | 0.325 | 0.31 | 0.337 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-flood-narrow-form-relay-no-price"></a>vote-bytes-view | 201 kB | 200 kB | 203 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-flood-form-relay-no-price"></a>

## t = 25, n = 37, f = 12, scene = one-holder-flood, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-flood-form-relay-no-price"></a>blocks | 59 | 58 | 60 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-flood-form-relay-no-price"></a>cert-bytes-view | 1.99 MB | 1.98 MB | 2 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-flood-form-relay-no-price"></a>cert-bytes-view-busiest | 2.27 MB | 2.26 MB | 2.28 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-flood-form-relay-no-price"></a>spread-longest | 197 ms | 197 ms | 198 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-flood-form-relay-no-price"></a>store | 2.4 MB | 2.32 MB | 2.48 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-flood-form-relay-no-price"></a>view-time | 168 ms | 167 ms | 169 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-flood-form-relay-no-price"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-flood-form-relay-no-price"></a>vote-bytes-view | 239 kB | 237 kB | 241 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-price"></a>

## t = 25, n = 37, f = 12, scene = one-holder-flood-narrow, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-price"></a>blocks | 43.7 | 43 | 45 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-price"></a>cert-bytes-view | 1.42 MB | 1.39 MB | 1.45 MB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-price"></a>cert-bytes-view-busiest | 1.43 MB | 1.4 MB | 1.46 MB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-price"></a>spread-longest | 423 ms | 413 ms | 432 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-price"></a>store | 2.05 MB | 1.99 MB | 2.15 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-price"></a>view-time | 227 ms | 222 ms | 233 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-price"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-flood-narrow-form-relay-no-price"></a>vote-bytes-view | 227 kB | 226 kB | 229 kB | mean | 3 |

<a id="t25-n37-f12-scene-one-holder-form-relay-whole"></a>

## t = 25, n = 37, f = 12, scene = one-holder, form = relay-whole

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t25-n37-f12-scene-one-holder-form-relay-whole"></a>blocks | 59 | 59 | 59 | mean | 3 |
| <a id="cert-bytes-view-t25-n37-f12-scene-one-holder-form-relay-whole"></a>cert-bytes-view | 31.3 kB | 30.9 kB | 32.3 kB | mean | 3 |
| <a id="cert-bytes-view-busiest-t25-n37-f12-scene-one-holder-form-relay-whole"></a>cert-bytes-view-busiest | 657 kB | 645 kB | 681 kB | mean | 3 |
| <a id="spread-longest-t25-n37-f12-scene-one-holder-form-relay-whole"></a>spread-longest | 203 ms | 202 ms | 205 ms | mean | 3 |
| <a id="store-t25-n37-f12-scene-one-holder-form-relay-whole"></a>store | 2.37 MB | 2.32 MB | 2.4 MB | mean | 3 |
| <a id="view-time-t25-n37-f12-scene-one-holder-form-relay-whole"></a>view-time | 169 ms | 169 ms | 169 ms | mean | 3 |
| <a id="views-nullified-t25-n37-f12-scene-one-holder-form-relay-whole"></a>views-nullified | 0 | 0 | 0 | mean | 3 |
| <a id="vote-bytes-view-t25-n37-f12-scene-one-holder-form-relay-whole"></a>vote-bytes-view | 241 kB | 241 kB | 242 kB | mean | 3 |

<a id="t25-n37-f12"></a>

## t = 25, n = 37, f = 12

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-announce-t25-n37-f12"></a>cpu-announce | 66.3 µs | 65 µs | 66.9 µs | median | 3968 |
| <a id="cpu-announce-and-pull-t25-n37-f12"></a>cpu-announce-and-pull | 209 µs | 204 µs | 210 µs | median | 992 |

<a id="t43-n64-f21-scene-calm-form-plain"></a>

## t = 43, n = 64, f = 21, scene = calm, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-calm-form-plain"></a>blocks | 28 | 28 | 28 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-calm-form-plain"></a>cert-bytes-view | 17.6 MB | 17.6 MB | 17.6 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-calm-form-plain"></a>cert-bytes-view-busiest | 17.6 MB | 17.6 MB | 17.6 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-calm-form-plain"></a>spread-longest | 6.64 ms | 6.64 ms | 6.64 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-calm-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-calm-form-plain"></a>view-time | 241 ms | 241 ms | 241 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-calm-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-calm-form-plain"></a>vote-bytes-view | 414 kB | 414 kB | 414 kB | mean | 1 |

<a id="t43-n64-f21-scene-flood-form-plain"></a>

## t = 43, n = 64, f = 21, scene = flood, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-flood-form-plain"></a>blocks | 21 | 21 | 21 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-flood-form-plain"></a>cert-bytes-view | 14.5 MB | 14.5 MB | 14.5 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-flood-form-plain"></a>cert-bytes-view-busiest | 14.5 MB | 14.5 MB | 14.5 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-flood-form-plain"></a>spread-longest | 77.8 ms | 77.8 ms | 77.8 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-flood-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-flood-form-plain"></a>view-time | 206 ms | 206 ms | 206 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-flood-form-plain"></a>views-nullified | 0.382 | 0.382 | 0.382 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-flood-form-plain"></a>vote-bytes-view | 340 kB | 340 kB | 340 kB | mean | 1 |

<a id="t43-n64-f21-scene-flood-narrow-form-plain"></a>

## t = 43, n = 64, f = 21, scene = flood-narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-flood-narrow-form-plain"></a>blocks | 1 | 1 | 1 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-flood-narrow-form-plain"></a>cert-bytes-view | 12 MB | 12 MB | 12 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-flood-narrow-form-plain"></a>cert-bytes-view-busiest | 13.4 MB | 13.4 MB | 13.4 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-flood-narrow-form-plain"></a>spread-longest | 25.3 ms | 25.3 ms | 25.3 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-flood-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-flood-narrow-form-plain"></a>view-time | 1.17 s | 1.17 s | 1.17 s | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-flood-narrow-form-plain"></a>views-nullified | 0.667 | 0.667 | 0.667 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-flood-narrow-form-plain"></a>vote-bytes-view | 321 kB | 321 kB | 321 kB | mean | 1 |

<a id="t43-n64-f21-scene-loss-form-plain"></a>

## t = 43, n = 64, f = 21, scene = loss, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-loss-form-plain"></a>blocks | 28 | 28 | 28 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-loss-form-plain"></a>cert-bytes-view | 17.9 MB | 17.9 MB | 17.9 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-loss-form-plain"></a>cert-bytes-view-busiest | 17.9 MB | 17.9 MB | 17.9 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-loss-form-plain"></a>spread-longest | 107 ms | 107 ms | 107 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-loss-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-loss-form-plain"></a>view-time | 250 ms | 250 ms | 250 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-loss-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-loss-form-plain"></a>vote-bytes-view | 421 kB | 421 kB | 421 kB | mean | 1 |

<a id="t43-n64-f21-scene-narrow-form-plain"></a>

## t = 43, n = 64, f = 21, scene = narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-narrow-form-plain"></a>blocks | 2 | 2 | 2 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-narrow-form-plain"></a>cert-bytes-view | 14.7 MB | 14.7 MB | 14.7 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-narrow-form-plain"></a>cert-bytes-view-busiest | 16.1 MB | 16.1 MB | 16.1 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-narrow-form-plain"></a>spread-longest | 18.8 ms | 18.8 ms | 18.8 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-narrow-form-plain"></a>view-time | 1.4 s | 1.4 s | 1.4 s | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-narrow-form-plain"></a>views-nullified | 0.2 | 0.2 | 0.2 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-narrow-form-plain"></a>vote-bytes-view | 463 kB | 463 kB | 463 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-form-plain"></a>

## t = 43, n = 64, f = 21, scene = one-holder, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-form-plain"></a>blocks | 26 | 26 | 26 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-form-plain"></a>cert-bytes-view | 17.7 MB | 17.7 MB | 17.7 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-form-plain"></a>cert-bytes-view-busiest | 17.9 MB | 17.9 MB | 17.9 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-form-plain"></a>spread-longest | 188 ms | 188 ms | 188 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-form-plain"></a>view-time | 259 ms | 259 ms | 259 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-form-plain"></a>vote-bytes-view | 417 kB | 417 kB | 417 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-false-form-plain"></a>

## t = 43, n = 64, f = 21, scene = one-holder-false, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-false-form-plain"></a>blocks | 36 | 36 | 36 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-false-form-plain"></a>cert-bytes-view | 17.7 MB | 17.7 MB | 17.7 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-false-form-plain"></a>cert-bytes-view-busiest | 17.7 MB | 17.7 MB | 17.7 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-false-form-plain"></a>spread-longest | 186 ms | 186 ms | 186 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-false-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-false-form-plain"></a>view-time | 257 ms | 257 ms | 257 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-false-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-false-form-plain"></a>vote-bytes-view | 422 kB | 422 kB | 422 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-false-shown-form-plain"></a>

## t = 43, n = 64, f = 21, scene = one-holder-false-shown, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-false-shown-form-plain"></a>blocks | 36 | 36 | 36 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-false-shown-form-plain"></a>cert-bytes-view | 18 MB | 18 MB | 18 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-false-shown-form-plain"></a>cert-bytes-view-busiest | 18.2 MB | 18.2 MB | 18.2 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-false-shown-form-plain"></a>spread-longest | 185 ms | 185 ms | 185 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-false-shown-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-false-shown-form-plain"></a>view-time | 264 ms | 264 ms | 264 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-false-shown-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-false-shown-form-plain"></a>vote-bytes-view | 425 kB | 425 kB | 425 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-flood-form-plain"></a>

## t = 43, n = 64, f = 21, scene = one-holder-flood, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-flood-form-plain"></a>blocks | 26 | 26 | 26 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-flood-form-plain"></a>cert-bytes-view | 17.7 MB | 17.7 MB | 17.7 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-flood-form-plain"></a>cert-bytes-view-busiest | 17.9 MB | 17.9 MB | 17.9 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-flood-form-plain"></a>spread-longest | 188 ms | 188 ms | 188 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-flood-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-flood-form-plain"></a>view-time | 259 ms | 259 ms | 259 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-flood-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-flood-form-plain"></a>vote-bytes-view | 417 kB | 417 kB | 417 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-flood-narrow-form-plain"></a>

## t = 43, n = 64, f = 21, scene = one-holder-flood-narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-flood-narrow-form-plain"></a>blocks | 1 | 1 | 1 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-flood-narrow-form-plain"></a>cert-bytes-view | 18.1 MB | 18.1 MB | 18.1 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-flood-narrow-form-plain"></a>cert-bytes-view-busiest | 20.2 MB | 20.2 MB | 20.2 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-flood-narrow-form-plain"></a>spread-longest | 1.33 s | 1.33 s | 1.33 s | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-flood-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-flood-narrow-form-plain"></a>view-time | 1.75 s | 1.75 s | 1.75 s | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-flood-narrow-form-plain"></a>views-nullified | 0.5 | 0.5 | 0.5 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-flood-narrow-form-plain"></a>vote-bytes-view | 420 kB | 420 kB | 420 kB | mean | 1 |

<a id="t43-n64-f21-scene-regions-form-plain"></a>

## t = 43, n = 64, f = 21, scene = regions, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-regions-form-plain"></a>blocks | 27 | 27 | 27 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-regions-form-plain"></a>cert-bytes-view | 17.7 MB | 17.7 MB | 17.7 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-regions-form-plain"></a>cert-bytes-view-busiest | 17.9 MB | 17.9 MB | 17.9 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-regions-form-plain"></a>spread-longest | 107 ms | 107 ms | 107 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-regions-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-regions-form-plain"></a>view-time | 259 ms | 259 ms | 259 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-regions-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-regions-form-plain"></a>vote-bytes-view | 416 kB | 416 kB | 416 kB | mean | 1 |

<a id="t43-n64-f21-scene-silent-form-plain"></a>

## t = 43, n = 64, f = 21, scene = silent, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-silent-form-plain"></a>blocks | 28 | 28 | 28 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-silent-form-plain"></a>cert-bytes-view | 10.1 MB | 10.1 MB | 10.1 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-silent-form-plain"></a>cert-bytes-view-busiest | 10.1 MB | 10.1 MB | 10.1 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-silent-form-plain"></a>spread-longest | 19.5 ms | 19.5 ms | 19.5 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-silent-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-silent-form-plain"></a>view-time | 171 ms | 171 ms | 171 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-silent-form-plain"></a>views-nullified | 0.317 | 0.317 | 0.317 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-silent-form-plain"></a>vote-bytes-view | 236 kB | 236 kB | 236 kB | mean | 1 |

<a id="t43-n64-f21-scene-starved-form-plain"></a>

## t = 43, n = 64, f = 21, scene = starved, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-starved-form-plain"></a>blocks | 31 | 31 | 31 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-starved-form-plain"></a>cert-bytes-view | 18.2 MB | 18.2 MB | 18.2 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-starved-form-plain"></a>cert-bytes-view-busiest | 18.5 MB | 18.5 MB | 18.5 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-starved-form-plain"></a>spread-longest | 178 ms | 178 ms | 178 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-starved-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-starved-form-plain"></a>view-time | 226 ms | 226 ms | 226 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-starved-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-starved-form-plain"></a>vote-bytes-view | 388 kB | 388 kB | 388 kB | mean | 1 |

<a id="t43-n64-f21-scene-starved-far-form-plain"></a>

## t = 43, n = 64, f = 21, scene = starved-far, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-starved-far-form-plain"></a>blocks | 64 | 64 | 64 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-starved-far-form-plain"></a>cert-bytes-view | 17.9 MB | 17.9 MB | 17.9 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-starved-far-form-plain"></a>cert-bytes-view-busiest | 17.9 MB | 17.9 MB | 17.9 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-starved-far-form-plain"></a>spread-longest | 306 ms | 306 ms | 306 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-starved-far-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-starved-far-form-plain"></a>view-time | 331 ms | 331 ms | 331 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-starved-far-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-starved-far-form-plain"></a>vote-bytes-view | 417 kB | 417 kB | 417 kB | mean | 1 |

<a id="t43-n64-f21-scene-starved-primed-form-plain"></a>

## t = 43, n = 64, f = 21, scene = starved-primed, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-starved-primed-form-plain"></a>blocks | 31 | 31 | 31 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-starved-primed-form-plain"></a>cert-bytes-view | 18.2 MB | 18.2 MB | 18.2 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-starved-primed-form-plain"></a>cert-bytes-view-busiest | 18.5 MB | 18.5 MB | 18.5 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-starved-primed-form-plain"></a>spread-longest | 178 ms | 178 ms | 178 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-starved-primed-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-starved-primed-form-plain"></a>view-time | 226 ms | 226 ms | 226 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-starved-primed-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-starved-primed-form-plain"></a>vote-bytes-view | 388 kB | 388 kB | 388 kB | mean | 1 |

<a id="t43-n64-f21-scene-calm-form-relay"></a>

## t = 43, n = 64, f = 21, scene = calm, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-calm-form-relay"></a>blocks | 63 | 63 | 63 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-calm-form-relay"></a>cert-bytes-view | 9.95 kB | 9.95 kB | 9.95 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-calm-form-relay"></a>cert-bytes-view-busiest | 9.95 kB | 9.95 kB | 9.95 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-calm-form-relay"></a>spread-longest | 5.4 ms | 5.4 ms | 5.4 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-calm-form-relay"></a>store | 5.27 MB | 5.27 MB | 5.27 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-calm-form-relay"></a>view-time | 111 ms | 111 ms | 111 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-calm-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-calm-form-relay"></a>vote-bytes-view | 422 kB | 422 kB | 422 kB | mean | 1 |

<a id="t43-n64-f21-scene-flood-form-relay"></a>

## t = 43, n = 64, f = 21, scene = flood, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-flood-form-relay"></a>blocks | 45 | 45 | 45 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-flood-form-relay"></a>cert-bytes-view | 492 kB | 492 kB | 492 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-flood-form-relay"></a>cert-bytes-view-busiest | 492 kB | 492 kB | 492 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-flood-form-relay"></a>spread-longest | 19.5 ms | 19.5 ms | 19.5 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-flood-form-relay"></a>store | 4.85 MB | 4.85 MB | 4.85 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-flood-form-relay"></a>view-time | 103 ms | 103 ms | 103 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-flood-form-relay"></a>views-nullified | 0.338 | 0.338 | 0.338 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-flood-form-relay"></a>vote-bytes-view | 350 kB | 350 kB | 350 kB | mean | 1 |

<a id="t43-n64-f21-scene-flood-narrow-form-relay"></a>

## t = 43, n = 64, f = 21, scene = flood-narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-flood-narrow-form-relay"></a>blocks | 36 | 36 | 36 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-flood-narrow-form-relay"></a>cert-bytes-view | 473 kB | 473 kB | 473 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-flood-narrow-form-relay"></a>cert-bytes-view-busiest | 476 kB | 476 kB | 476 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-flood-narrow-form-relay"></a>spread-longest | 26.9 ms | 26.9 ms | 26.9 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-flood-narrow-form-relay"></a>store | 3.84 MB | 3.84 MB | 3.84 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-flood-narrow-form-relay"></a>view-time | 132 ms | 132 ms | 132 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-flood-narrow-form-relay"></a>views-nullified | 0.321 | 0.321 | 0.321 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-flood-narrow-form-relay"></a>vote-bytes-view | 352 kB | 352 kB | 352 kB | mean | 1 |

<a id="t43-n64-f21-scene-loss-form-relay"></a>

## t = 43, n = 64, f = 21, scene = loss, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-loss-form-relay"></a>blocks | 60 | 60 | 60 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-loss-form-relay"></a>cert-bytes-view | 11.7 kB | 11.7 kB | 11.7 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-loss-form-relay"></a>cert-bytes-view-busiest | 12.8 kB | 12.8 kB | 12.8 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-loss-form-relay"></a>spread-longest | 170 ms | 170 ms | 170 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-loss-form-relay"></a>store | 5.55 MB | 5.55 MB | 5.55 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-loss-form-relay"></a>view-time | 117 ms | 117 ms | 117 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-loss-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-loss-form-relay"></a>vote-bytes-view | 397 kB | 397 kB | 397 kB | mean | 1 |

<a id="t43-n64-f21-scene-narrow-form-relay"></a>

## t = 43, n = 64, f = 21, scene = narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-narrow-form-relay"></a>blocks | 50 | 50 | 50 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-narrow-form-relay"></a>cert-bytes-view | 10 kB | 10 kB | 10 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-narrow-form-relay"></a>cert-bytes-view-busiest | 10.1 kB | 10.1 kB | 10.1 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-narrow-form-relay"></a>spread-longest | 20.2 ms | 20.2 ms | 20.2 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-narrow-form-relay"></a>store | 4.28 MB | 4.28 MB | 4.28 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-narrow-form-relay"></a>view-time | 140 ms | 140 ms | 140 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-narrow-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-narrow-form-relay"></a>vote-bytes-view | 422 kB | 422 kB | 422 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-form-relay"></a>

## t = 43, n = 64, f = 21, scene = one-holder, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-form-relay"></a>blocks | 39 | 39 | 39 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-form-relay"></a>cert-bytes-view | 33.8 kB | 33.8 kB | 33.8 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-form-relay"></a>cert-bytes-view-busiest | 1.03 MB | 1.03 MB | 1.03 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-form-relay"></a>spread-longest | 214 ms | 214 ms | 214 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-form-relay"></a>store | 3.71 MB | 3.71 MB | 3.71 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-form-relay"></a>view-time | 179 ms | 179 ms | 179 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-form-relay"></a>vote-bytes-view | 422 kB | 422 kB | 422 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-false-form-relay"></a>

## t = 43, n = 64, f = 21, scene = one-holder-false, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-false-form-relay"></a>blocks | 47 | 47 | 47 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-false-form-relay"></a>cert-bytes-view | 386 kB | 386 kB | 386 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-false-form-relay"></a>cert-bytes-view-busiest | 2.63 MB | 2.63 MB | 2.63 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-false-form-relay"></a>spread-longest | 262 ms | 262 ms | 262 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-false-form-relay"></a>store | 3.56 MB | 3.56 MB | 3.56 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-false-form-relay"></a>view-time | 198 ms | 198 ms | 198 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-false-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-false-form-relay"></a>vote-bytes-view | 421 kB | 421 kB | 421 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-false-shown-form-relay"></a>

## t = 43, n = 64, f = 21, scene = one-holder-false-shown, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-false-shown-form-relay"></a>blocks | 49 | 49 | 49 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-false-shown-form-relay"></a>cert-bytes-view | 14.5 kB | 14.5 kB | 14.5 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-false-shown-form-relay"></a>cert-bytes-view-busiest | 158 kB | 158 kB | 158 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-false-shown-form-relay"></a>spread-longest | 343 ms | 343 ms | 343 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-false-shown-form-relay"></a>store | 3.71 MB | 3.71 MB | 3.71 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-false-shown-form-relay"></a>view-time | 194 ms | 194 ms | 194 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-false-shown-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-false-shown-form-relay"></a>vote-bytes-view | 403 kB | 403 kB | 403 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-flood-form-relay"></a>

## t = 43, n = 64, f = 21, scene = one-holder-flood, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-flood-form-relay"></a>blocks | 37 | 37 | 37 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-flood-form-relay"></a>cert-bytes-view | 670 kB | 670 kB | 670 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-flood-form-relay"></a>cert-bytes-view-busiest | 2.71 MB | 2.71 MB | 2.71 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-flood-form-relay"></a>spread-longest | 254 ms | 254 ms | 254 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-flood-form-relay"></a>store | 3.71 MB | 3.71 MB | 3.71 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-flood-form-relay"></a>view-time | 184 ms | 184 ms | 184 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-flood-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-flood-form-relay"></a>vote-bytes-view | 418 kB | 418 kB | 418 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-flood-narrow-form-relay"></a>

## t = 43, n = 64, f = 21, scene = one-holder-flood-narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-flood-narrow-form-relay"></a>blocks | 20 | 20 | 20 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-flood-narrow-form-relay"></a>cert-bytes-view | 972 kB | 972 kB | 972 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-flood-narrow-form-relay"></a>cert-bytes-view-busiest | 1.94 MB | 1.94 MB | 1.94 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-flood-narrow-form-relay"></a>spread-longest | 624 ms | 624 ms | 624 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-flood-narrow-form-relay"></a>store | 2.59 MB | 2.59 MB | 2.59 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-flood-narrow-form-relay"></a>view-time | 333 ms | 333 ms | 333 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-flood-narrow-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-flood-narrow-form-relay"></a>vote-bytes-view | 369 kB | 369 kB | 369 kB | mean | 1 |

<a id="t43-n64-f21-scene-regions-form-relay"></a>

## t = 43, n = 64, f = 21, scene = regions, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-regions-form-relay"></a>blocks | 54 | 54 | 54 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-regions-form-relay"></a>cert-bytes-view | 10.1 kB | 10.1 kB | 10.1 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-regions-form-relay"></a>cert-bytes-view-busiest | 10.1 kB | 10.1 kB | 10.1 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-regions-form-relay"></a>spread-longest | 108 ms | 108 ms | 108 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-regions-form-relay"></a>store | 5.55 MB | 5.55 MB | 5.55 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-regions-form-relay"></a>view-time | 132 ms | 132 ms | 132 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-regions-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-regions-form-relay"></a>vote-bytes-view | 429 kB | 429 kB | 429 kB | mean | 1 |

<a id="t43-n64-f21-scene-silent-form-relay"></a>

## t = 43, n = 64, f = 21, scene = silent, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-silent-form-relay"></a>blocks | 46 | 46 | 46 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-silent-form-relay"></a>cert-bytes-view | 5.02 kB | 5.02 kB | 5.02 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-silent-form-relay"></a>cert-bytes-view-busiest | 5.02 kB | 5.02 kB | 5.02 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-silent-form-relay"></a>spread-longest | 19.5 ms | 19.5 ms | 19.5 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-silent-form-relay"></a>store | 4.98 MB | 4.98 MB | 4.98 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-silent-form-relay"></a>view-time | 100 ms | 100 ms | 100 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-silent-form-relay"></a>views-nullified | 0.343 | 0.343 | 0.343 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-silent-form-relay"></a>vote-bytes-view | 232 kB | 232 kB | 232 kB | mean | 1 |

<a id="t43-n64-f21-scene-starved-form-relay"></a>

## t = 43, n = 64, f = 21, scene = starved, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-starved-form-relay"></a>blocks | 50 | 50 | 50 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-starved-form-relay"></a>cert-bytes-view | 59.5 kB | 59.5 kB | 59.5 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-starved-form-relay"></a>cert-bytes-view-busiest | 112 kB | 112 kB | 112 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-starved-form-relay"></a>spread-longest | 183 ms | 183 ms | 183 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-starved-form-relay"></a>store | 5.19 MB | 5.19 MB | 5.19 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-starved-form-relay"></a>view-time | 137 ms | 137 ms | 137 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-starved-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-starved-form-relay"></a>vote-bytes-view | 393 kB | 393 kB | 393 kB | mean | 1 |

<a id="t43-n64-f21-scene-starved-far-form-relay"></a>

## t = 43, n = 64, f = 21, scene = starved-far, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-starved-far-form-relay"></a>blocks | 64 | 64 | 64 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-starved-far-form-relay"></a>cert-bytes-view | 21.3 kB | 21.3 kB | 21.3 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-starved-far-form-relay"></a>cert-bytes-view-busiest | 33.1 kB | 33.1 kB | 33.1 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-starved-far-form-relay"></a>spread-longest | 480 ms | 480 ms | 480 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-starved-far-form-relay"></a>store | 6.08 MB | 6.08 MB | 6.08 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-starved-far-form-relay"></a>view-time | 250 ms | 250 ms | 250 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-starved-far-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-starved-far-form-relay"></a>vote-bytes-view | 417 kB | 417 kB | 417 kB | mean | 1 |

<a id="t43-n64-f21-scene-starved-primed-form-relay"></a>

## t = 43, n = 64, f = 21, scene = starved-primed, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-starved-primed-form-relay"></a>blocks | 37 | 37 | 37 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-starved-primed-form-relay"></a>cert-bytes-view | 55.8 kB | 55.8 kB | 55.8 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-starved-primed-form-relay"></a>cert-bytes-view-busiest | 114 kB | 114 kB | 114 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-starved-primed-form-relay"></a>spread-longest | 410 ms | 410 ms | 410 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-starved-primed-form-relay"></a>store | 3.85 MB | 3.85 MB | 3.85 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-starved-primed-form-relay"></a>view-time | 189 ms | 189 ms | 189 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-starved-primed-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-starved-primed-form-relay"></a>vote-bytes-view | 327 kB | 327 kB | 327 kB | mean | 1 |

<a id="t43-n64-f21-scene-flood-narrow-form-relay-no-pace"></a>

## t = 43, n = 64, f = 21, scene = flood-narrow, form = relay-no-pace

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-flood-narrow-form-relay-no-pace"></a>blocks | 30 | 30 | 30 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-flood-narrow-form-relay-no-pace"></a>cert-bytes-view | 484 kB | 484 kB | 484 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-flood-narrow-form-relay-no-pace"></a>cert-bytes-view-busiest | 484 kB | 484 kB | 484 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-flood-narrow-form-relay-no-pace"></a>spread-longest | 31.6 ms | 31.6 ms | 31.6 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-flood-narrow-form-relay-no-pace"></a>store | 3.27 MB | 3.27 MB | 3.27 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-flood-narrow-form-relay-no-pace"></a>view-time | 159 ms | 159 ms | 159 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-flood-narrow-form-relay-no-pace"></a>views-nullified | 0.318 | 0.318 | 0.318 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-flood-narrow-form-relay-no-pace"></a>vote-bytes-view | 354 kB | 354 kB | 354 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-pace"></a>

## t = 43, n = 64, f = 21, scene = one-holder-flood-narrow, form = relay-no-pace

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-pace"></a>blocks | 11 | 11 | 11 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-pace"></a>cert-bytes-view | 2.2 MB | 2.2 MB | 2.2 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-pace"></a>cert-bytes-view-busiest | 6.68 MB | 6.68 MB | 6.68 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-pace"></a>spread-longest | 954 ms | 954 ms | 954 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-pace"></a>store | 2.54 MB | 2.54 MB | 2.54 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-pace"></a>view-time | 636 ms | 636 ms | 636 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-pace"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-pace"></a>vote-bytes-view | 399 kB | 399 kB | 399 kB | mean | 1 |

<a id="t43-n64-f21-scene-flood-form-relay-no-price"></a>

## t = 43, n = 64, f = 21, scene = flood, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-flood-form-relay-no-price"></a>blocks | 45 | 45 | 45 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-flood-form-relay-no-price"></a>cert-bytes-view | 4.97 MB | 4.97 MB | 4.97 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-flood-form-relay-no-price"></a>cert-bytes-view-busiest | 4.97 MB | 4.97 MB | 4.97 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-flood-form-relay-no-price"></a>spread-longest | 17 ms | 17 ms | 17 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-flood-form-relay-no-price"></a>store | 4.84 MB | 4.84 MB | 4.84 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-flood-form-relay-no-price"></a>view-time | 103 ms | 103 ms | 103 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-flood-form-relay-no-price"></a>views-nullified | 0.338 | 0.338 | 0.338 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-flood-form-relay-no-price"></a>vote-bytes-view | 350 kB | 350 kB | 350 kB | mean | 1 |

<a id="t43-n64-f21-scene-flood-narrow-form-relay-no-price"></a>

## t = 43, n = 64, f = 21, scene = flood-narrow, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-flood-narrow-form-relay-no-price"></a>blocks | 36 | 36 | 36 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-flood-narrow-form-relay-no-price"></a>cert-bytes-view | 867 kB | 867 kB | 867 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-flood-narrow-form-relay-no-price"></a>cert-bytes-view-busiest | 868 kB | 868 kB | 868 kB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-flood-narrow-form-relay-no-price"></a>spread-longest | 27.8 ms | 27.8 ms | 27.8 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-flood-narrow-form-relay-no-price"></a>store | 3.82 MB | 3.82 MB | 3.82 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-flood-narrow-form-relay-no-price"></a>view-time | 137 ms | 137 ms | 137 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-flood-narrow-form-relay-no-price"></a>views-nullified | 0.294 | 0.294 | 0.294 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-flood-narrow-form-relay-no-price"></a>vote-bytes-view | 361 kB | 361 kB | 361 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-flood-form-relay-no-price"></a>

## t = 43, n = 64, f = 21, scene = one-holder-flood, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-flood-form-relay-no-price"></a>blocks | 37 | 37 | 37 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-flood-form-relay-no-price"></a>cert-bytes-view | 5.85 MB | 5.85 MB | 5.85 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-flood-form-relay-no-price"></a>cert-bytes-view-busiest | 6.83 MB | 6.83 MB | 6.83 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-flood-form-relay-no-price"></a>spread-longest | 253 ms | 253 ms | 253 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-flood-form-relay-no-price"></a>store | 3.56 MB | 3.56 MB | 3.56 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-flood-form-relay-no-price"></a>view-time | 189 ms | 189 ms | 189 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-flood-form-relay-no-price"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-flood-form-relay-no-price"></a>vote-bytes-view | 423 kB | 423 kB | 423 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-price"></a>

## t = 43, n = 64, f = 21, scene = one-holder-flood-narrow, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-price"></a>blocks | 20 | 20 | 20 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-price"></a>cert-bytes-view | 2.2 MB | 2.2 MB | 2.2 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-price"></a>cert-bytes-view-busiest | 2.21 MB | 2.21 MB | 2.21 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-price"></a>spread-longest | 618 ms | 618 ms | 618 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-price"></a>store | 2.55 MB | 2.55 MB | 2.55 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-price"></a>view-time | 350 ms | 350 ms | 350 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-price"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-flood-narrow-form-relay-no-price"></a>vote-bytes-view | 400 kB | 400 kB | 400 kB | mean | 1 |

<a id="t43-n64-f21-scene-one-holder-form-relay-whole"></a>

## t = 43, n = 64, f = 21, scene = one-holder, form = relay-whole

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t43-n64-f21-scene-one-holder-form-relay-whole"></a>blocks | 37 | 37 | 37 | mean | 1 |
| <a id="cert-bytes-view-t43-n64-f21-scene-one-holder-form-relay-whole"></a>cert-bytes-view | 61.8 kB | 61.8 kB | 61.8 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t43-n64-f21-scene-one-holder-form-relay-whole"></a>cert-bytes-view-busiest | 2.27 MB | 2.27 MB | 2.27 MB | mean | 1 |
| <a id="spread-longest-t43-n64-f21-scene-one-holder-form-relay-whole"></a>spread-longest | 261 ms | 261 ms | 261 ms | mean | 1 |
| <a id="store-t43-n64-f21-scene-one-holder-form-relay-whole"></a>store | 3.56 MB | 3.56 MB | 3.56 MB | mean | 1 |
| <a id="view-time-t43-n64-f21-scene-one-holder-form-relay-whole"></a>view-time | 189 ms | 189 ms | 189 ms | mean | 1 |
| <a id="views-nullified-t43-n64-f21-scene-one-holder-form-relay-whole"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t43-n64-f21-scene-one-holder-form-relay-whole"></a>vote-bytes-view | 424 kB | 424 kB | 424 kB | mean | 1 |

<a id="t43-n64-f21"></a>

## t = 43, n = 64, f = 21

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-announce-t43-n64-f21"></a>cpu-announce | 120 µs | 119 µs | 121 µs | median | 1984 |
| <a id="cpu-announce-and-pull-t43-n64-f21"></a>cpu-announce-and-pull | 381 µs | 375 µs | 384 µs | median | 496 |

<a id="t67-n100-f33-scene-calm-form-plain"></a>

## t = 67, n = 100, f = 33, scene = calm, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-calm-form-plain"></a>blocks | 16 | 16 | 16 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-calm-form-plain"></a>cert-bytes-view | 45.4 MB | 45.4 MB | 45.4 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-calm-form-plain"></a>cert-bytes-view-busiest | 45.4 MB | 45.4 MB | 45.4 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-calm-form-plain"></a>spread-longest | 5.7 ms | 5.7 ms | 5.7 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-calm-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-calm-form-plain"></a>view-time | 467 ms | 467 ms | 467 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-calm-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-calm-form-plain"></a>vote-bytes-view | 684 kB | 684 kB | 684 kB | mean | 1 |

<a id="t67-n100-f33-scene-flood-form-plain"></a>

## t = 67, n = 100, f = 33, scene = flood, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-flood-form-plain"></a>blocks | 14 | 14 | 14 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-flood-form-plain"></a>cert-bytes-view | 41.2 MB | 41.2 MB | 41.2 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-flood-form-plain"></a>cert-bytes-view-busiest | 42.5 MB | 42.5 MB | 42.5 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-flood-form-plain"></a>spread-longest | 21.4 ms | 21.4 ms | 21.4 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-flood-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-flood-form-plain"></a>view-time | 438 ms | 438 ms | 438 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-flood-form-plain"></a>views-nullified | 0.188 | 0.188 | 0.188 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-flood-form-plain"></a>vote-bytes-view | 621 kB | 621 kB | 621 kB | mean | 1 |

<a id="t67-n100-f33-scene-flood-narrow-form-plain"></a>

## t = 67, n = 100, f = 33, scene = flood-narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-flood-narrow-form-plain"></a>blocks | 0 | 0 | 0 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-flood-narrow-form-plain"></a>cert-bytes-view | 110 MB | 110 MB | 110 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-flood-narrow-form-plain"></a>cert-bytes-view-busiest | 110 MB | 110 MB | 110 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-flood-narrow-form-plain"></a>spread-longest | 41.4 ms | 41.4 ms | 41.4 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-flood-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-flood-narrow-form-plain"></a>view-time | 7 s | 7 s | 7 s | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-flood-narrow-form-plain"></a>views-nullified | 1 | 1 | 1 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-flood-narrow-form-plain"></a>vote-bytes-view | 1.97 MB | 1.97 MB | 1.97 MB | mean | 1 |

<a id="t67-n100-f33-scene-loss-form-plain"></a>

## t = 67, n = 100, f = 33, scene = loss, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-loss-form-plain"></a>blocks | 16 | 16 | 16 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-loss-form-plain"></a>cert-bytes-view | 45.4 MB | 45.4 MB | 45.4 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-loss-form-plain"></a>cert-bytes-view-busiest | 46.8 MB | 46.8 MB | 46.8 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-loss-form-plain"></a>spread-longest | 202 ms | 202 ms | 202 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-loss-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-loss-form-plain"></a>view-time | 467 ms | 467 ms | 467 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-loss-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-loss-form-plain"></a>vote-bytes-view | 681 kB | 681 kB | 681 kB | mean | 1 |

<a id="t67-n100-f33-scene-narrow-form-plain"></a>

## t = 67, n = 100, f = 33, scene = narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-narrow-form-plain"></a>blocks | 0 | 0 | 0 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-narrow-form-plain"></a>cert-bytes-view | 110 MB | 110 MB | 110 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-narrow-form-plain"></a>cert-bytes-view-busiest | 110 MB | 110 MB | 110 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-narrow-form-plain"></a>spread-longest | 25.9 ms | 25.9 ms | 25.9 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-narrow-form-plain"></a>view-time | 7 s | 7 s | 7 s | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-narrow-form-plain"></a>views-nullified | 1 | 1 | 1 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-narrow-form-plain"></a>vote-bytes-view | 1.97 MB | 1.97 MB | 1.97 MB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-form-plain"></a>

## t = 67, n = 100, f = 33, scene = one-holder, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-form-plain"></a>blocks | 15 | 15 | 15 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-form-plain"></a>cert-bytes-view | 43.9 MB | 43.9 MB | 43.9 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-form-plain"></a>cert-bytes-view-busiest | 45.4 MB | 45.4 MB | 45.4 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-form-plain"></a>spread-longest | 383 ms | 383 ms | 383 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-form-plain"></a>view-time | 467 ms | 467 ms | 467 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-form-plain"></a>vote-bytes-view | 663 kB | 663 kB | 663 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-false-form-plain"></a>

## t = 67, n = 100, f = 33, scene = one-holder-false, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-false-form-plain"></a>blocks | 20 | 20 | 20 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-false-form-plain"></a>cert-bytes-view | 43.9 MB | 43.9 MB | 43.9 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-false-form-plain"></a>cert-bytes-view-busiest | 45 MB | 45 MB | 45 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-false-form-plain"></a>spread-longest | 392 ms | 392 ms | 392 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-false-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-false-form-plain"></a>view-time | 475 ms | 475 ms | 475 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-false-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-false-form-plain"></a>vote-bytes-view | 671 kB | 671 kB | 671 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-false-shown-form-plain"></a>

## t = 67, n = 100, f = 33, scene = one-holder-false-shown, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-false-shown-form-plain"></a>blocks | 20 | 20 | 20 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-false-shown-form-plain"></a>cert-bytes-view | 43.9 MB | 43.9 MB | 43.9 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-false-shown-form-plain"></a>cert-bytes-view-busiest | 45 MB | 45 MB | 45 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-false-shown-form-plain"></a>spread-longest | 391 ms | 391 ms | 391 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-false-shown-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-false-shown-form-plain"></a>view-time | 475 ms | 475 ms | 475 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-false-shown-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-false-shown-form-plain"></a>vote-bytes-view | 671 kB | 671 kB | 671 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-flood-form-plain"></a>

## t = 67, n = 100, f = 33, scene = one-holder-flood, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-flood-form-plain"></a>blocks | 15 | 15 | 15 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-flood-form-plain"></a>cert-bytes-view | 43.9 MB | 43.9 MB | 43.9 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-flood-form-plain"></a>cert-bytes-view-busiest | 45.4 MB | 45.4 MB | 45.4 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-flood-form-plain"></a>spread-longest | 383 ms | 383 ms | 383 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-flood-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-flood-form-plain"></a>view-time | 467 ms | 467 ms | 467 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-flood-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-flood-form-plain"></a>vote-bytes-view | 663 kB | 663 kB | 663 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-flood-narrow-form-plain"></a>

## t = 67, n = 100, f = 33, scene = one-holder-flood-narrow, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-flood-narrow-form-plain"></a>blocks | 0 | 0 | 0 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-flood-narrow-form-plain"></a>cert-bytes-view | 110 MB | 110 MB | 110 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-flood-narrow-form-plain"></a>cert-bytes-view-busiest | 110 MB | 110 MB | 110 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-flood-narrow-form-plain"></a>spread-longest | 58 ms | 58 ms | 58 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-flood-narrow-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-flood-narrow-form-plain"></a>view-time | 7 s | 7 s | 7 s | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-flood-narrow-form-plain"></a>views-nullified | 1 | 1 | 1 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-flood-narrow-form-plain"></a>vote-bytes-view | 1.97 MB | 1.97 MB | 1.97 MB | mean | 1 |

<a id="t67-n100-f33-scene-regions-form-plain"></a>

## t = 67, n = 100, f = 33, scene = regions, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-regions-form-plain"></a>blocks | 15 | 15 | 15 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-regions-form-plain"></a>cert-bytes-view | 43.9 MB | 43.9 MB | 43.9 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-regions-form-plain"></a>cert-bytes-view-busiest | 43.9 MB | 43.9 MB | 43.9 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-regions-form-plain"></a>spread-longest | 102 ms | 102 ms | 102 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-regions-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-regions-form-plain"></a>view-time | 467 ms | 467 ms | 467 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-regions-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-regions-form-plain"></a>vote-bytes-view | 663 kB | 663 kB | 663 kB | mean | 1 |

<a id="t67-n100-f33-scene-silent-form-plain"></a>

## t = 67, n = 100, f = 33, scene = silent, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-silent-form-plain"></a>blocks | 16 | 16 | 16 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-silent-form-plain"></a>cert-bytes-view | 24 MB | 24 MB | 24 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-silent-form-plain"></a>cert-bytes-view-busiest | 24 MB | 24 MB | 24 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-silent-form-plain"></a>spread-longest | 126 ms | 126 ms | 126 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-silent-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-silent-form-plain"></a>view-time | 280 ms | 280 ms | 280 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-silent-form-plain"></a>views-nullified | 0.4 | 0.4 | 0.4 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-silent-form-plain"></a>vote-bytes-view | 352 kB | 352 kB | 352 kB | mean | 1 |

<a id="t67-n100-f33-scene-starved-form-plain"></a>

## t = 67, n = 100, f = 33, scene = starved, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-starved-form-plain"></a>blocks | 17 | 17 | 17 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-starved-form-plain"></a>cert-bytes-view | 42.6 MB | 42.6 MB | 42.6 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-starved-form-plain"></a>cert-bytes-view-busiest | 43.9 MB | 43.9 MB | 43.9 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-starved-form-plain"></a>spread-longest | 381 ms | 381 ms | 381 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-starved-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-starved-form-plain"></a>view-time | 412 ms | 412 ms | 412 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-starved-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-starved-form-plain"></a>vote-bytes-view | 609 kB | 609 kB | 609 kB | mean | 1 |

<a id="t67-n100-f33-scene-starved-far-form-plain"></a>

## t = 67, n = 100, f = 33, scene = starved-far, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-starved-far-form-plain"></a>blocks | 100 | 100 | 100 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-starved-far-form-plain"></a>cert-bytes-view | 43.9 MB | 43.9 MB | 43.9 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-starved-far-form-plain"></a>cert-bytes-view-busiest | 43.9 MB | 43.9 MB | 43.9 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-starved-far-form-plain"></a>spread-longest | 608 ms | 608 ms | 608 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-starved-far-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-starved-far-form-plain"></a>view-time | 492 ms | 492 ms | 492 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-starved-far-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-starved-far-form-plain"></a>vote-bytes-view | 658 kB | 658 kB | 658 kB | mean | 1 |

<a id="t67-n100-f33-scene-starved-primed-form-plain"></a>

## t = 67, n = 100, f = 33, scene = starved-primed, form = plain

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-starved-primed-form-plain"></a>blocks | 17 | 17 | 17 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-starved-primed-form-plain"></a>cert-bytes-view | 42.6 MB | 42.6 MB | 42.6 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-starved-primed-form-plain"></a>cert-bytes-view-busiest | 43.9 MB | 43.9 MB | 43.9 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-starved-primed-form-plain"></a>spread-longest | 381 ms | 381 ms | 381 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-starved-primed-form-plain"></a>store | 0 B | 0 B | 0 B | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-starved-primed-form-plain"></a>view-time | 412 ms | 412 ms | 412 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-starved-primed-form-plain"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-starved-primed-form-plain"></a>vote-bytes-view | 609 kB | 609 kB | 609 kB | mean | 1 |

<a id="t67-n100-f33-scene-calm-form-relay"></a>

## t = 67, n = 100, f = 33, scene = calm, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-calm-form-relay"></a>blocks | 62 | 62 | 62 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-calm-form-relay"></a>cert-bytes-view | 16.5 kB | 16.5 kB | 16.5 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-calm-form-relay"></a>cert-bytes-view-busiest | 16.5 kB | 16.5 kB | 16.5 kB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-calm-form-relay"></a>spread-longest | 5.24 ms | 5.24 ms | 5.24 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-calm-form-relay"></a>store | 7.99 MB | 7.99 MB | 7.99 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-calm-form-relay"></a>view-time | 111 ms | 111 ms | 111 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-calm-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-calm-form-relay"></a>vote-bytes-view | 658 kB | 658 kB | 658 kB | mean | 1 |

<a id="t67-n100-f33-scene-flood-form-relay"></a>

## t = 67, n = 100, f = 33, scene = flood, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-flood-form-relay"></a>blocks | 42 | 42 | 42 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-flood-form-relay"></a>cert-bytes-view | 650 kB | 650 kB | 650 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-flood-form-relay"></a>cert-bytes-view-busiest | 650 kB | 650 kB | 650 kB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-flood-form-relay"></a>spread-longest | 18.4 ms | 18.4 ms | 18.4 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-flood-form-relay"></a>store | 7.54 MB | 7.54 MB | 7.54 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-flood-form-relay"></a>view-time | 101 ms | 101 ms | 101 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-flood-form-relay"></a>views-nullified | 0.391 | 0.391 | 0.391 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-flood-form-relay"></a>vote-bytes-view | 532 kB | 532 kB | 532 kB | mean | 1 |

<a id="t67-n100-f33-scene-flood-narrow-form-relay"></a>

## t = 67, n = 100, f = 33, scene = flood-narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-flood-narrow-form-relay"></a>blocks | 29 | 29 | 29 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-flood-narrow-form-relay"></a>cert-bytes-view | 854 kB | 854 kB | 854 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-flood-narrow-form-relay"></a>cert-bytes-view-busiest | 861 kB | 861 kB | 861 kB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-flood-narrow-form-relay"></a>spread-longest | 30.3 ms | 30.3 ms | 30.3 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-flood-narrow-form-relay"></a>store | 5.1 MB | 5.1 MB | 5.1 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-flood-narrow-form-relay"></a>view-time | 159 ms | 159 ms | 159 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-flood-narrow-form-relay"></a>views-nullified | 0.341 | 0.341 | 0.341 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-flood-narrow-form-relay"></a>vote-bytes-view | 548 kB | 548 kB | 548 kB | mean | 1 |

<a id="t67-n100-f33-scene-loss-form-relay"></a>

## t = 67, n = 100, f = 33, scene = loss, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-loss-form-relay"></a>blocks | 59 | 59 | 59 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-loss-form-relay"></a>cert-bytes-view | 19.2 kB | 19.2 kB | 19.2 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-loss-form-relay"></a>cert-bytes-view-busiest | 21.1 kB | 21.1 kB | 21.1 kB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-loss-form-relay"></a>spread-longest | 175 ms | 175 ms | 175 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-loss-form-relay"></a>store | 8.65 MB | 8.65 MB | 8.65 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-loss-form-relay"></a>view-time | 119 ms | 119 ms | 119 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-loss-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-loss-form-relay"></a>vote-bytes-view | 629 kB | 629 kB | 629 kB | mean | 1 |

<a id="t67-n100-f33-scene-narrow-form-relay"></a>

## t = 67, n = 100, f = 33, scene = narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-narrow-form-relay"></a>blocks | 44 | 44 | 44 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-narrow-form-relay"></a>cert-bytes-view | 16.6 kB | 16.6 kB | 16.6 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-narrow-form-relay"></a>cert-bytes-view-busiest | 16.6 kB | 16.6 kB | 16.6 kB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-narrow-form-relay"></a>spread-longest | 29.4 ms | 29.4 ms | 29.4 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-narrow-form-relay"></a>store | 5.77 MB | 5.77 MB | 5.77 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-narrow-form-relay"></a>view-time | 159 ms | 159 ms | 159 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-narrow-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-narrow-form-relay"></a>vote-bytes-view | 663 kB | 663 kB | 663 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-form-relay"></a>

## t = 67, n = 100, f = 33, scene = one-holder, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-form-relay"></a>blocks | 34 | 34 | 34 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-form-relay"></a>cert-bytes-view | 61.1 kB | 61.1 kB | 61.1 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-form-relay"></a>cert-bytes-view-busiest | 2.94 MB | 2.94 MB | 2.94 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-form-relay"></a>spread-longest | 281 ms | 281 ms | 281 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-form-relay"></a>store | 6.66 MB | 6.66 MB | 6.66 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-form-relay"></a>view-time | 206 ms | 206 ms | 206 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-form-relay"></a>vote-bytes-view | 650 kB | 650 kB | 650 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-false-form-relay"></a>

## t = 67, n = 100, f = 33, scene = one-holder-false, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-false-form-relay"></a>blocks | 39 | 39 | 39 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-false-form-relay"></a>cert-bytes-view | 911 kB | 911 kB | 911 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-false-form-relay"></a>cert-bytes-view-busiest | 5.46 MB | 5.46 MB | 5.46 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-false-form-relay"></a>spread-longest | 563 ms | 563 ms | 563 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-false-form-relay"></a>store | 6.43 MB | 6.43 MB | 6.43 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-false-form-relay"></a>view-time | 244 ms | 244 ms | 244 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-false-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-false-form-relay"></a>vote-bytes-view | 635 kB | 635 kB | 635 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-false-shown-form-relay"></a>

## t = 67, n = 100, f = 33, scene = one-holder-false-shown, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-false-shown-form-relay"></a>blocks | 46 | 46 | 46 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-false-shown-form-relay"></a>cert-bytes-view | 23 kB | 23 kB | 23 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-false-shown-form-relay"></a>cert-bytes-view-busiest | 274 kB | 274 kB | 274 kB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-false-shown-form-relay"></a>spread-longest | 722 ms | 722 ms | 722 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-false-shown-form-relay"></a>store | 6.43 MB | 6.43 MB | 6.43 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-false-shown-form-relay"></a>view-time | 207 ms | 207 ms | 207 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-false-shown-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-false-shown-form-relay"></a>vote-bytes-view | 637 kB | 637 kB | 637 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-flood-form-relay"></a>

## t = 67, n = 100, f = 33, scene = one-holder-flood, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-flood-form-relay"></a>blocks | 30 | 30 | 30 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-flood-form-relay"></a>cert-bytes-view | 1.86 MB | 1.86 MB | 1.86 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-flood-form-relay"></a>cert-bytes-view-busiest | 6.83 MB | 6.83 MB | 6.83 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-flood-form-relay"></a>spread-longest | 379 ms | 379 ms | 379 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-flood-form-relay"></a>store | 6.43 MB | 6.43 MB | 6.43 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-flood-form-relay"></a>view-time | 233 ms | 233 ms | 233 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-flood-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-flood-form-relay"></a>vote-bytes-view | 606 kB | 606 kB | 606 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-flood-narrow-form-relay"></a>

## t = 67, n = 100, f = 33, scene = one-holder-flood-narrow, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-flood-narrow-form-relay"></a>blocks | 23 | 23 | 23 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-flood-narrow-form-relay"></a>cert-bytes-view | 1.16 MB | 1.16 MB | 1.16 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-flood-narrow-form-relay"></a>cert-bytes-view-busiest | 1.93 MB | 1.93 MB | 1.93 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-flood-narrow-form-relay"></a>spread-longest | 711 ms | 711 ms | 711 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-flood-narrow-form-relay"></a>store | 4.1 MB | 4.1 MB | 4.1 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-flood-narrow-form-relay"></a>view-time | 304 ms | 304 ms | 304 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-flood-narrow-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-flood-narrow-form-relay"></a>vote-bytes-view | 613 kB | 613 kB | 613 kB | mean | 1 |

<a id="t67-n100-f33-scene-regions-form-relay"></a>

## t = 67, n = 100, f = 33, scene = regions, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-regions-form-relay"></a>blocks | 52 | 52 | 52 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-regions-form-relay"></a>cert-bytes-view | 16.3 kB | 16.3 kB | 16.3 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-regions-form-relay"></a>cert-bytes-view-busiest | 16.5 kB | 16.5 kB | 16.5 kB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-regions-form-relay"></a>spread-longest | 108 ms | 108 ms | 108 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-regions-form-relay"></a>store | 7.76 MB | 7.76 MB | 7.76 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-regions-form-relay"></a>view-time | 132 ms | 132 ms | 132 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-regions-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-regions-form-relay"></a>vote-bytes-view | 647 kB | 647 kB | 647 kB | mean | 1 |

<a id="t67-n100-f33-scene-silent-form-relay"></a>

## t = 67, n = 100, f = 33, scene = silent, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-silent-form-relay"></a>blocks | 42 | 42 | 42 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-silent-form-relay"></a>cert-bytes-view | 8.03 kB | 8.03 kB | 8.03 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-silent-form-relay"></a>cert-bytes-view-busiest | 8.03 kB | 8.03 kB | 8.03 kB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-silent-form-relay"></a>spread-longest | 20.9 ms | 20.9 ms | 20.9 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-silent-form-relay"></a>store | 7.54 MB | 7.54 MB | 7.54 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-silent-form-relay"></a>view-time | 100 ms | 100 ms | 100 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-silent-form-relay"></a>views-nullified | 0.386 | 0.386 | 0.386 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-silent-form-relay"></a>vote-bytes-view | 353 kB | 353 kB | 353 kB | mean | 1 |

<a id="t67-n100-f33-scene-starved-form-relay"></a>

## t = 67, n = 100, f = 33, scene = starved, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-starved-form-relay"></a>blocks | 54 | 54 | 54 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-starved-form-relay"></a>cert-bytes-view | 107 kB | 107 kB | 107 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-starved-form-relay"></a>cert-bytes-view-busiest | 204 kB | 204 kB | 204 kB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-starved-form-relay"></a>spread-longest | 185 ms | 185 ms | 185 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-starved-form-relay"></a>store | 7.66 MB | 7.66 MB | 7.66 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-starved-form-relay"></a>view-time | 132 ms | 132 ms | 132 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-starved-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-starved-form-relay"></a>vote-bytes-view | 612 kB | 612 kB | 612 kB | mean | 1 |

<a id="t67-n100-f33-scene-starved-far-form-relay"></a>

## t = 67, n = 100, f = 33, scene = starved-far, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-starved-far-form-relay"></a>blocks | 100 | 100 | 100 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-starved-far-form-relay"></a>cert-bytes-view | 28.3 kB | 28.3 kB | 28.3 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-starved-far-form-relay"></a>cert-bytes-view-busiest | 36.8 kB | 36.8 kB | 36.8 kB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-starved-far-form-relay"></a>spread-longest | 494 ms | 494 ms | 494 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-starved-far-form-relay"></a>store | 9.73 MB | 9.73 MB | 9.73 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-starved-far-form-relay"></a>view-time | 249 ms | 249 ms | 249 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-starved-far-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-starved-far-form-relay"></a>vote-bytes-view | 658 kB | 658 kB | 658 kB | mean | 1 |

<a id="t67-n100-f33-scene-starved-primed-form-relay"></a>

## t = 67, n = 100, f = 33, scene = starved-primed, form = relay

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-starved-primed-form-relay"></a>blocks | 41 | 41 | 41 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-starved-primed-form-relay"></a>cert-bytes-view | 85.6 kB | 85.6 kB | 85.6 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-starved-primed-form-relay"></a>cert-bytes-view-busiest | 178 kB | 178 kB | 178 kB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-starved-primed-form-relay"></a>spread-longest | 411 ms | 411 ms | 411 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-starved-primed-form-relay"></a>store | 6.65 MB | 6.65 MB | 6.65 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-starved-primed-form-relay"></a>view-time | 167 ms | 167 ms | 167 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-starved-primed-form-relay"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-starved-primed-form-relay"></a>vote-bytes-view | 496 kB | 496 kB | 496 kB | mean | 1 |

<a id="t67-n100-f33-scene-flood-narrow-form-relay-no-pace"></a>

## t = 67, n = 100, f = 33, scene = flood-narrow, form = relay-no-pace

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-flood-narrow-form-relay-no-pace"></a>blocks | 16 | 16 | 16 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-flood-narrow-form-relay-no-pace"></a>cert-bytes-view | 1.45 MB | 1.45 MB | 1.45 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-flood-narrow-form-relay-no-pace"></a>cert-bytes-view-busiest | 2.1 MB | 2.1 MB | 2.1 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-flood-narrow-form-relay-no-pace"></a>spread-longest | 287 ms | 287 ms | 287 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-flood-narrow-form-relay-no-pace"></a>store | 3.77 MB | 3.77 MB | 3.77 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-flood-narrow-form-relay-no-pace"></a>view-time | 333 ms | 333 ms | 333 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-flood-narrow-form-relay-no-pace"></a>views-nullified | 0.238 | 0.238 | 0.238 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-flood-narrow-form-relay-no-pace"></a>vote-bytes-view | 567 kB | 567 kB | 567 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-pace"></a>

## t = 67, n = 100, f = 33, scene = one-holder-flood-narrow, form = relay-no-pace

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-pace"></a>blocks | 5 | 5 | 5 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-pace"></a>cert-bytes-view | 2.73 MB | 2.73 MB | 2.73 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-pace"></a>cert-bytes-view-busiest | 8.23 MB | 8.23 MB | 8.23 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-pace"></a>spread-longest | 1.23 s | 1.23 s | 1.23 s | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-pace"></a>store | 3.55 MB | 3.55 MB | 3.55 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-pace"></a>view-time | 1 s | 1 s | 1 s | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-pace"></a>views-nullified | 0.286 | 0.286 | 0.286 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-pace"></a>vote-bytes-view | 639 kB | 639 kB | 639 kB | mean | 1 |

<a id="t67-n100-f33-scene-flood-form-relay-no-price"></a>

## t = 67, n = 100, f = 33, scene = flood, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-flood-form-relay-no-price"></a>blocks | 42 | 42 | 42 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-flood-form-relay-no-price"></a>cert-bytes-view | 6.45 MB | 6.45 MB | 6.45 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-flood-form-relay-no-price"></a>cert-bytes-view-busiest | 6.45 MB | 6.45 MB | 6.45 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-flood-form-relay-no-price"></a>spread-longest | 18.9 ms | 18.9 ms | 18.9 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-flood-form-relay-no-price"></a>store | 7.32 MB | 7.32 MB | 7.32 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-flood-form-relay-no-price"></a>view-time | 103 ms | 103 ms | 103 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-flood-form-relay-no-price"></a>views-nullified | 0.382 | 0.382 | 0.382 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-flood-form-relay-no-price"></a>vote-bytes-view | 539 kB | 539 kB | 539 kB | mean | 1 |

<a id="t67-n100-f33-scene-flood-narrow-form-relay-no-price"></a>

## t = 67, n = 100, f = 33, scene = flood-narrow, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-flood-narrow-form-relay-no-price"></a>blocks | 28 | 28 | 28 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-flood-narrow-form-relay-no-price"></a>cert-bytes-view | 1.01 MB | 1.01 MB | 1.01 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-flood-narrow-form-relay-no-price"></a>cert-bytes-view-busiest | 1.01 MB | 1.01 MB | 1.01 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-flood-narrow-form-relay-no-price"></a>spread-longest | 42.8 ms | 42.8 ms | 42.8 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-flood-narrow-form-relay-no-price"></a>store | 4.96 MB | 4.96 MB | 4.96 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-flood-narrow-form-relay-no-price"></a>view-time | 159 ms | 159 ms | 159 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-flood-narrow-form-relay-no-price"></a>views-nullified | 0.341 | 0.341 | 0.341 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-flood-narrow-form-relay-no-price"></a>vote-bytes-view | 544 kB | 544 kB | 544 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-flood-form-relay-no-price"></a>

## t = 67, n = 100, f = 33, scene = one-holder-flood, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-flood-form-relay-no-price"></a>blocks | 31 | 31 | 31 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-flood-form-relay-no-price"></a>cert-bytes-view | 12.9 MB | 12.9 MB | 12.9 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-flood-form-relay-no-price"></a>cert-bytes-view-busiest | 14.1 MB | 14.1 MB | 14.1 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-flood-form-relay-no-price"></a>spread-longest | 367 ms | 367 ms | 367 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-flood-form-relay-no-price"></a>store | 6.43 MB | 6.43 MB | 6.43 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-flood-form-relay-no-price"></a>view-time | 226 ms | 226 ms | 226 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-flood-form-relay-no-price"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-flood-form-relay-no-price"></a>vote-bytes-view | 627 kB | 627 kB | 627 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-price"></a>

## t = 67, n = 100, f = 33, scene = one-holder-flood-narrow, form = relay-no-price

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-price"></a>blocks | 22 | 22 | 22 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-price"></a>cert-bytes-view | 2.01 MB | 2.01 MB | 2.01 MB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-price"></a>cert-bytes-view-busiest | 2.02 MB | 2.02 MB | 2.02 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-price"></a>spread-longest | 684 ms | 684 ms | 684 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-price"></a>store | 4 MB | 4 MB | 4 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-price"></a>view-time | 318 ms | 318 ms | 318 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-price"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-flood-narrow-form-relay-no-price"></a>vote-bytes-view | 657 kB | 657 kB | 657 kB | mean | 1 |

<a id="t67-n100-f33-scene-one-holder-form-relay-whole"></a>

## t = 67, n = 100, f = 33, scene = one-holder, form = relay-whole

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="blocks-t67-n100-f33-scene-one-holder-form-relay-whole"></a>blocks | 29 | 29 | 29 | mean | 1 |
| <a id="cert-bytes-view-t67-n100-f33-scene-one-holder-form-relay-whole"></a>cert-bytes-view | 192 kB | 192 kB | 192 kB | mean | 1 |
| <a id="cert-bytes-view-busiest-t67-n100-f33-scene-one-holder-form-relay-whole"></a>cert-bytes-view-busiest | 6.1 MB | 6.1 MB | 6.1 MB | mean | 1 |
| <a id="spread-longest-t67-n100-f33-scene-one-holder-form-relay-whole"></a>spread-longest | 383 ms | 383 ms | 383 ms | mean | 1 |
| <a id="store-t67-n100-f33-scene-one-holder-form-relay-whole"></a>store | 6.43 MB | 6.43 MB | 6.43 MB | mean | 1 |
| <a id="view-time-t67-n100-f33-scene-one-holder-form-relay-whole"></a>view-time | 233 ms | 233 ms | 233 ms | mean | 1 |
| <a id="views-nullified-t67-n100-f33-scene-one-holder-form-relay-whole"></a>views-nullified | 0 | 0 | 0 | mean | 1 |
| <a id="vote-bytes-view-t67-n100-f33-scene-one-holder-form-relay-whole"></a>vote-bytes-view | 578 kB | 578 kB | 578 kB | mean | 1 |

<a id="t67-n100-f33"></a>

## t = 67, n = 100, f = 33

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="cpu-announce-t67-n100-f33"></a>cpu-announce | 183 µs | 180 µs | 184 µs | median | 992 |
| <a id="cpu-announce-and-pull-t67-n100-f33"></a>cpu-announce-and-pull | 576 µs | 570 µs | 578 µs | median | 496 |
