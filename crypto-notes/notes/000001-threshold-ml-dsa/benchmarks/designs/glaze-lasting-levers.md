# Measured costs: Glaze with commitments by one sample, with six levers

Signing keys are dealt for one or two listed sets and checked on them, or generated on groups with generated = 1. With setup = 1 all parties make the store, and the set-up rows hold all its runs for one store. Otherwise the store is dealt. Each pool starts when the message arrives, so all its bytes, rounds and work count as online. A pool that yields no signature is followed by another, and its cost counts. With more = 0 each signature is the first on its pool, and the first-signature rows hold their mean. The pool rows hold a session in which no block is used. With setup = 1 it is the first session after a set-up, and at 17 of 25 it took up to 1.5 times as long as on dealt stores. Marks are kept in memory unless the setting names a disk. Each repeat uses a new key, file and store. The file is made once per key and has its own rows, as do the set-up with setup = 1 and the key with generated = 1. With ahead = 1 the pool rows end at the first ready block, with two blocks open. The class is the smallest one that holds the pool. Lengths of the parts of a joined message are left to the transport. See the [page](../../ideas/test-hidden/glaze-lasting-samples.md), [specification](../../specs/glaze-lasting-levers.md), [glaze-lasting-levers](../../code/glaze/lasting-levers).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *row*: the number of the row in specs/glaze-joined.md or specs/glaze-groups.md; *format*: ML-DSA-65 or ML-DSA-87; *blocks*: blocks of a pool; *groups*: calls that a pool can check; *tree*: 1 for the prefix tree in the chain; *ahead*: 1 if later blocks open on a word; *hashed*: 1 for hashed projections; *more*: further signatures on a pool while it lasts; *setup*: 1 if the parties made the store; *generated*: 1 if key generation made the signing key; *disk*: each write is synced to a folder, the parties run in turn, and the rows on the path hold the waits of writes on the disk, while key generation and the making and test of the file write nothing.

Costs of this design: *pools*: pools used for a signature; *blocks*: blocks used for a signature; *format-pass*: signatures over calls; *wall-new-set*: the key for a new set at the slowest member, from the store of the signing key; *store-pool*: with more above 0, what a signer frees when it ends a ready pool; *wall-load*: the load of store and marks; *store-engine*: the store of the engine; *store*: the same with the other files of the host, the signing key, the file of the steering and the pass of its test; *file-bytes*: bytes of this file; *wall-make*: time to make it on one core, once for a key, less all tests of files, also those that fail; *wall-install*: the test of this file at one place; *mean-bytes-keygen*: key generation, sent in the mean over the parties; *mean-in-bytes-keygen*: the same, received; *writes*: durable writes of a party for a signature; *runs-setup*: runs of the set-up for a store; *mean-bytes-setup*: the set-up, in the mean over the parties; *mean-in-bytes-setup*: the same, received; *coordinator-bytes-setup*: all that the coordinator sends in the set-up; *bytes-setup*: the set-up of the store; *in-bytes-setup*: the same, received; *rounds-setup*: rounds of the set-up; *cpu-party-setup*: a party's time in the set-up; *cpu-coordinator-setup*: the coordinator's time in the set-up; *wall-setup*: the critical path of the set-up.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-1 bash code/bench.sh glaze-lasting-levers rows=211 blocks=5 groups=2 disk=synced keys=2 signatures=50` | measured, 2 | `3a59c85be2e6` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh glaze-lasting-levers rows=211 blocks=5 groups=2 signatures=100` | measured, 8 | `3a59c85be2e6` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh glaze-lasting-levers rows=211 blocks=5 groups=2 setup=1 signatures=100` | measured, 8 | `3a59c85be2e6` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh glaze-lasting-levers rows=212 blocks=2 groups=1 signatures=50` | measured, 8 | `3a59c85be2e6` |
| <a id="run-5"></a>5 | `taskset -c 0-1 bash code/bench.sh glaze-lasting-levers rows=147 blocks=6 groups=1 disk=synced keys=2 signatures=50` | measured, 2 | `3a59c85be2e6` |
| <a id="run-6"></a>6 | `taskset -c 0-7 bash code/bench.sh glaze-lasting-levers rows=147 blocks=6 groups=1 setup=1 generated=1 signatures=100` | measured, 8 | `3a59c85be2e6` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh glaze-lasting-levers rows=147 blocks=6 groups=1 signatures=100` | measured, 8 | `3a59c85be2e6` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh glaze-lasting-levers rows=213 blocks=2 groups=1 signatures=50` | measured, 8 | `3a59c85be2e6` |
| <a id="run-9"></a>9 | `taskset -c 0-7 bash code/bench.sh glaze-lasting-levers rows=142 blocks=2 groups=1 signatures=100` | measured, 8 | `3a59c85be2e6` |
| <a id="run-10"></a>10 | `taskset -c 0-1 bash code/bench.sh glaze-lasting-levers rows=142 blocks=5 groups=2 disk=synced keys=2 signatures=50` | measured, 2 | `3a59c85be2e6` |
| <a id="run-11"></a>11 | `taskset -c 0-7 bash code/bench.sh glaze-lasting-levers rows=142 blocks=5 groups=2 setup=1 generated=1 signatures=100` | measured, 8 | `3a59c85be2e6` |
| <a id="run-12"></a>12 | `taskset -c 0-7 bash code/bench.sh glaze-lasting-levers rows=141 blocks=5 groups=2 signatures=100` | measured, 8 | `3a59c85be2e6` |
| <a id="run-13"></a>13 | `taskset -c 0-7 bash code/bench.sh glaze-lasting-levers rows=142 blocks=5 groups=2 signatures=100` | measured, 8 | `3a59c85be2e6` |
| <a id="run-14"></a>14 | `taskset -c 0-7 bash code/bench.sh glaze-lasting-levers rows=142 blocks=5 groups=2 hashed=1 signatures=100` | measured, 8 | `3a59c85be2e6` |

<a id="t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>

## t = 7, n = 10, f = 6, row = 211, format = 65, signers = 7, blocks = 5, groups = 2, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 0, disk = synced

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>accept | 0.124 | 0.121 | 0.126 | mean | 680 |
| <a id="blocks-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>blocks | 1.36 | 1.32 | 1.4 | mean | 50 |
| <a id="bytes-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>bytes-first | 81.9 kB | 80.9 kB | 82.8 kB | mean | 50 |
| <a id="bytes-later-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>bytes-later | 81.9 kB | 80.9 kB | 82.8 kB | mean | 50 |
| <a id="bytes-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>bytes-online | 81.9 kB | 80.9 kB | 82.8 kB | mean | 50 |
| <a id="bytes-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>bytes-pool | 39.4 kB | 39.4 kB | 39.4 kB | mean | 6 |
| <a id="coordinator-bytes-later-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>coordinator-bytes-later | 582 kB | 581 kB | 583 kB | mean | 50 |
| <a id="coordinator-bytes-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>coordinator-bytes-online | 582 kB | 581 kB | 583 kB | mean | 50 |
| <a id="cpu-coordinator-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-coordinator | 59.8 ms | 59 ms | 60.7 ms | median | 50 |
| <a id="cpu-coordinator-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-coordinator-online | 59.8 ms | 59 ms | 60.7 ms | median | 50 |
| <a id="cpu-party-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party | 276 ms | 275 ms | 276 ms | median | 50 |
| <a id="cpu-party-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-first | 276 ms | 275 ms | 276 ms | median | 50 |
| <a id="cpu-party-mean-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-mean | 275 ms | 274 ms | 275 ms | median | 50 |
| <a id="cpu-party-mean-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-mean-online | 275 ms | 274 ms | 275 ms | median | 50 |
| <a id="cpu-party-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-online | 276 ms | 275 ms | 276 ms | median | 50 |
| <a id="cpu-party-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-pool | 82.7 ms | 82.6 ms | 83.4 ms | median | 6 |
| <a id="file-bytes-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>format-pass | 1 | 1 | 1 | mean | 50 |
| <a id="in-bytes-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>in-bytes-first | 83.3 kB | 83.2 kB | 83.4 kB | mean | 50 |
| <a id="in-bytes-later-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>in-bytes-later | 83.3 kB | 83.2 kB | 83.4 kB | mean | 50 |
| <a id="in-bytes-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>in-bytes-online | 83.3 kB | 83.2 kB | 83.4 kB | mean | 50 |
| <a id="in-bytes-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>in-bytes-pool | 46.8 kB | 46.8 kB | 46.8 kB | mean | 6 |
| <a id="pools-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>pools | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>rounds-first | 14.1 | 14 | 14.2 | mean | 50 |
| <a id="rounds-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>rounds-online | 14.1 | 14 | 14.2 | mean | 50 |
| <a id="rounds-online-p90-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>rounds-online-p90 | 16 | 13 | 19 | p90 | 50 |
| <a id="rounds-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>rounds-pool | 10 | 10 | 10 | mean | 6 |
| <a id="store-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>store | 16.3 MB | 16.3 MB | 16.3 MB | mean | 1 |
| <a id="store-engine-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>store-engine | 15.6 MB | 15.6 MB | 15.6 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>verify-time | 202 µs | 202 µs | 203 µs | median | 992 |
| <a id="wall-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall | 350 ms | 348 ms | 352 ms | median | 50 |
| <a id="wall-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-first | 350 ms | 348 ms | 352 ms | median | 50 |
| <a id="wall-install-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-install | 4.56 s | 4.53 s | 4.6 s | median | 2 |
| <a id="wall-load-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-load | 48.4 ms | 48.1 ms | 48.8 ms | median | 2 |
| <a id="wall-make-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-make | 48.2 s | 48 s | 48.5 s | median | 2 |
| <a id="wall-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-online | 350 ms | 348 ms | 352 ms | median | 50 |
| <a id="wall-online-p90-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-online-p90 | 402 ms | 324 ms | 480 ms | p90 | 50 |
| <a id="wall-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-pool | 90.4 ms | 90.1 ms | 91.8 ms | median | 6 |
| <a id="writes-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>writes | 3 | 3 | 3 | mean | 50 |

<a id="t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>

## t = 7, n = 10, f = 6, row = 211, format = 65, signers = 7, blocks = 5, groups = 2, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 0

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>accept | 0.0943 | 0.0757 | 0.113 | mean | 1570 |
| <a id="blocks-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>blocks | 1.57 | 1.35 | 1.85 | mean | 100 |
| <a id="bytes-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>bytes-first | 87.1 kB | 81.6 kB | 93.4 kB | mean | 100 |
| <a id="bytes-later-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>bytes-later | 87.1 kB | 81.6 kB | 93.4 kB | mean | 100 |
| <a id="bytes-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>bytes-online | 87.1 kB | 81.6 kB | 93.4 kB | mean | 100 |
| <a id="bytes-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>bytes-pool | 39.4 kB | 39.4 kB | 39.4 kB | mean | 5 |
| <a id="coordinator-bytes-later-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-later | 591 kB | 582 kB | 610 kB | mean | 100 |
| <a id="coordinator-bytes-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-online | 591 kB | 582 kB | 610 kB | mean | 100 |
| <a id="cpu-coordinator-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator | 69.6 ms | 66.9 ms | 72.8 ms | median | 100 |
| <a id="cpu-coordinator-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator-online | 69.6 ms | 66.9 ms | 72.8 ms | median | 100 |
| <a id="cpu-party-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party | 286 ms | 285 ms | 293 ms | median | 100 |
| <a id="cpu-party-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-first | 286 ms | 285 ms | 293 ms | median | 100 |
| <a id="cpu-party-mean-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean | 283 ms | 282 ms | 290 ms | median | 100 |
| <a id="cpu-party-mean-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean-online | 283 ms | 282 ms | 290 ms | median | 100 |
| <a id="cpu-party-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-online | 286 ms | 285 ms | 293 ms | median | 100 |
| <a id="cpu-party-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-pool | 82.1 ms | 82 ms | 84.3 ms | median | 5 |
| <a id="file-bytes-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>format-pass | 0.98 | 0.909 | 1 | mean | 102 |
| <a id="in-bytes-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-first | 84.6 kB | 83.3 kB | 87.2 kB | mean | 100 |
| <a id="in-bytes-later-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-later | 84.6 kB | 83.3 kB | 87.2 kB | mean | 100 |
| <a id="in-bytes-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-online | 84.6 kB | 83.3 kB | 87.2 kB | mean | 100 |
| <a id="in-bytes-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-pool | 46.8 kB | 46.8 kB | 46.8 kB | mean | 5 |
| <a id="pools-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>pools | 1 | 1 | 1 | mean | 100 |
| <a id="rounds-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>rounds-first | 14.8 | 14.1 | 15.6 | mean | 100 |
| <a id="rounds-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online | 14.8 | 14.1 | 15.6 | mean | 100 |
| <a id="rounds-online-p90-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online-p90 | 19 | 13 | 25 | p90 | 100 |
| <a id="rounds-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>rounds-pool | 10 | 10 | 10 | mean | 5 |
| <a id="store-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>store | 16.3 MB | 16.3 MB | 16.3 MB | mean | 1 |
| <a id="store-engine-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>store-engine | 15.6 MB | 15.6 MB | 15.6 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>verify-time | 201 µs | 201 µs | 202 µs | median | 992 |
| <a id="wall-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall | 366 ms | 364 ms | 371 ms | median | 100 |
| <a id="wall-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-first | 366 ms | 364 ms | 371 ms | median | 100 |
| <a id="wall-install-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-install | 4.59 s | 4.57 s | 4.85 s | median | 5 |
| <a id="wall-load-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-load | 43.6 ms | 43.6 ms | 43.7 ms | median | 5 |
| <a id="wall-make-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-make | 48.7 s | 48 s | 49.9 s | median | 5 |
| <a id="wall-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-online | 366 ms | 364 ms | 371 ms | median | 100 |
| <a id="wall-online-p90-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-online-p90 | 473 ms | 323 ms | 637 ms | p90 | 100 |
| <a id="wall-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-pool | 84.9 ms | 83.2 ms | 85.7 ms | median | 5 |
| <a id="writes-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>writes | 3.02 | 3 | 3.1 | mean | 100 |

<a id="t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>

## t = 7, n = 10, f = 6, row = 211, format = 65, signers = 7, blocks = 5, groups = 2, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>accept | 0.118 | 0.1 | 0.19 | mean | 1360 |
| <a id="blocks-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>blocks | 1.36 | 1 | 1.55 | mean | 100 |
| <a id="bytes-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>bytes-first | 82.4 kB | 73.3 kB | 87 kB | mean | 100 |
| <a id="bytes-later-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>bytes-later | 82.4 kB | 73.3 kB | 87 kB | mean | 100 |
| <a id="bytes-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>bytes-online | 82.4 kB | 73.3 kB | 87 kB | mean | 100 |
| <a id="bytes-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>bytes-pool | 39.4 kB | 39.4 kB | 39.4 kB | mean | 5 |
| <a id="bytes-setup-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>bytes-setup | 24.6 MB | 24.6 MB | 24.6 MB | mean | 5 |
| <a id="coordinator-bytes-later-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>coordinator-bytes-later | 588 kB | 575 kB | 600 kB | mean | 100 |
| <a id="coordinator-bytes-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>coordinator-bytes-online | 588 kB | 575 kB | 600 kB | mean | 100 |
| <a id="coordinator-bytes-setup-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>coordinator-bytes-setup | 213 MB | 213 MB | 213 MB | mean | 5 |
| <a id="cpu-coordinator-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>cpu-coordinator | 64.6 ms | 62.9 ms | 67.5 ms | median | 100 |
| <a id="cpu-coordinator-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>cpu-coordinator-online | 64.6 ms | 62.9 ms | 67.5 ms | median | 100 |
| <a id="cpu-coordinator-setup-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>cpu-coordinator-setup | 515 ms | 507 ms | 516 ms | median | 5 |
| <a id="cpu-party-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>cpu-party | 285 ms | 282 ms | 291 ms | median | 100 |
| <a id="cpu-party-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>cpu-party-first | 285 ms | 282 ms | 291 ms | median | 100 |
| <a id="cpu-party-mean-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>cpu-party-mean | 280 ms | 279 ms | 286 ms | median | 100 |
| <a id="cpu-party-mean-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>cpu-party-mean-online | 280 ms | 279 ms | 286 ms | median | 100 |
| <a id="cpu-party-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>cpu-party-online | 285 ms | 282 ms | 291 ms | median | 100 |
| <a id="cpu-party-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>cpu-party-pool | 82.6 ms | 82.3 ms | 82.6 ms | median | 5 |
| <a id="cpu-party-setup-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>cpu-party-setup | 19.3 s | 18.4 s | 19.8 s | median | 5 |
| <a id="file-bytes-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>format-pass | 0.99 | 0.952 | 1 | mean | 101 |
| <a id="in-bytes-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>in-bytes-first | 84.1 kB | 82.2 kB | 85.8 kB | mean | 100 |
| <a id="in-bytes-later-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>in-bytes-later | 84.1 kB | 82.2 kB | 85.8 kB | mean | 100 |
| <a id="in-bytes-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>in-bytes-online | 84.1 kB | 82.2 kB | 85.8 kB | mean | 100 |
| <a id="in-bytes-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>in-bytes-pool | 46.8 kB | 46.8 kB | 46.8 kB | mean | 5 |
| <a id="in-bytes-setup-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>in-bytes-setup | 21.4 MB | 21.4 MB | 21.4 MB | mean | 5 |
| <a id="mean-bytes-setup-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>mean-bytes-setup | 24.6 MB | 24.6 MB | 24.6 MB | mean | 5 |
| <a id="mean-in-bytes-setup-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>mean-in-bytes-setup | 21.3 MB | 21.3 MB | 21.3 MB | mean | 5 |
| <a id="pools-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>pools | 1.01 | 1 | 1.05 | mean | 100 |
| <a id="rounds-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>rounds-first | 14.2 | 13 | 14.8 | mean | 100 |
| <a id="rounds-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>rounds-online | 14.2 | 13 | 14.8 | mean | 100 |
| <a id="rounds-online-p90-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>rounds-online-p90 | 16 | 13 | 35 | p90 | 100 |
| <a id="rounds-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>rounds-pool | 10 | 10 | 10 | mean | 5 |
| <a id="rounds-setup-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>rounds-setup | 24 | 24 | 24 | mean | 5 |
| <a id="runs-setup-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>runs-setup | 1 | 1 | 1 | mean | 5 |
| <a id="store-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>store | 16.3 MB | 16.3 MB | 16.3 MB | mean | 1 |
| <a id="store-engine-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>store-engine | 15.6 MB | 15.6 MB | 15.6 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>verify-time | 202 µs | 202 µs | 202 µs | median | 992 |
| <a id="wall-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>wall | 363 ms | 361 ms | 366 ms | median | 100 |
| <a id="wall-first-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>wall-first | 363 ms | 361 ms | 366 ms | median | 100 |
| <a id="wall-install-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>wall-install | 5.1 s | 5.09 s | 5.11 s | median | 5 |
| <a id="wall-load-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>wall-load | 50.3 ms | 50.2 ms | 51 ms | median | 5 |
| <a id="wall-make-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>wall-make | 49.2 s | 48.4 s | 49.8 s | median | 5 |
| <a id="wall-online-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>wall-online | 363 ms | 361 ms | 366 ms | median | 100 |
| <a id="wall-online-p90-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>wall-online-p90 | 412 ms | 328 ms | 827 ms | p90 | 100 |
| <a id="wall-pool-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>wall-pool | 83.9 ms | 83.9 ms | 84.2 ms | median | 5 |
| <a id="wall-setup-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>wall-setup | 22.2 s | 20.8 s | 22.8 s | median | 5 |
| <a id="writes-t7-n10-f6-row211-format65-signers7-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1"></a>writes | 3.03 | 3 | 3.1 | mean | 100 |

<a id="t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>

## t = 13, n = 19, f = 12, row = 212, format = 65, signers = 13, blocks = 2, groups = 1, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 0

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>accept | 0.0107 | 0.00886 | 0.0146 | mean | 7110 |
| <a id="blocks-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>blocks | 1.8 | 1.3 | 2.3 | mean | 50 |
| <a id="bytes-first-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-first | 505 kB | 391 kB | 614 kB | mean | 50 |
| <a id="bytes-later-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-later | 505 kB | 391 kB | 614 kB | mean | 50 |
| <a id="bytes-online-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-online | 505 kB | 391 kB | 614 kB | mean | 50 |
| <a id="bytes-pool-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-pool | 141 kB | 141 kB | 141 kB | mean | 5 |
| <a id="coordinator-bytes-later-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-later | 3.69 MB | 3.22 MB | 4.14 MB | mean | 50 |
| <a id="coordinator-bytes-online-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-online | 3.69 MB | 3.22 MB | 4.14 MB | mean | 50 |
| <a id="cpu-coordinator-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator | 590 ms | 569 ms | 696 ms | median | 50 |
| <a id="cpu-coordinator-online-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator-online | 590 ms | 569 ms | 696 ms | median | 50 |
| <a id="cpu-party-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party | 940 ms | 880 ms | 1.06 s | median | 50 |
| <a id="cpu-party-first-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-first | 940 ms | 880 ms | 1.06 s | median | 50 |
| <a id="cpu-party-mean-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean | 926 ms | 875 ms | 1.05 s | median | 50 |
| <a id="cpu-party-mean-online-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean-online | 926 ms | 875 ms | 1.05 s | median | 50 |
| <a id="cpu-party-online-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-online | 940 ms | 880 ms | 1.06 s | median | 50 |
| <a id="cpu-party-pool-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-pool | 196 ms | 196 ms | 196 ms | median | 5 |
| <a id="file-bytes-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>format-pass | 0.909 | 0.833 | 1 | mean | 55 |
| <a id="in-bytes-first-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-first | 284 kB | 248 kB | 319 kB | mean | 50 |
| <a id="in-bytes-later-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-later | 284 kB | 248 kB | 319 kB | mean | 50 |
| <a id="in-bytes-online-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-online | 284 kB | 248 kB | 319 kB | mean | 50 |
| <a id="in-bytes-pool-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-pool | 153 kB | 153 kB | 153 kB | mean | 5 |
| <a id="pools-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>pools | 1.32 | 1.1 | 1.5 | mean | 50 |
| <a id="rounds-first-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-first | 19.3 | 16 | 22.2 | mean | 50 |
| <a id="rounds-online-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online | 19.3 | 16 | 22.2 | mean | 50 |
| <a id="rounds-online-p90-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online-p90 | 28 | 17 | 42 | p90 | 50 |
| <a id="rounds-pool-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-pool | 11 | 11 | 11 | mean | 5 |
| <a id="store-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>store | 29.5 MB | 29.5 MB | 29.5 MB | mean | 1 |
| <a id="store-engine-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>store-engine | 28.8 MB | 28.8 MB | 28.8 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>verify-time | 202 µs | 202 µs | 202 µs | median | 992 |
| <a id="wall-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall | 1.57 s | 1.5 s | 1.8 s | median | 50 |
| <a id="wall-first-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-first | 1.57 s | 1.5 s | 1.8 s | median | 50 |
| <a id="wall-install-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-install | 5.06 s | 4.57 s | 5.12 s | median | 5 |
| <a id="wall-load-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-load | 78.3 ms | 78.2 ms | 79.4 ms | median | 5 |
| <a id="wall-make-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-make | 50 s | 48.2 s | 51.6 s | median | 5 |
| <a id="wall-online-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-online | 1.57 s | 1.5 s | 1.8 s | median | 50 |
| <a id="wall-online-p90-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-online-p90 | 2.4 s | 1.61 s | 3.71 s | p90 | 50 |
| <a id="wall-pool-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-pool | 204 ms | 203 ms | 207 ms | median | 5 |
| <a id="writes-t13-n19-f12-row212-format65-signers13-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>writes | 3.74 | 3.3 | 4.2 | mean | 50 |

<a id="t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>

## t = 13, n = 19, f = 12, row = 147, format = 87, signers = 13, blocks = 6, groups = 1, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 0, disk = synced

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>accept | 0.137 | 0.123 | 0.154 | mean | 504 |
| <a id="blocks-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>blocks | 1.68 | 1.52 | 1.84 | mean | 50 |
| <a id="bytes-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>bytes-first | 77 kB | 74.1 kB | 80 kB | mean | 50 |
| <a id="bytes-later-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>bytes-later | 77 kB | 74.1 kB | 80 kB | mean | 50 |
| <a id="bytes-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>bytes-online | 77 kB | 74.1 kB | 80 kB | mean | 50 |
| <a id="bytes-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>bytes-pool | 30.1 kB | 30.1 kB | 30.1 kB | mean | 6 |
| <a id="coordinator-bytes-later-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>coordinator-bytes-later | 1.48 MB | 1.48 MB | 1.49 MB | mean | 50 |
| <a id="coordinator-bytes-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>coordinator-bytes-online | 1.48 MB | 1.48 MB | 1.49 MB | mean | 50 |
| <a id="cpu-coordinator-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-coordinator | 56.4 ms | 53.7 ms | 59.1 ms | median | 50 |
| <a id="cpu-coordinator-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-coordinator-online | 56.4 ms | 53.7 ms | 59.1 ms | median | 50 |
| <a id="cpu-party-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party | 446 ms | 443 ms | 448 ms | median | 50 |
| <a id="cpu-party-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-first | 446 ms | 443 ms | 448 ms | median | 50 |
| <a id="cpu-party-mean-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-mean | 439 ms | 437 ms | 442 ms | median | 50 |
| <a id="cpu-party-mean-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-mean-online | 439 ms | 437 ms | 442 ms | median | 50 |
| <a id="cpu-party-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-online | 446 ms | 443 ms | 448 ms | median | 50 |
| <a id="cpu-party-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-pool | 114 ms | 114 ms | 114 ms | median | 6 |
| <a id="file-bytes-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>format-pass | 1 | 1 | 1 | mean | 50 |
| <a id="in-bytes-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>in-bytes-first | 114 kB | 114 kB | 115 kB | mean | 50 |
| <a id="in-bytes-later-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>in-bytes-later | 114 kB | 114 kB | 115 kB | mean | 50 |
| <a id="in-bytes-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>in-bytes-online | 114 kB | 114 kB | 115 kB | mean | 50 |
| <a id="in-bytes-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>in-bytes-pool | 46.7 kB | 46.7 kB | 46.7 kB | mean | 6 |
| <a id="pools-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>pools | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>rounds-first | 15 | 14.6 | 15.5 | mean | 50 |
| <a id="rounds-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>rounds-online | 15 | 14.6 | 15.5 | mean | 50 |
| <a id="rounds-online-p90-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>rounds-online-p90 | 19 | 13 | 25 | p90 | 50 |
| <a id="rounds-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>rounds-pool | 10 | 10 | 10 | mean | 6 |
| <a id="store-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>store | 29.5 MB | 29.5 MB | 29.5 MB | mean | 1 |
| <a id="store-engine-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>store-engine | 28.8 MB | 28.8 MB | 28.8 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>verify-time | 319 µs | 318 µs | 319 µs | median | 496 |
| <a id="wall-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall | 524 ms | 518 ms | 530 ms | median | 50 |
| <a id="wall-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-first | 524 ms | 518 ms | 530 ms | median | 50 |
| <a id="wall-install-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-install | 5.72 s | 5.71 s | 5.72 s | median | 2 |
| <a id="wall-load-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-load | 91.1 ms | 88.3 ms | 94 ms | median | 2 |
| <a id="wall-make-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-make | 49.9 s | 48.8 s | 50.9 s | median | 2 |
| <a id="wall-new-set-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-new-set | 220 ms | 220 ms | 221 ms | median | 2 |
| <a id="wall-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-online | 524 ms | 518 ms | 530 ms | median | 50 |
| <a id="wall-online-p90-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-online-p90 | 594 ms | 492 ms | 746 ms | p90 | 50 |
| <a id="wall-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-pool | 125 ms | 124 ms | 125 ms | median | 6 |
| <a id="writes-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>writes | 3 | 3 | 3 | mean | 50 |

<a id="t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>

## t = 13, n = 19, f = 12, row = 147, format = 87, signers = 13, blocks = 6, groups = 1, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 1, generated = 1

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>accept | 0.171 | 0.119 | 0.231 | mean | 888 |
| <a id="blocks-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>blocks | 1.48 | 1.2 | 1.8 | mean | 100 |
| <a id="bytes-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>bytes-first | 73.8 kB | 68.2 kB | 79.2 kB | mean | 100 |
| <a id="bytes-keygen-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>bytes-keygen | 71.2 kB | 71.2 kB | 71.2 kB | mean | 5 |
| <a id="bytes-later-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>bytes-later | 73.8 kB | 68.2 kB | 79.2 kB | mean | 100 |
| <a id="bytes-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>bytes-online | 73.8 kB | 68.2 kB | 79.2 kB | mean | 100 |
| <a id="bytes-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>bytes-pool | 30.1 kB | 30.1 kB | 30.1 kB | mean | 5 |
| <a id="bytes-setup-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>bytes-setup | 37.2 MB | 37.2 MB | 37.2 MB | mean | 5 |
| <a id="coordinator-bytes-keygen-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>coordinator-bytes-keygen | 5.02 MB | 5.02 MB | 5.02 MB | mean | 5 |
| <a id="coordinator-bytes-later-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>coordinator-bytes-later | 1.49 MB | 1.47 MB | 1.55 MB | mean | 100 |
| <a id="coordinator-bytes-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>coordinator-bytes-online | 1.49 MB | 1.47 MB | 1.55 MB | mean | 100 |
| <a id="coordinator-bytes-setup-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>coordinator-bytes-setup | 576 MB | 576 MB | 576 MB | mean | 5 |
| <a id="cpu-coordinator-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-coordinator | 45.7 ms | 45.3 ms | 57.9 ms | median | 100 |
| <a id="cpu-coordinator-keygen-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-coordinator-keygen | 2.59 ms | 2.59 ms | 2.66 ms | median | 5 |
| <a id="cpu-coordinator-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-coordinator-online | 45.7 ms | 45.3 ms | 57.9 ms | median | 100 |
| <a id="cpu-coordinator-setup-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-coordinator-setup | 1.09 s | 1.09 s | 1.09 s | median | 5 |
| <a id="cpu-party-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party | 441 ms | 428 ms | 443 ms | median | 100 |
| <a id="cpu-party-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-first | 441 ms | 428 ms | 443 ms | median | 100 |
| <a id="cpu-party-keygen-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-keygen | 547 ms | 536 ms | 599 ms | median | 5 |
| <a id="cpu-party-mean-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-mean | 434 ms | 421 ms | 434 ms | median | 100 |
| <a id="cpu-party-mean-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-mean-online | 434 ms | 421 ms | 434 ms | median | 100 |
| <a id="cpu-party-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-online | 441 ms | 428 ms | 443 ms | median | 100 |
| <a id="cpu-party-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-pool | 114 ms | 113 ms | 117 ms | median | 5 |
| <a id="cpu-party-setup-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-setup | 34.2 s | 34 s | 34.4 s | median | 5 |
| <a id="file-bytes-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>format-pass | 0.99 | 0.952 | 1 | mean | 101 |
| <a id="in-bytes-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>in-bytes-first | 115 kB | 113 kB | 119 kB | mean | 100 |
| <a id="in-bytes-keygen-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>in-bytes-keygen | 264 kB | 264 kB | 264 kB | mean | 5 |
| <a id="in-bytes-later-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>in-bytes-later | 115 kB | 113 kB | 119 kB | mean | 100 |
| <a id="in-bytes-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>in-bytes-online | 115 kB | 113 kB | 119 kB | mean | 100 |
| <a id="in-bytes-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>in-bytes-pool | 46.7 kB | 46.7 kB | 46.7 kB | mean | 5 |
| <a id="in-bytes-setup-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>in-bytes-setup | 30.3 MB | 30.3 MB | 30.3 MB | mean | 5 |
| <a id="mean-bytes-keygen-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>mean-bytes-keygen | 70.8 kB | 70.8 kB | 70.8 kB | mean | 5 |
| <a id="mean-bytes-setup-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>mean-bytes-setup | 37.2 MB | 37.2 MB | 37.2 MB | mean | 5 |
| <a id="mean-in-bytes-keygen-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>mean-in-bytes-keygen | 264 kB | 264 kB | 264 kB | mean | 5 |
| <a id="mean-in-bytes-setup-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>mean-in-bytes-setup | 30.3 MB | 30.3 MB | 30.3 MB | mean | 5 |
| <a id="pools-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>pools | 1.01 | 1 | 1.05 | mean | 100 |
| <a id="rounds-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>rounds-first | 14.5 | 13.6 | 15.4 | mean | 100 |
| <a id="rounds-keygen-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>rounds-keygen | 5 | 5 | 5 | mean | 5 |
| <a id="rounds-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>rounds-online | 14.5 | 13.6 | 15.4 | mean | 100 |
| <a id="rounds-online-p90-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>rounds-online-p90 | 16.3 | 13 | 26 | p90 | 100 |
| <a id="rounds-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>rounds-pool | 10 | 10 | 10 | mean | 5 |
| <a id="rounds-setup-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>rounds-setup | 24 | 24 | 24 | mean | 5 |
| <a id="runs-setup-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>runs-setup | 1 | 1 | 1 | mean | 5 |
| <a id="store-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>store | 29.6 MB | 29.6 MB | 29.6 MB | mean | 1 |
| <a id="store-engine-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>store-engine | 28.8 MB | 28.8 MB | 28.8 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>verify-time | 318 µs | 318 µs | 319 µs | median | 496 |
| <a id="wall-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall | 518 ms | 487 ms | 520 ms | median | 100 |
| <a id="wall-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-first | 518 ms | 487 ms | 520 ms | median | 100 |
| <a id="wall-install-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-install | 5.86 s | 5.82 s | 5.89 s | median | 5 |
| <a id="wall-keygen-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-keygen | 573 ms | 544 ms | 629 ms | median | 5 |
| <a id="wall-load-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-load | 78.4 ms | 78.1 ms | 79 ms | median | 5 |
| <a id="wall-make-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-make | 48.2 s | 47.5 s | 49.1 s | median | 5 |
| <a id="wall-new-set-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-new-set | 218 ms | 218 ms | 220 ms | median | 5 |
| <a id="wall-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-online | 518 ms | 487 ms | 520 ms | median | 100 |
| <a id="wall-online-p90-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-online-p90 | 582 ms | 474 ms | 933 ms | p90 | 100 |
| <a id="wall-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-pool | 116 ms | 116 ms | 131 ms | median | 5 |
| <a id="wall-setup-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-setup | 36 s | 35.7 s | 36.2 s | median | 5 |
| <a id="writes-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup1-generated1"></a>writes | 3.03 | 3 | 3.15 | mean | 100 |

<a id="t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>

## t = 13, n = 19, f = 12, row = 147, format = 87, signers = 13, blocks = 6, groups = 1, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 0

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>accept | 0.161 | 0.136 | 0.186 | mean | 870 |
| <a id="blocks-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>blocks | 1.45 | 1.3 | 1.65 | mean | 100 |
| <a id="bytes-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-first | 72.8 kB | 70.1 kB | 76.5 kB | mean | 100 |
| <a id="bytes-later-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-later | 72.8 kB | 70.1 kB | 76.5 kB | mean | 100 |
| <a id="bytes-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-online | 72.8 kB | 70.1 kB | 76.5 kB | mean | 100 |
| <a id="bytes-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-pool | 30.1 kB | 30.1 kB | 30.1 kB | mean | 5 |
| <a id="coordinator-bytes-later-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-later | 1.48 MB | 1.48 MB | 1.48 MB | mean | 100 |
| <a id="coordinator-bytes-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-online | 1.48 MB | 1.48 MB | 1.48 MB | mean | 100 |
| <a id="cpu-coordinator-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator | 48.4 ms | 44.3 ms | 50.4 ms | median | 100 |
| <a id="cpu-coordinator-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator-online | 48.4 ms | 44.3 ms | 50.4 ms | median | 100 |
| <a id="cpu-party-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party | 439 ms | 430 ms | 439 ms | median | 100 |
| <a id="cpu-party-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-first | 439 ms | 430 ms | 439 ms | median | 100 |
| <a id="cpu-party-mean-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean | 428 ms | 424 ms | 429 ms | median | 100 |
| <a id="cpu-party-mean-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean-online | 428 ms | 424 ms | 429 ms | median | 100 |
| <a id="cpu-party-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-online | 439 ms | 430 ms | 439 ms | median | 100 |
| <a id="cpu-party-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-pool | 119 ms | 114 ms | 121 ms | median | 5 |
| <a id="file-bytes-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>format-pass | 1 | 1 | 1 | mean | 100 |
| <a id="in-bytes-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-first | 114 kB | 114 kB | 114 kB | mean | 100 |
| <a id="in-bytes-later-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-later | 114 kB | 114 kB | 114 kB | mean | 100 |
| <a id="in-bytes-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-online | 114 kB | 114 kB | 114 kB | mean | 100 |
| <a id="in-bytes-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-pool | 46.7 kB | 46.7 kB | 46.7 kB | mean | 5 |
| <a id="pools-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>pools | 1 | 1 | 1 | mean | 100 |
| <a id="rounds-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-first | 14.3 | 13.9 | 14.9 | mean | 100 |
| <a id="rounds-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online | 14.3 | 13.9 | 14.9 | mean | 100 |
| <a id="rounds-online-p90-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online-p90 | 16.3 | 13 | 25 | p90 | 100 |
| <a id="rounds-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-pool | 10 | 10 | 10 | mean | 5 |
| <a id="store-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>store | 29.5 MB | 29.5 MB | 29.5 MB | mean | 1 |
| <a id="store-engine-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>store-engine | 28.8 MB | 28.8 MB | 28.8 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>verify-time | 319 µs | 318 µs | 319 µs | median | 496 |
| <a id="wall-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall | 509 ms | 502 ms | 526 ms | median | 100 |
| <a id="wall-first-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-first | 509 ms | 502 ms | 526 ms | median | 100 |
| <a id="wall-install-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-install | 5.88 s | 5.85 s | 5.89 s | median | 5 |
| <a id="wall-load-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-load | 79.9 ms | 79.9 ms | 80 ms | median | 5 |
| <a id="wall-make-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-make | 50 s | 50 s | 50.3 s | median | 5 |
| <a id="wall-new-set-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-new-set | 220 ms | 218 ms | 240 ms | median | 5 |
| <a id="wall-online-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-online | 509 ms | 502 ms | 526 ms | median | 100 |
| <a id="wall-online-p90-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-online-p90 | 590 ms | 500 ms | 778 ms | p90 | 100 |
| <a id="wall-pool-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-pool | 121 ms | 120 ms | 138 ms | median | 5 |
| <a id="writes-t13-n19-f12-row147-format87-signers13-blocks6-groups1-tree1-ahead1-hashed0-more0-setup0"></a>writes | 3 | 3 | 3 | mean | 100 |

<a id="t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>

## t = 17, n = 25, f = 16, row = 213, format = 65, signers = 17, blocks = 2, groups = 1, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 0

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>accept | 0.0033 | 0.00282 | 0.00368 | mean | 30294 |
| <a id="blocks-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>blocks | 1.98 | 1.5 | 2.4 | mean | 50 |
| <a id="bytes-first-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-first | 2.17 MB | 1.6 MB | 2.68 MB | mean | 50 |
| <a id="bytes-later-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-later | 2.17 MB | 1.6 MB | 2.68 MB | mean | 50 |
| <a id="bytes-online-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-online | 2.17 MB | 1.6 MB | 2.68 MB | mean | 50 |
| <a id="bytes-pool-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-pool | 605 kB | 605 kB | 605 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-later | 17.1 MB | 12.2 MB | 21.8 MB | mean | 50 |
| <a id="coordinator-bytes-online-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-online | 17.1 MB | 12.2 MB | 21.8 MB | mean | 50 |
| <a id="cpu-coordinator-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator | 3.05 s | 2.18 s | 3.14 s | median | 50 |
| <a id="cpu-coordinator-online-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator-online | 3.05 s | 2.18 s | 3.14 s | median | 50 |
| <a id="cpu-party-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party | 3.32 s | 2.53 s | 3.37 s | median | 50 |
| <a id="cpu-party-first-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-first | 3.32 s | 2.53 s | 3.37 s | median | 50 |
| <a id="cpu-party-mean-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean | 3.27 s | 2.47 s | 3.32 s | median | 50 |
| <a id="cpu-party-mean-online-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean-online | 3.27 s | 2.47 s | 3.32 s | median | 50 |
| <a id="cpu-party-online-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-online | 3.32 s | 2.53 s | 3.37 s | median | 50 |
| <a id="cpu-party-pool-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-pool | 661 ms | 633 ms | 693 ms | median | 5 |
| <a id="file-bytes-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>format-pass | 0.794 | 0.588 | 1 | mean | 63 |
| <a id="in-bytes-first-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-first | 1 MB | 719 kB | 1.28 MB | mean | 50 |
| <a id="in-bytes-later-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-later | 1 MB | 719 kB | 1.28 MB | mean | 50 |
| <a id="in-bytes-online-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-online | 1 MB | 719 kB | 1.28 MB | mean | 50 |
| <a id="in-bytes-pool-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-pool | 605 kB | 605 kB | 605 kB | mean | 5 |
| <a id="pools-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>pools | 1.42 | 1 | 1.8 | mean | 50 |
| <a id="rounds-first-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-first | 21.1 | 15.5 | 26.7 | mean | 50 |
| <a id="rounds-online-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online | 21.1 | 15.5 | 26.7 | mean | 50 |
| <a id="rounds-online-p90-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online-p90 | 32.4 | 15.5 | 76 | p90 | 50 |
| <a id="rounds-pool-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-pool | 11 | 11 | 11 | mean | 5 |
| <a id="store-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>store | 38.3 MB | 38.3 MB | 38.3 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>store-engine | 37.6 MB | 37.6 MB | 37.6 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>verify-time | 202 µs | 202 µs | 203 µs | median | 992 |
| <a id="wall-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall | 6.62 s | 4.93 s | 6.71 s | median | 50 |
| <a id="wall-first-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-first | 6.62 s | 4.93 s | 6.71 s | median | 50 |
| <a id="wall-install-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-install | 4.85 s | 4.69 s | 4.92 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-load | 108 ms | 107 ms | 108 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-make | 49.1 s | 48.7 s | 49.4 s | median | 5 |
| <a id="wall-online-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-online | 6.62 s | 4.93 s | 6.71 s | median | 50 |
| <a id="wall-online-p90-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-online-p90 | 11 s | 4.69 s | 21.9 s | p90 | 50 |
| <a id="wall-pool-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-pool | 710 ms | 674 ms | 758 ms | median | 5 |
| <a id="writes-t17-n25-f16-row213-format65-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>writes | 4.1 | 3 | 5.3 | mean | 50 |

<a id="t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>

## t = 17, n = 25, f = 16, row = 142, format = 87, signers = 17, blocks = 2, groups = 1, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 0

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>accept | 0.104 | 0.08 | 0.124 | mean | 1590 |
| <a id="blocks-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>blocks | 1.59 | 1.25 | 2 | mean | 100 |
| <a id="bytes-first-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-first | 99.4 kB | 86.5 kB | 115 kB | mean | 100 |
| <a id="bytes-later-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-later | 99.4 kB | 86.5 kB | 115 kB | mean | 100 |
| <a id="bytes-online-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-online | 99.4 kB | 86.5 kB | 115 kB | mean | 100 |
| <a id="bytes-pool-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>bytes-pool | 29.6 kB | 29.6 kB | 29.6 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-later | 2.48 MB | 2.39 MB | 2.6 MB | mean | 100 |
| <a id="coordinator-bytes-online-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-online | 2.48 MB | 2.39 MB | 2.6 MB | mean | 100 |
| <a id="cpu-coordinator-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator | 89.8 ms | 81.3 ms | 91.9 ms | median | 100 |
| <a id="cpu-coordinator-online-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator-online | 89.8 ms | 81.3 ms | 91.9 ms | median | 100 |
| <a id="cpu-party-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party | 583 ms | 579 ms | 600 ms | median | 100 |
| <a id="cpu-party-first-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-first | 583 ms | 579 ms | 600 ms | median | 100 |
| <a id="cpu-party-mean-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean | 569 ms | 564 ms | 588 ms | median | 100 |
| <a id="cpu-party-mean-online-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean-online | 569 ms | 564 ms | 588 ms | median | 100 |
| <a id="cpu-party-online-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-online | 583 ms | 579 ms | 600 ms | median | 100 |
| <a id="cpu-party-pool-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-pool | 131 ms | 131 ms | 132 ms | median | 5 |
| <a id="file-bytes-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>format-pass | 1 | 1 | 1 | mean | 100 |
| <a id="in-bytes-first-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-first | 146 kB | 140 kB | 153 kB | mean | 100 |
| <a id="in-bytes-later-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-later | 146 kB | 140 kB | 153 kB | mean | 100 |
| <a id="in-bytes-online-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-online | 146 kB | 140 kB | 153 kB | mean | 100 |
| <a id="in-bytes-pool-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-pool | 49.6 kB | 49.6 kB | 49.6 kB | mean | 5 |
| <a id="pools-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>pools | 1.16 | 1.05 | 1.3 | mean | 100 |
| <a id="rounds-first-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-first | 15.9 | 14.1 | 18.1 | mean | 100 |
| <a id="rounds-online-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online | 15.9 | 14.1 | 18.1 | mean | 100 |
| <a id="rounds-online-p90-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online-p90 | 26 | 13 | 42 | p90 | 100 |
| <a id="rounds-pool-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>rounds-pool | 10 | 10 | 10 | mean | 5 |
| <a id="store-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>store | 38.3 MB | 38.3 MB | 38.3 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>store-engine | 37.6 MB | 37.6 MB | 37.6 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>verify-time | 317 µs | 317 µs | 318 µs | median | 496 |
| <a id="wall-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall | 695 ms | 680 ms | 718 ms | median | 100 |
| <a id="wall-first-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-first | 695 ms | 680 ms | 718 ms | median | 100 |
| <a id="wall-install-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-install | 5.72 s | 5.67 s | 5.72 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-load | 103 ms | 102 ms | 103 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-make | 48.7 s | 48.7 s | 49.5 s | median | 5 |
| <a id="wall-new-set-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-new-set | 806 ms | 801 ms | 808 ms | median | 5 |
| <a id="wall-online-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-online | 695 ms | 680 ms | 718 ms | median | 100 |
| <a id="wall-online-p90-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-online-p90 | 946 ms | 628 ms | 1.34 s | p90 | 100 |
| <a id="wall-pool-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>wall-pool | 136 ms | 136 ms | 138 ms | median | 5 |
| <a id="writes-t17-n25-f16-row142-format87-signers17-blocks2-groups1-tree1-ahead1-hashed0-more0-setup0"></a>writes | 3.32 | 3.1 | 3.6 | mean | 100 |

<a id="t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>

## t = 17, n = 25, f = 16, row = 142, format = 87, signers = 17, blocks = 5, groups = 2, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 0, disk = synced

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>accept | 0.0926 | 0.0814 | 0.105 | mean | 810 |
| <a id="blocks-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>blocks | 1.62 | 1.52 | 1.72 | mean | 50 |
| <a id="bytes-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>bytes-first | 115 kB | 112 kB | 118 kB | mean | 50 |
| <a id="bytes-later-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>bytes-later | 115 kB | 112 kB | 118 kB | mean | 50 |
| <a id="bytes-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>bytes-online | 115 kB | 112 kB | 118 kB | mean | 50 |
| <a id="bytes-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>bytes-pool | 47.7 kB | 47.7 kB | 47.7 kB | mean | 6 |
| <a id="coordinator-bytes-later-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>coordinator-bytes-later | 2.71 MB | 2.7 MB | 2.71 MB | mean | 50 |
| <a id="coordinator-bytes-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>coordinator-bytes-online | 2.71 MB | 2.7 MB | 2.71 MB | mean | 50 |
| <a id="cpu-coordinator-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-coordinator | 93.5 ms | 90.5 ms | 96.5 ms | median | 50 |
| <a id="cpu-coordinator-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-coordinator-online | 93.5 ms | 90.5 ms | 96.5 ms | median | 50 |
| <a id="cpu-party-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party | 605 ms | 602 ms | 608 ms | median | 50 |
| <a id="cpu-party-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-first | 605 ms | 602 ms | 608 ms | median | 50 |
| <a id="cpu-party-mean-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-mean | 600 ms | 598 ms | 603 ms | median | 50 |
| <a id="cpu-party-mean-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-mean-online | 600 ms | 598 ms | 603 ms | median | 50 |
| <a id="cpu-party-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-online | 605 ms | 602 ms | 608 ms | median | 50 |
| <a id="cpu-party-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>cpu-party-pool | 153 ms | 153 ms | 153 ms | median | 6 |
| <a id="file-bytes-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>format-pass | 1 | 1 | 1 | mean | 50 |
| <a id="in-bytes-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>in-bytes-first | 159 kB | 159 kB | 160 kB | mean | 50 |
| <a id="in-bytes-later-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>in-bytes-later | 159 kB | 159 kB | 160 kB | mean | 50 |
| <a id="in-bytes-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>in-bytes-online | 159 kB | 159 kB | 160 kB | mean | 50 |
| <a id="in-bytes-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>in-bytes-pool | 69.1 kB | 69.1 kB | 69.1 kB | mean | 6 |
| <a id="pools-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>pools | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>rounds-first | 14.9 | 14.6 | 15.2 | mean | 50 |
| <a id="rounds-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>rounds-online | 14.9 | 14.6 | 15.2 | mean | 50 |
| <a id="rounds-online-p90-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>rounds-online-p90 | 19 | 13 | 25 | p90 | 50 |
| <a id="rounds-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>rounds-pool | 10 | 10 | 10 | mean | 6 |
| <a id="store-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>store | 38.3 MB | 38.3 MB | 38.3 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>store-engine | 37.6 MB | 37.6 MB | 37.6 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>verify-time | 318 µs | 318 µs | 319 µs | median | 496 |
| <a id="wall-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall | 723 ms | 715 ms | 730 ms | median | 50 |
| <a id="wall-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-first | 723 ms | 715 ms | 730 ms | median | 50 |
| <a id="wall-install-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-install | 5.83 s | 5.79 s | 5.88 s | median | 2 |
| <a id="wall-load-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-load | 123 ms | 116 ms | 130 ms | median | 2 |
| <a id="wall-make-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-make | 49.1 s | 49 s | 49.1 s | median | 2 |
| <a id="wall-new-set-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-new-set | 933 ms | 865 ms | 1 s | median | 2 |
| <a id="wall-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-online | 723 ms | 715 ms | 730 ms | median | 50 |
| <a id="wall-online-p90-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-online-p90 | 845 ms | 677 ms | 1.04 s | p90 | 50 |
| <a id="wall-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>wall-pool | 164 ms | 164 ms | 166 ms | median | 6 |
| <a id="writes-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0-disk-synced"></a>writes | 3 | 3 | 3 | mean | 50 |

<a id="t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>

## t = 17, n = 25, f = 16, row = 142, format = 87, signers = 17, blocks = 5, groups = 2, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 1, generated = 1

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>accept | 0.103 | 0.0692 | 0.136 | mean | 1520 |
| <a id="blocks-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>blocks | 1.52 | 1.25 | 1.95 | mean | 100 |
| <a id="bytes-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>bytes-first | 112 kB | 104 kB | 125 kB | mean | 100 |
| <a id="bytes-keygen-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>bytes-keygen | 136 kB | 136 kB | 136 kB | mean | 5 |
| <a id="bytes-later-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>bytes-later | 112 kB | 104 kB | 125 kB | mean | 100 |
| <a id="bytes-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>bytes-online | 112 kB | 104 kB | 125 kB | mean | 100 |
| <a id="bytes-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>bytes-pool | 47.7 kB | 47.7 kB | 47.7 kB | mean | 5 |
| <a id="bytes-setup-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>bytes-setup | 45.9 MB | 45.9 MB | 45.9 MB | mean | 5 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>coordinator-bytes-keygen | 9.82 MB | 9.82 MB | 9.82 MB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>coordinator-bytes-later | 2.7 MB | 2.69 MB | 2.72 MB | mean | 100 |
| <a id="coordinator-bytes-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>coordinator-bytes-online | 2.7 MB | 2.69 MB | 2.72 MB | mean | 100 |
| <a id="coordinator-bytes-setup-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>coordinator-bytes-setup | 909 MB | 909 MB | 909 MB | mean | 5 |
| <a id="cpu-coordinator-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-coordinator | 86.6 ms | 77.9 ms | 91.5 ms | median | 100 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-coordinator-keygen | 15.2 ms | 15.1 ms | 15.5 ms | median | 5 |
| <a id="cpu-coordinator-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-coordinator-online | 86.6 ms | 77.9 ms | 91.5 ms | median | 100 |
| <a id="cpu-coordinator-setup-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-coordinator-setup | 1.72 s | 1.71 s | 1.73 s | median | 5 |
| <a id="cpu-party-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party | 591 ms | 584 ms | 604 ms | median | 100 |
| <a id="cpu-party-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-first | 591 ms | 584 ms | 604 ms | median | 100 |
| <a id="cpu-party-keygen-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-keygen | 1.79 s | 1.72 s | 2.41 s | median | 5 |
| <a id="cpu-party-mean-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-mean | 581 ms | 573 ms | 590 ms | median | 100 |
| <a id="cpu-party-mean-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-mean-online | 581 ms | 573 ms | 590 ms | median | 100 |
| <a id="cpu-party-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-online | 591 ms | 584 ms | 604 ms | median | 100 |
| <a id="cpu-party-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-pool | 216 ms | 201 ms | 219 ms | median | 5 |
| <a id="cpu-party-setup-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>cpu-party-setup | 44.2 s | 43.9 s | 44.3 s | median | 5 |
| <a id="file-bytes-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>format-pass | 1 | 1 | 1 | mean | 100 |
| <a id="in-bytes-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>in-bytes-first | 159 kB | 158 kB | 160 kB | mean | 100 |
| <a id="in-bytes-keygen-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>in-bytes-keygen | 393 kB | 393 kB | 393 kB | mean | 5 |
| <a id="in-bytes-later-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>in-bytes-later | 159 kB | 158 kB | 160 kB | mean | 100 |
| <a id="in-bytes-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>in-bytes-online | 159 kB | 158 kB | 160 kB | mean | 100 |
| <a id="in-bytes-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>in-bytes-pool | 69.1 kB | 69.1 kB | 69.1 kB | mean | 5 |
| <a id="in-bytes-setup-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>in-bytes-setup | 36.4 MB | 36.4 MB | 36.4 MB | mean | 5 |
| <a id="mean-bytes-keygen-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>mean-bytes-keygen | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="mean-bytes-setup-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>mean-bytes-setup | 45.9 MB | 45.9 MB | 45.9 MB | mean | 5 |
| <a id="mean-in-bytes-keygen-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>mean-in-bytes-keygen | 393 kB | 393 kB | 393 kB | mean | 5 |
| <a id="mean-in-bytes-setup-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>mean-in-bytes-setup | 36.4 MB | 36.4 MB | 36.4 MB | mean | 5 |
| <a id="pools-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>pools | 1 | 1 | 1 | mean | 100 |
| <a id="rounds-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>rounds-first | 14.6 | 13.8 | 15.8 | mean | 100 |
| <a id="rounds-keygen-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>rounds-keygen | 5 | 5 | 5 | mean | 5 |
| <a id="rounds-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>rounds-online | 14.6 | 13.8 | 15.8 | mean | 100 |
| <a id="rounds-online-p90-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>rounds-online-p90 | 16.3 | 13 | 25 | p90 | 100 |
| <a id="rounds-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>rounds-pool | 10 | 10 | 10 | mean | 5 |
| <a id="rounds-setup-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>rounds-setup | 24 | 24 | 24 | mean | 5 |
| <a id="runs-setup-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>runs-setup | 1 | 1 | 1 | mean | 5 |
| <a id="store-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>store | 38.5 MB | 38.5 MB | 38.5 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>store-engine | 37.6 MB | 37.6 MB | 37.6 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>verify-time | 318 µs | 317 µs | 320 µs | median | 496 |
| <a id="wall-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall | 701 ms | 676 ms | 741 ms | median | 100 |
| <a id="wall-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-first | 701 ms | 676 ms | 741 ms | median | 100 |
| <a id="wall-install-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-install | 5.85 s | 5.83 s | 5.87 s | median | 5 |
| <a id="wall-keygen-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-keygen | 1.81 s | 1.74 s | 2.45 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-load | 135 ms | 134 ms | 135 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-make | 49.6 s | 48.1 s | 49.9 s | median | 5 |
| <a id="wall-new-set-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-new-set | 798 ms | 776 ms | 854 ms | median | 5 |
| <a id="wall-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-online | 701 ms | 676 ms | 741 ms | median | 100 |
| <a id="wall-online-p90-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-online-p90 | 825 ms | 668 ms | 1.04 s | p90 | 100 |
| <a id="wall-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-pool | 248 ms | 221 ms | 276 ms | median | 5 |
| <a id="wall-setup-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>wall-setup | 47.4 s | 47.3 s | 47.5 s | median | 5 |
| <a id="writes-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup1-generated1"></a>writes | 3 | 3 | 3 | mean | 100 |

<a id="t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>

## t = 17, n = 25, f = 16, row = 141, format = 87, signers = 17, blocks = 5, groups = 2, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 0

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>accept | 0.0718 | 0.057 | 0.1 | mean | 2076 |
| <a id="blocks-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>blocks | 1.73 | 1.5 | 1.9 | mean | 100 |
| <a id="bytes-first-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>bytes-first | 137 kB | 128 kB | 145 kB | mean | 100 |
| <a id="bytes-later-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>bytes-later | 137 kB | 128 kB | 145 kB | mean | 100 |
| <a id="bytes-online-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>bytes-online | 137 kB | 128 kB | 145 kB | mean | 100 |
| <a id="bytes-pool-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>bytes-pool | 54 kB | 54 kB | 54 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-later | 2.89 MB | 2.81 MB | 2.96 MB | mean | 100 |
| <a id="coordinator-bytes-online-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-online | 2.89 MB | 2.81 MB | 2.96 MB | mean | 100 |
| <a id="cpu-coordinator-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator | 122 ms | 105 ms | 128 ms | median | 100 |
| <a id="cpu-coordinator-online-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator-online | 122 ms | 105 ms | 128 ms | median | 100 |
| <a id="cpu-party-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party | 640 ms | 628 ms | 655 ms | median | 100 |
| <a id="cpu-party-first-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-first | 640 ms | 628 ms | 655 ms | median | 100 |
| <a id="cpu-party-mean-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean | 621 ms | 617 ms | 639 ms | median | 100 |
| <a id="cpu-party-mean-online-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean-online | 621 ms | 617 ms | 639 ms | median | 100 |
| <a id="cpu-party-online-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-online | 640 ms | 628 ms | 655 ms | median | 100 |
| <a id="cpu-party-pool-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-pool | 162 ms | 161 ms | 164 ms | median | 5 |
| <a id="file-bytes-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>format-pass | 0.971 | 0.952 | 1 | mean | 103 |
| <a id="in-bytes-first-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-first | 170 kB | 165 kB | 175 kB | mean | 100 |
| <a id="in-bytes-later-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-later | 170 kB | 165 kB | 175 kB | mean | 100 |
| <a id="in-bytes-online-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-online | 170 kB | 165 kB | 175 kB | mean | 100 |
| <a id="in-bytes-pool-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-pool | 74.9 kB | 74.9 kB | 74.9 kB | mean | 5 |
| <a id="pools-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>pools | 1.02 | 1 | 1.05 | mean | 100 |
| <a id="rounds-first-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>rounds-first | 15.4 | 14.7 | 16.2 | mean | 100 |
| <a id="rounds-online-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online | 15.4 | 14.7 | 16.2 | mean | 100 |
| <a id="rounds-online-p90-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online-p90 | 19 | 13 | 41 | p90 | 100 |
| <a id="rounds-pool-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>rounds-pool | 10 | 10 | 10 | mean | 5 |
| <a id="store-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>store | 38.3 MB | 38.3 MB | 38.3 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>store-engine | 37.6 MB | 37.6 MB | 37.6 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>verify-time | 318 µs | 317 µs | 318 µs | median | 496 |
| <a id="wall-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall | 782 ms | 780 ms | 805 ms | median | 100 |
| <a id="wall-first-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-first | 782 ms | 780 ms | 805 ms | median | 100 |
| <a id="wall-install-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-install | 6.02 s | 5.96 s | 6.29 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-load | 103 ms | 103 ms | 104 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-make | 51.5 s | 49.9 s | 51.8 s | median | 5 |
| <a id="wall-new-set-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-new-set | 746 ms | 744 ms | 760 ms | median | 5 |
| <a id="wall-online-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-online | 782 ms | 780 ms | 805 ms | median | 100 |
| <a id="wall-online-p90-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-online-p90 | 966 ms | 697 ms | 1.89 s | p90 | 100 |
| <a id="wall-pool-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-pool | 169 ms | 167 ms | 172 ms | median | 5 |
| <a id="writes-t17-n25-f16-row141-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>writes | 3.07 | 3 | 3.15 | mean | 100 |

<a id="t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>

## t = 17, n = 25, f = 16, row = 142, format = 87, signers = 17, blocks = 5, groups = 2, tree = 1, ahead = 1, hashed = 0, more = 0, setup = 0

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>accept | 0.0943 | 0.0818 | 0.112 | mean | 1580 |
| <a id="blocks-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>blocks | 1.58 | 1.25 | 1.7 | mean | 100 |
| <a id="bytes-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>bytes-first | 114 kB | 104 kB | 118 kB | mean | 100 |
| <a id="bytes-later-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>bytes-later | 114 kB | 104 kB | 118 kB | mean | 100 |
| <a id="bytes-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>bytes-online | 114 kB | 104 kB | 118 kB | mean | 100 |
| <a id="bytes-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>bytes-pool | 47.7 kB | 47.7 kB | 47.7 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-later | 2.72 MB | 2.69 MB | 2.78 MB | mean | 100 |
| <a id="coordinator-bytes-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>coordinator-bytes-online | 2.72 MB | 2.69 MB | 2.78 MB | mean | 100 |
| <a id="cpu-coordinator-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator | 95.4 ms | 89.7 ms | 95.4 ms | median | 100 |
| <a id="cpu-coordinator-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-coordinator-online | 95.4 ms | 89.7 ms | 95.4 ms | median | 100 |
| <a id="cpu-party-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party | 617 ms | 608 ms | 618 ms | median | 100 |
| <a id="cpu-party-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-first | 617 ms | 608 ms | 618 ms | median | 100 |
| <a id="cpu-party-mean-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean | 601 ms | 598 ms | 606 ms | median | 100 |
| <a id="cpu-party-mean-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-mean-online | 601 ms | 598 ms | 606 ms | median | 100 |
| <a id="cpu-party-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-online | 617 ms | 608 ms | 618 ms | median | 100 |
| <a id="cpu-party-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>cpu-party-pool | 157 ms | 155 ms | 160 ms | median | 5 |
| <a id="file-bytes-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>format-pass | 0.99 | 0.952 | 1 | mean | 101 |
| <a id="in-bytes-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-first | 160 kB | 158 kB | 164 kB | mean | 100 |
| <a id="in-bytes-later-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-later | 160 kB | 158 kB | 164 kB | mean | 100 |
| <a id="in-bytes-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-online | 160 kB | 158 kB | 164 kB | mean | 100 |
| <a id="in-bytes-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>in-bytes-pool | 69.1 kB | 69.1 kB | 69.1 kB | mean | 5 |
| <a id="pools-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>pools | 1 | 1 | 1 | mean | 100 |
| <a id="rounds-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>rounds-first | 14.8 | 13.8 | 15.2 | mean | 100 |
| <a id="rounds-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online | 14.8 | 13.8 | 15.2 | mean | 100 |
| <a id="rounds-online-p90-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>rounds-online-p90 | 19 | 13 | 28 | p90 | 100 |
| <a id="rounds-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>rounds-pool | 10 | 10 | 10 | mean | 5 |
| <a id="store-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>store | 38.3 MB | 38.3 MB | 38.3 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>store-engine | 37.6 MB | 37.6 MB | 37.6 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>verify-time | 317 µs | 316 µs | 317 µs | median | 496 |
| <a id="wall-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall | 733 ms | 733 ms | 836 ms | median | 100 |
| <a id="wall-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-first | 733 ms | 733 ms | 836 ms | median | 100 |
| <a id="wall-install-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-install | 5.74 s | 5.73 s | 5.9 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-load | 107 ms | 102 ms | 121 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-make | 49.3 s | 48.9 s | 49.7 s | median | 5 |
| <a id="wall-new-set-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-new-set | 879 ms | 803 ms | 1.05 s | median | 5 |
| <a id="wall-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-online | 733 ms | 733 ms | 836 ms | median | 100 |
| <a id="wall-online-p90-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-online-p90 | 952 ms | 731 ms | 1.4 s | p90 | 100 |
| <a id="wall-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>wall-pool | 164 ms | 158 ms | 173 ms | median | 5 |
| <a id="writes-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed0-more0-setup0"></a>writes | 3.01 | 3 | 3.05 | mean | 100 |

<a id="t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>

## t = 17, n = 25, f = 16, row = 142, format = 87, signers = 17, blocks = 5, groups = 2, tree = 1, ahead = 1, hashed = 1, more = 0, setup = 0

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>accept | 0.1 | 0.0912 | 0.113 | mean | 1500 |
| <a id="blocks-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>blocks | 1.5 | 1.2 | 1.7 | mean | 100 |
| <a id="bytes-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>bytes-first | 112 kB | 103 kB | 119 kB | mean | 100 |
| <a id="bytes-later-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>bytes-later | 112 kB | 103 kB | 119 kB | mean | 100 |
| <a id="bytes-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>bytes-online | 112 kB | 103 kB | 119 kB | mean | 100 |
| <a id="bytes-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>bytes-pool | 48.4 kB | 48.4 kB | 48.4 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>coordinator-bytes-later | 2.84 MB | 2.81 MB | 2.91 MB | mean | 100 |
| <a id="coordinator-bytes-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>coordinator-bytes-online | 2.84 MB | 2.81 MB | 2.91 MB | mean | 100 |
| <a id="cpu-coordinator-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>cpu-coordinator | 85.7 ms | 78.3 ms | 95.8 ms | median | 100 |
| <a id="cpu-coordinator-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>cpu-coordinator-online | 85.7 ms | 78.3 ms | 95.8 ms | median | 100 |
| <a id="cpu-party-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>cpu-party | 607 ms | 603 ms | 613 ms | median | 100 |
| <a id="cpu-party-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>cpu-party-first | 607 ms | 603 ms | 613 ms | median | 100 |
| <a id="cpu-party-mean-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>cpu-party-mean | 591 ms | 586 ms | 600 ms | median | 100 |
| <a id="cpu-party-mean-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>cpu-party-mean-online | 591 ms | 586 ms | 600 ms | median | 100 |
| <a id="cpu-party-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>cpu-party-online | 607 ms | 603 ms | 613 ms | median | 100 |
| <a id="cpu-party-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>cpu-party-pool | 176 ms | 172 ms | 179 ms | median | 5 |
| <a id="file-bytes-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>format-pass | 0.99 | 0.952 | 1 | mean | 101 |
| <a id="in-bytes-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>in-bytes-first | 167 kB | 165 kB | 171 kB | mean | 100 |
| <a id="in-bytes-later-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>in-bytes-later | 167 kB | 165 kB | 171 kB | mean | 100 |
| <a id="in-bytes-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>in-bytes-online | 167 kB | 165 kB | 171 kB | mean | 100 |
| <a id="in-bytes-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>in-bytes-pool | 76.6 kB | 76.6 kB | 76.6 kB | mean | 5 |
| <a id="pools-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>pools | 1 | 1 | 1 | mean | 100 |
| <a id="rounds-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>rounds-first | 13.5 | 12.6 | 14.2 | mean | 100 |
| <a id="rounds-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>rounds-online | 13.5 | 12.6 | 14.2 | mean | 100 |
| <a id="rounds-online-p90-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>rounds-online-p90 | 15 | 12 | 24 | p90 | 100 |
| <a id="rounds-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>rounds-pool | 9 | 9 | 9 | mean | 5 |
| <a id="store-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>store | 38.3 MB | 38.3 MB | 38.3 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>store-engine | 37.6 MB | 37.6 MB | 37.6 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>verify-time | 321 µs | 318 µs | 328 µs | median | 496 |
| <a id="wall-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>wall | 721 ms | 707 ms | 736 ms | median | 100 |
| <a id="wall-first-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>wall-first | 721 ms | 707 ms | 736 ms | median | 100 |
| <a id="wall-install-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>wall-install | 5.78 s | 5.75 s | 5.89 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>wall-load | 104 ms | 104 ms | 106 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>wall-make | 49 s | 48.8 s | 49.5 s | median | 5 |
| <a id="wall-new-set-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>wall-new-set | 805 ms | 800 ms | 806 ms | median | 5 |
| <a id="wall-online-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>wall-online | 721 ms | 707 ms | 736 ms | median | 100 |
| <a id="wall-online-p90-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>wall-online-p90 | 781 ms | 678 ms | 1.17 s | p90 | 100 |
| <a id="wall-pool-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>wall-pool | 180 ms | 179 ms | 192 ms | median | 5 |
| <a id="writes-t17-n25-f16-row142-format87-signers17-blocks5-groups2-tree1-ahead1-hashed1-more0-setup0"></a>writes | 3.01 | 3 | 3.05 | mean | 100 |
