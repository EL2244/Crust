# Measured costs: Glaze on a lasting engine key

Signing keys are dealt for one or two listed sets and checked on them, or generated on groups with generated = 1. With setup = 1 all parties make the store, and the set-up rows hold all its runs for one store. At 13 of 19 with generated = 1, one of six runs ended early. Otherwise the store is dealt. Each pool starts when the message arrives, so all its bytes, rounds and work count as online. A pool that yields no signature is followed by another, and its cost counts. With more = 0 each signature is the first on its pool, and the first-signature rows hold their mean, with no part of the set-up. The pool rows hold a session in which no block is used. Marks are kept in memory unless the setting names a disk. Each repeat uses a new key, file and store. The file is made once per key and has its own rows, as do the set-up with setup = 1 and the key with generated = 1. Lengths of the parts of a joined message are left to the transport. See the [page](../../ideas/test-hidden/glaze-lasting-pool.md), [specification](../../specs/glaze-lasting.md), [glaze-lasting](../../code/glaze/lasting).

[The rules of counting](../README.md) hold for all rows, which show raw values unless the remark above says otherwise. The column Samples counts signatures, key generations, final blocks or the like, and is 0 where a chain finalizes no block. Low and High span the repeats (quartiles beside a median, extremes beside a mean) and equal the value after one repeat. A time such as wall-online is the median over runs of the mean over each run's signatures. A row ending in -p90 is the 90th percentile over single signatures, with their median as Low and their maximum as High. It can lie below the mean where fewer than a tenth of the signatures take much longer than the rest.

Words in the settings: *row*: the number of the row in specs/glaze-joined.md or specs/glaze-groups.md; *format*: ML-DSA-65 or ML-DSA-87; *kind*: 1 for the plain proof, 4 for the tossed one; *blocks*: blocks of a pool; *groups*: calls that a pool can check; *tree*: 1 for the prefix tree in the chain; *more*: further signatures on a pool while it lasts; *setup*: 1 if the parties made the store; *generated*: 1 if key generation made the signing key; *disk*: each write is synced to a folder, the parties run in turn, and the rows on the path hold the waits of writes on the disk, while key generation and the making and test of the file write nothing.

Costs of this design: *pools*: pools used for a signature; *blocks*: blocks used for a signature; *format-pass*: signatures over calls; *wall-new-set*: the key for a new set at the slowest member, from the store of the signing key; *store-pool*: with more above 0, what a signer frees when it ends a ready pool; *wall-load*: the load of store and marks; *store-engine*: the store of the engine; *store*: the same with the other files of the host, the signing key, the file of the steering and the pass of its test; *file-bytes*: bytes of this file; *wall-make*: time to make it on one core, once for a key, less all tests of files, also those that fail; *wall-install*: the test of this file at one place; *mean-bytes-keygen*: key generation, sent in the mean over the parties; *mean-in-bytes-keygen*: the same, received; *writes*: durable writes of a party for a signature; *runs-setup*: runs of the set-up for a store; *mean-bytes-setup*: the set-up, in the mean over the parties; *mean-in-bytes-setup*: the same, received; *coordinator-bytes-setup*: all that the coordinator sends in the set-up; *bytes-setup*: the set-up of the store; *in-bytes-setup*: the same, received; *rounds-setup*: rounds of the set-up; *cpu-party-setup*: a party's time in the set-up; *cpu-coordinator-setup*: the coordinator's time in the set-up; *wall-setup*: the critical path of the set-up.

The rows come from these runs, built with the flags `-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false`.

| Run | Command | How, on cores | Digest of the source |
| - | -: | -: | -: |
| <a id="run-1"></a>1 | `taskset -c 0-1 bash code/bench.sh glaze-lasting rows=211 kind=1 blocks=5 groups=2 disk=synced keys=2 signatures=50` | measured, 2 | `e6995da1d813` |
| <a id="run-2"></a>2 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=211 kind=1 blocks=5 groups=2 signatures=100` | measured, 8 | `e6995da1d813` |
| <a id="run-3"></a>3 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=211 kind=1 blocks=5 groups=2 setup=1 signatures=100` | measured, 8 | `e6995da1d813` |
| <a id="run-4"></a>4 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=211 kind=4 blocks=5 groups=2 signatures=100` | measured, 8 | `e6995da1d813` |
| <a id="run-5"></a>5 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=147 kind=4 blocks=5 groups=2 setup=1 signatures=100` | measured, 8 | `e6995da1d813` |
| <a id="run-6"></a>6 | `taskset -c 0-1 bash code/bench.sh glaze-lasting rows=147 kind=1 blocks=6 groups=1 disk=synced keys=2 signatures=50` | measured, 2 | `e6995da1d813` |
| <a id="run-7"></a>7 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=147 kind=1 blocks=6 groups=1 setup=1 generated=1 signatures=100` | measured, 8 | `e6995da1d813` |
| <a id="run-8"></a>8 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=147 kind=1 blocks=6 groups=1 signatures=100` | measured, 8 | `e6995da1d813` |
| <a id="run-9"></a>9 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=142 kind=4 blocks=12 groups=6 more=5 signatures=20` | measured, 8 | `e6995da1d813` |
| <a id="run-10"></a>10 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=142 kind=4 blocks=2 groups=1 signatures=100` | measured, 8 | `e6995da1d813` |
| <a id="run-11"></a>11 | `taskset -c 0-1 bash code/bench.sh glaze-lasting rows=142 kind=1 blocks=5 groups=2 disk=synced keys=2 signatures=50` | measured, 2 | `e6995da1d813` |
| <a id="run-12"></a>12 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=142 kind=1 blocks=5 groups=2 setup=1 generated=1 signatures=100` | measured, 8 | `e6995da1d813` |
| <a id="run-13"></a>13 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=141 kind=1 blocks=5 groups=2 signatures=100` | measured, 8 | `e6995da1d813` |
| <a id="run-14"></a>14 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=142 kind=1 blocks=5 groups=2 signatures=100` | measured, 8 | `e6995da1d813` |
| <a id="run-15"></a>15 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=141 kind=4 blocks=5 groups=2 signatures=100` | measured, 8 | `e6995da1d813` |
| <a id="run-16"></a>16 | `taskset -c 0-7 bash code/bench.sh glaze-lasting rows=142 kind=4 blocks=5 groups=2 setup=1 signatures=100` | measured, 8 | `e6995da1d813` |

<a id="t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>

## t = 7, n = 10, f = 6, row = 211, format = 65, signers = 7, kind = 1, blocks = 5, groups = 2, tree = 1, more = 0, setup = 0, disk = synced

[Run 1](#run-1)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>accept | 0.108 | 0.105 | 0.111 | mean | 790 |
| <a id="blocks-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>blocks | 1.58 | 1.4 | 1.76 | mean | 50 |
| <a id="bytes-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>bytes-first | 173 kB | 168 kB | 178 kB | mean | 50 |
| <a id="bytes-later-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>bytes-later | 173 kB | 168 kB | 178 kB | mean | 50 |
| <a id="bytes-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>bytes-online | 173 kB | 168 kB | 178 kB | mean | 50 |
| <a id="bytes-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>bytes-pool | 93.6 kB | 93.6 kB | 93.6 kB | mean | 6 |
| <a id="coordinator-bytes-later-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>coordinator-bytes-later | 2.08 MB | 2.05 MB | 2.11 MB | mean | 50 |
| <a id="coordinator-bytes-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>coordinator-bytes-online | 2.08 MB | 2.05 MB | 2.11 MB | mean | 50 |
| <a id="cpu-coordinator-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-coordinator | 69.4 ms | 66 ms | 72.8 ms | median | 50 |
| <a id="cpu-coordinator-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-coordinator-online | 69.4 ms | 66 ms | 72.8 ms | median | 50 |
| <a id="cpu-party-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-party | 603 ms | 601 ms | 606 ms | median | 50 |
| <a id="cpu-party-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-party-first | 603 ms | 601 ms | 606 ms | median | 50 |
| <a id="cpu-party-mean-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-party-mean | 600 ms | 597 ms | 604 ms | median | 50 |
| <a id="cpu-party-mean-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-party-mean-online | 600 ms | 597 ms | 604 ms | median | 50 |
| <a id="cpu-party-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-party-online | 603 ms | 601 ms | 606 ms | median | 50 |
| <a id="cpu-party-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-party-pool | 443 ms | 441 ms | 444 ms | median | 6 |
| <a id="file-bytes-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>format-pass | 0.98 | 0.962 | 1 | mean | 51 |
| <a id="in-bytes-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>in-bytes-first | 297 kB | 293 kB | 302 kB | mean | 50 |
| <a id="in-bytes-later-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>in-bytes-later | 297 kB | 293 kB | 302 kB | mean | 50 |
| <a id="in-bytes-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>in-bytes-online | 297 kB | 293 kB | 302 kB | mean | 50 |
| <a id="in-bytes-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>in-bytes-pool | 85.1 kB | 85.1 kB | 85.1 kB | mean | 6 |
| <a id="pools-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>pools | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>rounds-first | 16.8 | 16.2 | 17.4 | mean | 50 |
| <a id="rounds-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>rounds-online | 16.8 | 16.2 | 17.4 | mean | 50 |
| <a id="rounds-online-p90-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>rounds-online-p90 | 21 | 15 | 24 | p90 | 50 |
| <a id="rounds-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>rounds-pool | 12 | 12 | 12 | mean | 6 |
| <a id="store-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>store | 9.43 MB | 9.43 MB | 9.43 MB | mean | 1 |
| <a id="store-engine-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>store-engine | 8.76 MB | 8.76 MB | 8.76 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>verify-time | 202 µs | 202 µs | 203 µs | median | 992 |
| <a id="wall-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall | 696 ms | 691 ms | 702 ms | median | 50 |
| <a id="wall-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-first | 696 ms | 691 ms | 702 ms | median | 50 |
| <a id="wall-install-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-install | 4.57 s | 4.56 s | 4.58 s | median | 2 |
| <a id="wall-load-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-load | 33.2 ms | 32.7 ms | 33.8 ms | median | 2 |
| <a id="wall-make-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-make | 48.3 s | 48 s | 48.6 s | median | 2 |
| <a id="wall-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-online | 696 ms | 691 ms | 702 ms | median | 50 |
| <a id="wall-online-p90-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-online-p90 | 791 ms | 658 ms | 901 ms | p90 | 50 |
| <a id="wall-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-pool | 451 ms | 450 ms | 454 ms | median | 6 |
| <a id="writes-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>writes | 3.02 | 3 | 3.04 | mean | 50 |

<a id="t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>

## t = 7, n = 10, f = 6, row = 211, format = 65, signers = 7, kind = 1, blocks = 5, groups = 2, tree = 1, more = 0, setup = 0

[Run 2](#run-2)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>accept | 0.103 | 0.0806 | 0.125 | mean | 1460 |
| <a id="blocks-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>blocks | 1.46 | 1.25 | 1.6 | mean | 100 |
| <a id="bytes-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>bytes-first | 171 kB | 165 kB | 175 kB | mean | 100 |
| <a id="bytes-later-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>bytes-later | 171 kB | 165 kB | 175 kB | mean | 100 |
| <a id="bytes-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>bytes-online | 171 kB | 165 kB | 175 kB | mean | 100 |
| <a id="bytes-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>bytes-pool | 93.6 kB | 93.6 kB | 93.6 kB | mean | 5 |
| <a id="coordinator-bytes-later-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>coordinator-bytes-later | 2.09 MB | 2.05 MB | 2.13 MB | mean | 100 |
| <a id="coordinator-bytes-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>coordinator-bytes-online | 2.09 MB | 2.05 MB | 2.13 MB | mean | 100 |
| <a id="cpu-coordinator-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-coordinator | 65.6 ms | 62.6 ms | 68.4 ms | median | 100 |
| <a id="cpu-coordinator-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-coordinator-online | 65.6 ms | 62.6 ms | 68.4 ms | median | 100 |
| <a id="cpu-party-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party | 616 ms | 606 ms | 616 ms | median | 100 |
| <a id="cpu-party-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-first | 616 ms | 606 ms | 616 ms | median | 100 |
| <a id="cpu-party-mean-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-mean | 604 ms | 597 ms | 604 ms | median | 100 |
| <a id="cpu-party-mean-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-mean-online | 604 ms | 597 ms | 604 ms | median | 100 |
| <a id="cpu-party-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-online | 616 ms | 606 ms | 616 ms | median | 100 |
| <a id="cpu-party-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-pool | 458 ms | 458 ms | 459 ms | median | 5 |
| <a id="file-bytes-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>format-pass | 0.971 | 0.952 | 1 | mean | 103 |
| <a id="in-bytes-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-first | 299 kB | 293 kB | 304 kB | mean | 100 |
| <a id="in-bytes-later-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-later | 299 kB | 293 kB | 304 kB | mean | 100 |
| <a id="in-bytes-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-online | 299 kB | 293 kB | 304 kB | mean | 100 |
| <a id="in-bytes-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-pool | 85.1 kB | 85.1 kB | 85.1 kB | mean | 5 |
| <a id="pools-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>pools | 1 | 1 | 1 | mean | 100 |
| <a id="rounds-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>rounds-first | 16.5 | 15.8 | 16.9 | mean | 100 |
| <a id="rounds-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>rounds-online | 16.5 | 15.8 | 16.9 | mean | 100 |
| <a id="rounds-online-p90-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>rounds-online-p90 | 21 | 15 | 27 | p90 | 100 |
| <a id="rounds-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="store-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>store | 9.43 MB | 9.43 MB | 9.43 MB | mean | 1 |
| <a id="store-engine-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>store-engine | 8.76 MB | 8.76 MB | 8.76 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>verify-time | 202 µs | 201 µs | 203 µs | median | 992 |
| <a id="wall-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall | 707 ms | 695 ms | 709 ms | median | 100 |
| <a id="wall-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-first | 707 ms | 695 ms | 709 ms | median | 100 |
| <a id="wall-install-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-install | 4.8 s | 4.77 s | 5.02 s | median | 5 |
| <a id="wall-load-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-load | 27.8 ms | 27.7 ms | 27.8 ms | median | 5 |
| <a id="wall-make-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-make | 48.8 s | 48 s | 49 s | median | 5 |
| <a id="wall-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-online | 707 ms | 695 ms | 709 ms | median | 100 |
| <a id="wall-online-p90-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-online-p90 | 806 ms | 671 ms | 973 ms | p90 | 100 |
| <a id="wall-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-pool | 474 ms | 470 ms | 482 ms | median | 5 |
| <a id="writes-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup0"></a>writes | 3.03 | 3 | 3.05 | mean | 100 |

<a id="t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>

## t = 7, n = 10, f = 6, row = 211, format = 65, signers = 7, kind = 1, blocks = 5, groups = 2, tree = 1, more = 0, setup = 1

[Run 3](#run-3)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>accept | 0.107 | 0.0938 | 0.128 | mean | 1620 |
| <a id="blocks-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>blocks | 1.62 | 1.4 | 1.85 | mean | 100 |
| <a id="bytes-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>bytes-first | 175 kB | 168 kB | 181 kB | mean | 100 |
| <a id="bytes-later-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>bytes-later | 175 kB | 168 kB | 181 kB | mean | 100 |
| <a id="bytes-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>bytes-online | 175 kB | 168 kB | 181 kB | mean | 100 |
| <a id="bytes-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>bytes-pool | 93.6 kB | 93.6 kB | 93.6 kB | mean | 5 |
| <a id="bytes-setup-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>bytes-setup | 21.4 MB | 21.4 MB | 21.4 MB | mean | 5 |
| <a id="coordinator-bytes-later-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>coordinator-bytes-later | 2.1 MB | 2.05 MB | 2.22 MB | mean | 100 |
| <a id="coordinator-bytes-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>coordinator-bytes-online | 2.1 MB | 2.05 MB | 2.22 MB | mean | 100 |
| <a id="coordinator-bytes-setup-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>coordinator-bytes-setup | 167 MB | 167 MB | 167 MB | mean | 5 |
| <a id="cpu-coordinator-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>cpu-coordinator | 73.7 ms | 72.6 ms | 75 ms | median | 100 |
| <a id="cpu-coordinator-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>cpu-coordinator-online | 73.7 ms | 72.6 ms | 75 ms | median | 100 |
| <a id="cpu-coordinator-setup-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>cpu-coordinator-setup | 467 ms | 464 ms | 469 ms | median | 5 |
| <a id="cpu-party-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>cpu-party | 625 ms | 619 ms | 649 ms | median | 100 |
| <a id="cpu-party-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-first | 625 ms | 619 ms | 649 ms | median | 100 |
| <a id="cpu-party-mean-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-mean | 613 ms | 607 ms | 622 ms | median | 100 |
| <a id="cpu-party-mean-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-mean-online | 613 ms | 607 ms | 622 ms | median | 100 |
| <a id="cpu-party-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-online | 625 ms | 619 ms | 649 ms | median | 100 |
| <a id="cpu-party-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-pool | 469 ms | 462 ms | 489 ms | median | 5 |
| <a id="cpu-party-setup-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-setup | 13.7 s | 13.6 s | 13.8 s | median | 5 |
| <a id="file-bytes-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>format-pass | 0.971 | 0.909 | 1 | mean | 103 |
| <a id="in-bytes-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-first | 300 kB | 293 kB | 318 kB | mean | 100 |
| <a id="in-bytes-later-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-later | 300 kB | 293 kB | 318 kB | mean | 100 |
| <a id="in-bytes-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-online | 300 kB | 293 kB | 318 kB | mean | 100 |
| <a id="in-bytes-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-pool | 85.1 kB | 85.1 kB | 85.1 kB | mean | 5 |
| <a id="in-bytes-setup-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-setup | 16.7 MB | 16.7 MB | 16.7 MB | mean | 5 |
| <a id="mean-bytes-setup-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>mean-bytes-setup | 21.4 MB | 21.4 MB | 21.4 MB | mean | 5 |
| <a id="mean-in-bytes-setup-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>mean-in-bytes-setup | 16.7 MB | 16.7 MB | 16.7 MB | mean | 5 |
| <a id="pools-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>pools | 1.01 | 1 | 1.05 | mean | 100 |
| <a id="rounds-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>rounds-first | 17 | 16.2 | 17.7 | mean | 100 |
| <a id="rounds-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>rounds-online | 17 | 16.2 | 17.7 | mean | 100 |
| <a id="rounds-online-p90-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>rounds-online-p90 | 21 | 15 | 42 | p90 | 100 |
| <a id="rounds-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="rounds-setup-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>rounds-setup | 24 | 24 | 24 | mean | 5 |
| <a id="runs-setup-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>runs-setup | 1 | 1 | 1 | mean | 5 |
| <a id="store-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>store | 9.43 MB | 9.43 MB | 9.43 MB | mean | 1 |
| <a id="store-engine-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>store-engine | 8.76 MB | 8.76 MB | 8.76 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>verify-time | 202 µs | 202 µs | 203 µs | median | 992 |
| <a id="wall-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>wall | 739 ms | 727 ms | 757 ms | median | 100 |
| <a id="wall-first-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>wall-first | 739 ms | 727 ms | 757 ms | median | 100 |
| <a id="wall-install-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>wall-install | 5.36 s | 5.34 s | 5.49 s | median | 5 |
| <a id="wall-load-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>wall-load | 32.2 ms | 32.2 ms | 32.6 ms | median | 5 |
| <a id="wall-make-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>wall-make | 50.4 s | 49.2 s | 50.7 s | median | 5 |
| <a id="wall-online-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>wall-online | 739 ms | 727 ms | 757 ms | median | 100 |
| <a id="wall-online-p90-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>wall-online-p90 | 862 ms | 695 ms | 1.62 s | p90 | 100 |
| <a id="wall-pool-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>wall-pool | 484 ms | 472 ms | 499 ms | median | 5 |
| <a id="wall-setup-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>wall-setup | 15.6 s | 15.4 s | 15.8 s | median | 5 |
| <a id="writes-t7-n10-f6-row211-format65-signers7-kind1-blocks5-groups2-tree1-more0-setup1"></a>writes | 3.05 | 3 | 3.2 | mean | 100 |

<a id="t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>

## t = 7, n = 10, f = 6, row = 211, format = 65, signers = 7, kind = 4, blocks = 5, groups = 2, tree = 1, more = 0, setup = 0

[Run 4](#run-4)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>accept | 0.101 | 0.0821 | 0.12 | mean | 1500 |
| <a id="blocks-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>blocks | 1.5 | 1.25 | 1.95 | mean | 100 |
| <a id="bytes-first-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>bytes-first | 157 kB | 151 kB | 170 kB | mean | 100 |
| <a id="bytes-later-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>bytes-later | 157 kB | 151 kB | 170 kB | mean | 100 |
| <a id="bytes-online-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>bytes-online | 157 kB | 151 kB | 170 kB | mean | 100 |
| <a id="bytes-pool-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>bytes-pool | 90.8 kB | 90.8 kB | 90.8 kB | mean | 5 |
| <a id="coordinator-bytes-later-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>coordinator-bytes-later | 1.59 MB | 1.58 MB | 1.62 MB | mean | 100 |
| <a id="coordinator-bytes-online-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>coordinator-bytes-online | 1.59 MB | 1.58 MB | 1.62 MB | mean | 100 |
| <a id="cpu-coordinator-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-coordinator | 63.1 ms | 61.4 ms | 64.5 ms | median | 100 |
| <a id="cpu-coordinator-online-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-coordinator-online | 63.1 ms | 61.4 ms | 64.5 ms | median | 100 |
| <a id="cpu-party-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-party | 499 ms | 494 ms | 500 ms | median | 100 |
| <a id="cpu-party-first-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-first | 499 ms | 494 ms | 500 ms | median | 100 |
| <a id="cpu-party-mean-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-mean | 487 ms | 487 ms | 488 ms | median | 100 |
| <a id="cpu-party-mean-online-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-mean-online | 487 ms | 487 ms | 488 ms | median | 100 |
| <a id="cpu-party-online-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-online | 499 ms | 494 ms | 500 ms | median | 100 |
| <a id="cpu-party-pool-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-pool | 356 ms | 354 ms | 359 ms | median | 5 |
| <a id="file-bytes-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>format-pass | 0.99 | 0.952 | 1 | mean | 101 |
| <a id="in-bytes-first-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-first | 227 kB | 225 kB | 232 kB | mean | 100 |
| <a id="in-bytes-later-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-later | 227 kB | 225 kB | 232 kB | mean | 100 |
| <a id="in-bytes-online-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-online | 227 kB | 225 kB | 232 kB | mean | 100 |
| <a id="in-bytes-pool-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-pool | 84.4 kB | 84.4 kB | 84.4 kB | mean | 5 |
| <a id="pools-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>pools | 1.01 | 1 | 1.05 | mean | 100 |
| <a id="rounds-first-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>rounds-first | 17.6 | 16.8 | 19.3 | mean | 100 |
| <a id="rounds-online-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>rounds-online | 17.6 | 16.8 | 19.3 | mean | 100 |
| <a id="rounds-online-p90-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>rounds-online-p90 | 19.3 | 16 | 40 | p90 | 100 |
| <a id="rounds-pool-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="store-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>store | 9.43 MB | 9.43 MB | 9.43 MB | mean | 1 |
| <a id="store-engine-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>store-engine | 8.76 MB | 8.76 MB | 8.76 MB | mean | 1 |
| <a id="verify-bytes-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>verify-bytes | 3.31 kB | 3.31 kB | 3.31 kB | mean | 1 |
| <a id="verify-time-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>verify-time | 205 µs | 203 µs | 209 µs | median | 992 |
| <a id="wall-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall | 580 ms | 578 ms | 586 ms | median | 100 |
| <a id="wall-first-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-first | 580 ms | 578 ms | 586 ms | median | 100 |
| <a id="wall-install-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-install | 4.71 s | 4.54 s | 5.21 s | median | 5 |
| <a id="wall-load-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-load | 27.2 ms | 27.2 ms | 27.6 ms | median | 5 |
| <a id="wall-make-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-make | 51.3 s | 50.2 s | 53.9 s | median | 5 |
| <a id="wall-online-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-online | 580 ms | 578 ms | 586 ms | median | 100 |
| <a id="wall-online-p90-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-online-p90 | 646 ms | 553 ms | 1.3 s | p90 | 100 |
| <a id="wall-pool-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-pool | 370 ms | 368 ms | 375 ms | median | 5 |
| <a id="writes-t7-n10-f6-row211-format65-signers7-kind4-blocks5-groups2-tree1-more0-setup0"></a>writes | 3.03 | 3 | 3.1 | mean | 100 |

<a id="t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>

## t = 13, n = 19, f = 12, row = 147, format = 87, signers = 13, kind = 4, blocks = 5, groups = 2, tree = 1, more = 0, setup = 1

[Run 5](#run-5)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>accept | 0.17 | 0.146 | 0.229 | mean | 858 |
| <a id="blocks-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>blocks | 1.43 | 1.2 | 1.6 | mean | 100 |
| <a id="bytes-first-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>bytes-first | 149 kB | 146 kB | 155 kB | mean | 100 |
| <a id="bytes-later-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>bytes-later | 149 kB | 146 kB | 155 kB | mean | 100 |
| <a id="bytes-online-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>bytes-online | 149 kB | 146 kB | 155 kB | mean | 100 |
| <a id="bytes-pool-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>bytes-pool | 82.3 kB | 82.3 kB | 82.3 kB | mean | 5 |
| <a id="bytes-setup-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>bytes-setup | 30.8 MB | 30.8 MB | 30.8 MB | mean | 5 |
| <a id="coordinator-bytes-later-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>coordinator-bytes-later | 4.77 MB | 4.72 MB | 4.9 MB | mean | 100 |
| <a id="coordinator-bytes-online-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>coordinator-bytes-online | 4.77 MB | 4.72 MB | 4.9 MB | mean | 100 |
| <a id="coordinator-bytes-setup-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>coordinator-bytes-setup | 403 MB | 403 MB | 403 MB | mean | 5 |
| <a id="cpu-coordinator-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-coordinator | 47.9 ms | 47.6 ms | 54.4 ms | median | 100 |
| <a id="cpu-coordinator-online-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-coordinator-online | 47.9 ms | 47.6 ms | 54.4 ms | median | 100 |
| <a id="cpu-coordinator-setup-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-coordinator-setup | 984 ms | 970 ms | 994 ms | median | 5 |
| <a id="cpu-party-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party | 730 ms | 727 ms | 735 ms | median | 100 |
| <a id="cpu-party-first-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-first | 730 ms | 727 ms | 735 ms | median | 100 |
| <a id="cpu-party-mean-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-mean | 720 ms | 718 ms | 724 ms | median | 100 |
| <a id="cpu-party-mean-online-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-mean-online | 720 ms | 718 ms | 724 ms | median | 100 |
| <a id="cpu-party-online-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-online | 730 ms | 727 ms | 735 ms | median | 100 |
| <a id="cpu-party-pool-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-pool | 550 ms | 550 ms | 573 ms | median | 5 |
| <a id="cpu-party-setup-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-setup | 24.4 s | 24.1 s | 24.5 s | median | 5 |
| <a id="file-bytes-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>format-pass | 0.99 | 0.952 | 1 | mean | 101 |
| <a id="in-bytes-first-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-first | 367 kB | 363 kB | 377 kB | mean | 100 |
| <a id="in-bytes-later-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-later | 367 kB | 363 kB | 377 kB | mean | 100 |
| <a id="in-bytes-online-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-online | 367 kB | 363 kB | 377 kB | mean | 100 |
| <a id="in-bytes-pool-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-pool | 87 kB | 87 kB | 87 kB | mean | 5 |
| <a id="in-bytes-setup-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-setup | 21.2 MB | 21.2 MB | 21.2 MB | mean | 5 |
| <a id="mean-bytes-setup-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>mean-bytes-setup | 30.8 MB | 30.8 MB | 30.8 MB | mean | 5 |
| <a id="mean-in-bytes-setup-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>mean-in-bytes-setup | 21.2 MB | 21.2 MB | 21.2 MB | mean | 5 |
| <a id="pools-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>pools | 1.01 | 1 | 1.05 | mean | 100 |
| <a id="rounds-first-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>rounds-first | 17.4 | 16.8 | 18.2 | mean | 100 |
| <a id="rounds-online-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>rounds-online | 17.4 | 16.8 | 18.2 | mean | 100 |
| <a id="rounds-online-p90-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>rounds-online-p90 | 19 | 16 | 43 | p90 | 100 |
| <a id="rounds-pool-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="rounds-setup-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>rounds-setup | 24 | 24 | 24 | mean | 5 |
| <a id="runs-setup-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>runs-setup | 1 | 1 | 1 | mean | 5 |
| <a id="store-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>store | 15.8 MB | 15.8 MB | 15.8 MB | mean | 1 |
| <a id="store-engine-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>store-engine | 15.2 MB | 15.2 MB | 15.2 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>verify-time | 319 µs | 318 µs | 320 µs | median | 496 |
| <a id="wall-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall | 833 ms | 820 ms | 843 ms | median | 100 |
| <a id="wall-first-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-first | 833 ms | 820 ms | 843 ms | median | 100 |
| <a id="wall-install-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-install | 5.9 s | 5.76 s | 5.9 s | median | 5 |
| <a id="wall-load-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-load | 50.2 ms | 50 ms | 51.1 ms | median | 5 |
| <a id="wall-make-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-make | 49.2 s | 48.2 s | 50.7 s | median | 5 |
| <a id="wall-new-set-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-new-set | 220 ms | 218 ms | 230 ms | median | 5 |
| <a id="wall-online-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-online | 833 ms | 820 ms | 843 ms | median | 100 |
| <a id="wall-online-p90-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-online-p90 | 891 ms | 796 ms | 1.74 s | p90 | 100 |
| <a id="wall-pool-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-pool | 572 ms | 570 ms | 607 ms | median | 5 |
| <a id="wall-setup-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-setup | 26.6 s | 26.5 s | 26.6 s | median | 5 |
| <a id="writes-t13-n19-f12-row147-format87-signers13-kind4-blocks5-groups2-tree1-more0-setup1"></a>writes | 3.03 | 3 | 3.1 | mean | 100 |

<a id="t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>

## t = 13, n = 19, f = 12, row = 147, format = 87, signers = 13, kind = 1, blocks = 6, groups = 1, tree = 1, more = 0, setup = 0, disk = synced

[Run 6](#run-6)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>accept | 0.167 | 0.14 | 0.197 | mean | 498 |
| <a id="blocks-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>blocks | 1.66 | 1.56 | 1.76 | mean | 50 |
| <a id="bytes-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>bytes-first | 164 kB | 163 kB | 166 kB | mean | 50 |
| <a id="bytes-later-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>bytes-later | 164 kB | 163 kB | 166 kB | mean | 50 |
| <a id="bytes-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>bytes-online | 164 kB | 163 kB | 166 kB | mean | 50 |
| <a id="bytes-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>bytes-pool | 83.2 kB | 83.2 kB | 83.2 kB | mean | 6 |
| <a id="coordinator-bytes-later-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>coordinator-bytes-later | 6.44 MB | 6.44 MB | 6.45 MB | mean | 50 |
| <a id="coordinator-bytes-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>coordinator-bytes-online | 6.44 MB | 6.44 MB | 6.45 MB | mean | 50 |
| <a id="cpu-coordinator-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>cpu-coordinator | 60.8 ms | 59.3 ms | 62.3 ms | median | 50 |
| <a id="cpu-coordinator-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>cpu-coordinator-online | 60.8 ms | 59.3 ms | 62.3 ms | median | 50 |
| <a id="cpu-party-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>cpu-party | 875 ms | 875 ms | 875 ms | median | 50 |
| <a id="cpu-party-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>cpu-party-first | 875 ms | 875 ms | 875 ms | median | 50 |
| <a id="cpu-party-mean-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>cpu-party-mean | 873 ms | 872 ms | 874 ms | median | 50 |
| <a id="cpu-party-mean-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>cpu-party-mean-online | 873 ms | 872 ms | 874 ms | median | 50 |
| <a id="cpu-party-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>cpu-party-online | 875 ms | 875 ms | 875 ms | median | 50 |
| <a id="cpu-party-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>cpu-party-pool | 699 ms | 696 ms | 701 ms | median | 6 |
| <a id="file-bytes-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>format-pass | 1 | 1 | 1 | mean | 50 |
| <a id="in-bytes-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>in-bytes-first | 496 kB | 495 kB | 496 kB | mean | 50 |
| <a id="in-bytes-later-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>in-bytes-later | 496 kB | 495 kB | 496 kB | mean | 50 |
| <a id="in-bytes-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>in-bytes-online | 496 kB | 495 kB | 496 kB | mean | 50 |
| <a id="in-bytes-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>in-bytes-pool | 85 kB | 85 kB | 85 kB | mean | 6 |
| <a id="pools-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>pools | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>rounds-first | 17 | 16.7 | 17.3 | mean | 50 |
| <a id="rounds-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>rounds-online | 17 | 16.7 | 17.3 | mean | 50 |
| <a id="rounds-online-p90-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>rounds-online-p90 | 18.3 | 15 | 30 | p90 | 50 |
| <a id="rounds-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>rounds-pool | 12 | 12 | 12 | mean | 6 |
| <a id="store-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>store | 15.8 MB | 15.8 MB | 15.8 MB | mean | 1 |
| <a id="store-engine-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>store-engine | 15.2 MB | 15.2 MB | 15.2 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>verify-time | 319 µs | 318 µs | 319 µs | median | 496 |
| <a id="wall-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>wall | 968 ms | 966 ms | 970 ms | median | 50 |
| <a id="wall-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>wall-first | 968 ms | 966 ms | 970 ms | median | 50 |
| <a id="wall-install-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>wall-install | 5.91 s | 5.91 s | 5.91 s | median | 2 |
| <a id="wall-load-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>wall-load | 50.6 ms | 49.5 ms | 51.7 ms | median | 2 |
| <a id="wall-make-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>wall-make | 49.9 s | 48.9 s | 50.8 s | median | 2 |
| <a id="wall-new-set-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>wall-new-set | 221 ms | 221 ms | 222 ms | median | 2 |
| <a id="wall-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>wall-online | 968 ms | 966 ms | 970 ms | median | 50 |
| <a id="wall-online-p90-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>wall-online-p90 | 1.01 s | 939 ms | 1.23 s | p90 | 50 |
| <a id="wall-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>wall-pool | 712 ms | 709 ms | 719 ms | median | 6 |
| <a id="writes-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0-disk-synced"></a>writes | 3 | 3 | 3 | mean | 50 |

<a id="t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>

## t = 13, n = 19, f = 12, row = 147, format = 87, signers = 13, kind = 1, blocks = 6, groups = 1, tree = 1, more = 0, setup = 1, generated = 1

[Run 7](#run-7)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>accept | 0.178 | 0.156 | 0.21 | mean | 882 |
| <a id="blocks-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>blocks | 1.47 | 1.35 | 1.6 | mean | 100 |
| <a id="bytes-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>bytes-first | 161 kB | 159 kB | 163 kB | mean | 100 |
| <a id="bytes-keygen-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>bytes-keygen | 71.2 kB | 71.2 kB | 71.2 kB | mean | 5 |
| <a id="bytes-later-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>bytes-later | 161 kB | 159 kB | 163 kB | mean | 100 |
| <a id="bytes-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>bytes-online | 161 kB | 159 kB | 163 kB | mean | 100 |
| <a id="bytes-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>bytes-pool | 83.2 kB | 83.2 kB | 83.2 kB | mean | 5 |
| <a id="bytes-setup-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>bytes-setup | 33.1 MB | 30.8 MB | 42.5 MB | mean | 5 |
| <a id="coordinator-bytes-keygen-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>coordinator-bytes-keygen | 5.02 MB | 5.02 MB | 5.02 MB | mean | 5 |
| <a id="coordinator-bytes-later-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>coordinator-bytes-later | 6.44 MB | 6.44 MB | 6.44 MB | mean | 100 |
| <a id="coordinator-bytes-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>coordinator-bytes-online | 6.44 MB | 6.44 MB | 6.44 MB | mean | 100 |
| <a id="coordinator-bytes-setup-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>coordinator-bytes-setup | 436 MB | 403 MB | 570 MB | mean | 5 |
| <a id="cpu-coordinator-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>cpu-coordinator | 50.4 ms | 47.7 ms | 54.5 ms | median | 100 |
| <a id="cpu-coordinator-keygen-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>cpu-coordinator-keygen | 2.7 ms | 2.66 ms | 2.78 ms | median | 5 |
| <a id="cpu-coordinator-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>cpu-coordinator-online | 50.4 ms | 47.7 ms | 54.5 ms | median | 100 |
| <a id="cpu-coordinator-setup-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>cpu-coordinator-setup | 978 ms | 976 ms | 982 ms | median | 5 |
| <a id="cpu-party-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>cpu-party | 890 ms | 888 ms | 892 ms | median | 100 |
| <a id="cpu-party-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>cpu-party-first | 890 ms | 888 ms | 892 ms | median | 100 |
| <a id="cpu-party-keygen-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>cpu-party-keygen | 537 ms | 532 ms | 541 ms | median | 5 |
| <a id="cpu-party-mean-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>cpu-party-mean | 874 ms | 874 ms | 876 ms | median | 100 |
| <a id="cpu-party-mean-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>cpu-party-mean-online | 874 ms | 874 ms | 876 ms | median | 100 |
| <a id="cpu-party-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>cpu-party-online | 890 ms | 888 ms | 892 ms | median | 100 |
| <a id="cpu-party-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>cpu-party-pool | 694 ms | 693 ms | 697 ms | median | 5 |
| <a id="cpu-party-setup-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>cpu-party-setup | 24.3 s | 24.1 s | 24.8 s | median | 5 |
| <a id="file-bytes-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>format-pass | 1 | 1 | 1 | mean | 100 |
| <a id="in-bytes-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>in-bytes-first | 496 kB | 496 kB | 496 kB | mean | 100 |
| <a id="in-bytes-keygen-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>in-bytes-keygen | 264 kB | 264 kB | 264 kB | mean | 5 |
| <a id="in-bytes-later-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>in-bytes-later | 496 kB | 496 kB | 496 kB | mean | 100 |
| <a id="in-bytes-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>in-bytes-online | 496 kB | 496 kB | 496 kB | mean | 100 |
| <a id="in-bytes-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>in-bytes-pool | 85 kB | 85 kB | 85 kB | mean | 5 |
| <a id="in-bytes-setup-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>in-bytes-setup | 23 MB | 21.2 MB | 30 MB | mean | 5 |
| <a id="mean-bytes-keygen-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>mean-bytes-keygen | 70.8 kB | 70.8 kB | 70.8 kB | mean | 5 |
| <a id="mean-bytes-setup-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>mean-bytes-setup | 33.1 MB | 30.8 MB | 42.5 MB | mean | 5 |
| <a id="mean-in-bytes-keygen-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>mean-in-bytes-keygen | 264 kB | 264 kB | 264 kB | mean | 5 |
| <a id="mean-in-bytes-setup-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>mean-in-bytes-setup | 23 MB | 21.2 MB | 30 MB | mean | 5 |
| <a id="pools-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>pools | 1 | 1 | 1 | mean | 100 |
| <a id="rounds-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>rounds-first | 16.4 | 16.1 | 16.8 | mean | 100 |
| <a id="rounds-keygen-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>rounds-keygen | 5 | 5 | 5 | mean | 5 |
| <a id="rounds-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>rounds-online | 16.4 | 16.1 | 16.8 | mean | 100 |
| <a id="rounds-online-p90-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>rounds-online-p90 | 21 | 15 | 30 | p90 | 100 |
| <a id="rounds-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="rounds-setup-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>rounds-setup | 25.4 | 24 | 31 | mean | 5 |
| <a id="runs-setup-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>runs-setup | 1.2 | 1 | 2 | mean | 5 |
| <a id="store-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>store | 16 MB | 16 MB | 16 MB | mean | 1 |
| <a id="store-engine-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>store-engine | 15.2 MB | 15.2 MB | 15.2 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>verify-time | 318 µs | 318 µs | 319 µs | median | 496 |
| <a id="wall-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>wall | 999 ms | 991 ms | 1 s | median | 100 |
| <a id="wall-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>wall-first | 999 ms | 991 ms | 1 s | median | 100 |
| <a id="wall-install-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>wall-install | 5.76 s | 5.73 s | 5.9 s | median | 5 |
| <a id="wall-keygen-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>wall-keygen | 540 ms | 540 ms | 544 ms | median | 5 |
| <a id="wall-load-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>wall-load | 51 ms | 49.7 ms | 51.3 ms | median | 5 |
| <a id="wall-make-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>wall-make | 48.6 s | 48.6 s | 50.1 s | median | 5 |
| <a id="wall-new-set-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>wall-new-set | 219 ms | 218 ms | 233 ms | median | 5 |
| <a id="wall-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>wall-online | 999 ms | 991 ms | 1 s | median | 100 |
| <a id="wall-online-p90-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>wall-online-p90 | 1.08 s | 967 ms | 1.29 s | p90 | 100 |
| <a id="wall-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>wall-pool | 720 ms | 710 ms | 725 ms | median | 5 |
| <a id="wall-setup-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>wall-setup | 26 s | 25.9 s | 26.8 s | median | 5 |
| <a id="writes-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1"></a>writes | 3 | 3 | 3 | mean | 100 |

<a id="t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>

## t = 13, n = 19, f = 12, row = 147, format = 87, signers = 13, kind = 1, blocks = 6, groups = 1, tree = 1, more = 0, setup = 0

[Run 8](#run-8)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>accept | 0.157 | 0.13 | 0.204 | mean | 996 |
| <a id="blocks-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>blocks | 1.66 | 1.5 | 1.9 | mean | 100 |
| <a id="bytes-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>bytes-first | 166 kB | 162 kB | 169 kB | mean | 100 |
| <a id="bytes-later-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>bytes-later | 166 kB | 162 kB | 169 kB | mean | 100 |
| <a id="bytes-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>bytes-online | 166 kB | 162 kB | 169 kB | mean | 100 |
| <a id="bytes-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>bytes-pool | 83.2 kB | 83.2 kB | 83.2 kB | mean | 5 |
| <a id="coordinator-bytes-later-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>coordinator-bytes-later | 6.51 MB | 6.44 MB | 6.77 MB | mean | 100 |
| <a id="coordinator-bytes-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>coordinator-bytes-online | 6.51 MB | 6.44 MB | 6.77 MB | mean | 100 |
| <a id="cpu-coordinator-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>cpu-coordinator | 55.3 ms | 54.6 ms | 63 ms | median | 100 |
| <a id="cpu-coordinator-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>cpu-coordinator-online | 55.3 ms | 54.6 ms | 63 ms | median | 100 |
| <a id="cpu-party-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>cpu-party | 902 ms | 896 ms | 904 ms | median | 100 |
| <a id="cpu-party-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>cpu-party-first | 902 ms | 896 ms | 904 ms | median | 100 |
| <a id="cpu-party-mean-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>cpu-party-mean | 884 ms | 878 ms | 888 ms | median | 100 |
| <a id="cpu-party-mean-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>cpu-party-mean-online | 884 ms | 878 ms | 888 ms | median | 100 |
| <a id="cpu-party-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>cpu-party-online | 902 ms | 896 ms | 904 ms | median | 100 |
| <a id="cpu-party-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>cpu-party-pool | 697 ms | 695 ms | 772 ms | median | 5 |
| <a id="file-bytes-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>format-pass | 0.99 | 0.952 | 1 | mean | 101 |
| <a id="in-bytes-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>in-bytes-first | 501 kB | 496 kB | 520 kB | mean | 100 |
| <a id="in-bytes-later-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>in-bytes-later | 501 kB | 496 kB | 520 kB | mean | 100 |
| <a id="in-bytes-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>in-bytes-online | 501 kB | 496 kB | 520 kB | mean | 100 |
| <a id="in-bytes-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>in-bytes-pool | 85 kB | 85 kB | 85 kB | mean | 5 |
| <a id="pools-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>pools | 1.01 | 1 | 1.05 | mean | 100 |
| <a id="rounds-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>rounds-first | 17.1 | 16.5 | 17.7 | mean | 100 |
| <a id="rounds-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>rounds-online | 17.1 | 16.5 | 17.7 | mean | 100 |
| <a id="rounds-online-p90-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>rounds-online-p90 | 21.3 | 15 | 33 | p90 | 100 |
| <a id="rounds-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="store-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>store | 15.8 MB | 15.8 MB | 15.8 MB | mean | 1 |
| <a id="store-engine-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>store-engine | 15.2 MB | 15.2 MB | 15.2 MB | mean | 1 |
| <a id="verify-bytes-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>verify-time | 318 µs | 317 µs | 319 µs | median | 496 |
| <a id="wall-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>wall | 1.02 s | 1.01 s | 1.03 s | median | 100 |
| <a id="wall-first-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>wall-first | 1.02 s | 1.01 s | 1.03 s | median | 100 |
| <a id="wall-install-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>wall-install | 5.91 s | 5.77 s | 5.95 s | median | 5 |
| <a id="wall-load-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>wall-load | 44.8 ms | 44.5 ms | 45 ms | median | 5 |
| <a id="wall-make-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>wall-make | 49.8 s | 48.7 s | 50.2 s | median | 5 |
| <a id="wall-new-set-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>wall-new-set | 225 ms | 220 ms | 226 ms | median | 5 |
| <a id="wall-online-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>wall-online | 1.02 s | 1.01 s | 1.03 s | median | 100 |
| <a id="wall-online-p90-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>wall-online-p90 | 1.13 s | 970 ms | 1.95 s | p90 | 100 |
| <a id="wall-pool-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>wall-pool | 733 ms | 707 ms | 781 ms | median | 5 |
| <a id="writes-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup0"></a>writes | 3.03 | 3 | 3.15 | mean | 100 |

<a id="t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>

## t = 17, n = 25, f = 16, row = 142, format = 87, signers = 17, kind = 4, blocks = 12, groups = 6, tree = 1, more = 5, setup = 0

[Run 9](#run-9)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>accept | 0.0892 | 0.0714 | 0.109 | mean | 1850 |
| <a id="blocks-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>blocks | 1.61 | 1.38 | 1.91 | mean | 115 |
| <a id="bytes-later-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>bytes-later | 135 kB | 125 kB | 146 kB | mean | 115 |
| <a id="bytes-online-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>bytes-online | 135 kB | 125 kB | 146 kB | mean | 115 |
| <a id="bytes-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>bytes-pool | 239 kB | 239 kB | 239 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>coordinator-bytes-later | 7.11 MB | 6.91 MB | 7.55 MB | mean | 115 |
| <a id="coordinator-bytes-online-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>coordinator-bytes-online | 7.11 MB | 6.91 MB | 7.55 MB | mean | 115 |
| <a id="cpu-coordinator-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>cpu-coordinator | 92.9 ms | 86.8 ms | 96.6 ms | median | 115 |
| <a id="cpu-coordinator-online-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>cpu-coordinator-online | 92.9 ms | 86.8 ms | 96.6 ms | median | 115 |
| <a id="cpu-party-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>cpu-party | 458 ms | 442 ms | 482 ms | median | 115 |
| <a id="cpu-party-mean-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>cpu-party-mean | 452 ms | 439 ms | 477 ms | median | 115 |
| <a id="cpu-party-mean-online-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>cpu-party-mean-online | 452 ms | 439 ms | 477 ms | median | 115 |
| <a id="cpu-party-online-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>cpu-party-online | 458 ms | 442 ms | 482 ms | median | 115 |
| <a id="cpu-party-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>cpu-party-pool | 1.12 s | 1.12 s | 1.13 s | median | 5 |
| <a id="file-bytes-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>format-pass | 0.975 | 0.917 | 1 | mean | 118 |
| <a id="in-bytes-later-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>in-bytes-later | 418 kB | 407 kB | 444 kB | mean | 115 |
| <a id="in-bytes-online-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>in-bytes-online | 418 kB | 407 kB | 444 kB | mean | 115 |
| <a id="in-bytes-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>in-bytes-pool | 234 kB | 234 kB | 234 kB | mean | 5 |
| <a id="pools-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>pools | 0.174 | 0.167 | 0.182 | mean | 115 |
| <a id="rounds-online-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>rounds-online | 10.5 | 9.62 | 11.5 | mean | 115 |
| <a id="rounds-online-p90-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>rounds-online-p90 | 17.8 | 7 | 34 | p90 | 115 |
| <a id="rounds-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="store-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>store | 20.1 MB | 20.1 MB | 20.1 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>store-engine | 19.4 MB | 19.4 MB | 19.4 MB | mean | 1 |
| <a id="store-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>store-pool | 7.49 MB | 7.49 MB | 7.49 MB | mean | 5 |
| <a id="verify-bytes-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>verify-time | 318 µs | 318 µs | 319 µs | median | 496 |
| <a id="wall-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>wall | 586 ms | 563 ms | 620 ms | median | 115 |
| <a id="wall-install-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>wall-install | 5.69 s | 5.68 s | 5.89 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>wall-load | 55.4 ms | 54.8 ms | 55.6 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>wall-make | 50.3 s | 50.2 s | 51.4 s | median | 5 |
| <a id="wall-new-set-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>wall-new-set | 804 ms | 802 ms | 819 ms | median | 5 |
| <a id="wall-online-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>wall-online | 586 ms | 563 ms | 620 ms | median | 115 |
| <a id="wall-online-p90-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>wall-online-p90 | 1.52 s | 334 ms | 2.07 s | p90 | 115 |
| <a id="wall-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>wall-pool | 1.16 s | 1.16 s | 1.16 s | median | 5 |
| <a id="writes-t17-n25-f16-row142-format87-signers17-kind4-blocks12-groups6-tree1-more5-setup0"></a>writes | 1.37 | 1.33 | 1.45 | mean | 115 |

<a id="t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>

## t = 17, n = 25, f = 16, row = 142, format = 87, signers = 17, kind = 4, blocks = 2, groups = 1, tree = 1, more = 0, setup = 0

[Run 10](#run-10)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>accept | 0.0908 | 0.0714 | 0.11 | mean | 1740 |
| <a id="blocks-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>blocks | 1.74 | 1.5 | 2.1 | mean | 100 |
| <a id="bytes-first-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>bytes-first | 198 kB | 179 kB | 220 kB | mean | 100 |
| <a id="bytes-later-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>bytes-later | 198 kB | 179 kB | 220 kB | mean | 100 |
| <a id="bytes-online-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>bytes-online | 198 kB | 179 kB | 220 kB | mean | 100 |
| <a id="bytes-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>bytes-pool | 81.8 kB | 81.8 kB | 81.8 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>coordinator-bytes-later | 8.27 MB | 7.93 MB | 8.39 MB | mean | 100 |
| <a id="coordinator-bytes-online-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>coordinator-bytes-online | 8.27 MB | 7.93 MB | 8.39 MB | mean | 100 |
| <a id="cpu-coordinator-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>cpu-coordinator | 97.2 ms | 86.6 ms | 109 ms | median | 100 |
| <a id="cpu-coordinator-online-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>cpu-coordinator-online | 97.2 ms | 86.6 ms | 109 ms | median | 100 |
| <a id="cpu-party-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>cpu-party | 976 ms | 940 ms | 1.07 s | median | 100 |
| <a id="cpu-party-first-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>cpu-party-first | 976 ms | 940 ms | 1.07 s | median | 100 |
| <a id="cpu-party-mean-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>cpu-party-mean | 963 ms | 927 ms | 1.05 s | median | 100 |
| <a id="cpu-party-mean-online-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>cpu-party-mean-online | 963 ms | 927 ms | 1.05 s | median | 100 |
| <a id="cpu-party-online-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>cpu-party-online | 976 ms | 940 ms | 1.07 s | median | 100 |
| <a id="cpu-party-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>cpu-party-pool | 625 ms | 601 ms | 691 ms | median | 5 |
| <a id="file-bytes-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>format-pass | 0.98 | 0.952 | 1 | mean | 102 |
| <a id="in-bytes-first-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>in-bytes-first | 487 kB | 467 kB | 494 kB | mean | 100 |
| <a id="in-bytes-later-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>in-bytes-later | 487 kB | 467 kB | 494 kB | mean | 100 |
| <a id="in-bytes-online-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>in-bytes-online | 487 kB | 467 kB | 494 kB | mean | 100 |
| <a id="in-bytes-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>in-bytes-pool | 89.6 kB | 89.6 kB | 89.6 kB | mean | 5 |
| <a id="pools-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>pools | 1.24 | 1.1 | 1.4 | mean | 100 |
| <a id="rounds-first-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>rounds-first | 20.5 | 18.4 | 22.9 | mean | 100 |
| <a id="rounds-online-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>rounds-online | 20.5 | 18.4 | 22.9 | mean | 100 |
| <a id="rounds-online-p90-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>rounds-online-p90 | 31 | 16 | 61 | p90 | 100 |
| <a id="rounds-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="store-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>store | 20.1 MB | 20.1 MB | 20.1 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>store-engine | 19.4 MB | 19.4 MB | 19.4 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>verify-time | 318 µs | 318 µs | 320 µs | median | 496 |
| <a id="wall-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>wall | 1.14 s | 1.09 s | 1.25 s | median | 100 |
| <a id="wall-first-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>wall-first | 1.14 s | 1.09 s | 1.25 s | median | 100 |
| <a id="wall-install-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>wall-install | 5.77 s | 5.73 s | 5.8 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>wall-load | 57 ms | 55.9 ms | 57.3 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>wall-make | 51 s | 49.6 s | 51 s | median | 5 |
| <a id="wall-new-set-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>wall-new-set | 849 ms | 785 ms | 902 ms | median | 5 |
| <a id="wall-online-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>wall-online | 1.14 s | 1.09 s | 1.25 s | median | 100 |
| <a id="wall-online-p90-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>wall-online-p90 | 1.83 s | 1.01 s | 3.55 s | p90 | 100 |
| <a id="wall-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>wall-pool | 639 ms | 625 ms | 724 ms | median | 5 |
| <a id="writes-t17-n25-f16-row142-format87-signers17-kind4-blocks2-groups1-tree1-more0-setup0"></a>writes | 3.5 | 3.2 | 3.8 | mean | 100 |

<a id="t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>

## t = 17, n = 25, f = 16, row = 142, format = 87, signers = 17, kind = 1, blocks = 5, groups = 2, tree = 1, more = 0, setup = 0, disk = synced

[Run 11](#run-11)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>accept | 0.0927 | 0.0851 | 0.103 | mean | 820 |
| <a id="blocks-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>blocks | 1.64 | 1.4 | 1.88 | mean | 50 |
| <a id="bytes-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>bytes-first | 238 kB | 230 kB | 245 kB | mean | 50 |
| <a id="bytes-later-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>bytes-later | 238 kB | 230 kB | 245 kB | mean | 50 |
| <a id="bytes-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>bytes-online | 238 kB | 230 kB | 245 kB | mean | 50 |
| <a id="bytes-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>bytes-pool | 132 kB | 132 kB | 132 kB | mean | 6 |
| <a id="coordinator-bytes-later-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>coordinator-bytes-later | 11.7 MB | 11.5 MB | 11.9 MB | mean | 50 |
| <a id="coordinator-bytes-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>coordinator-bytes-online | 11.7 MB | 11.5 MB | 11.9 MB | mean | 50 |
| <a id="cpu-coordinator-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-coordinator | 96.8 ms | 90 ms | 104 ms | median | 50 |
| <a id="cpu-coordinator-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-coordinator-online | 96.8 ms | 90 ms | 104 ms | median | 50 |
| <a id="cpu-party-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-party | 1.07 s | 1.07 s | 1.08 s | median | 50 |
| <a id="cpu-party-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-party-first | 1.07 s | 1.07 s | 1.08 s | median | 50 |
| <a id="cpu-party-mean-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-party-mean | 1.07 s | 1.06 s | 1.07 s | median | 50 |
| <a id="cpu-party-mean-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-party-mean-online | 1.07 s | 1.06 s | 1.07 s | median | 50 |
| <a id="cpu-party-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-party-online | 1.07 s | 1.07 s | 1.08 s | median | 50 |
| <a id="cpu-party-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>cpu-party-pool | 806 ms | 803 ms | 811 ms | median | 6 |
| <a id="file-bytes-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>format-pass | 0.98 | 0.962 | 1 | mean | 51 |
| <a id="in-bytes-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>in-bytes-first | 689 kB | 678 kB | 700 kB | mean | 50 |
| <a id="in-bytes-later-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>in-bytes-later | 689 kB | 678 kB | 700 kB | mean | 50 |
| <a id="in-bytes-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>in-bytes-online | 689 kB | 678 kB | 700 kB | mean | 50 |
| <a id="in-bytes-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>in-bytes-pool | 131 kB | 131 kB | 131 kB | mean | 6 |
| <a id="pools-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>pools | 1 | 1 | 1 | mean | 50 |
| <a id="rounds-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>rounds-first | 17 | 16.2 | 17.8 | mean | 50 |
| <a id="rounds-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>rounds-online | 17 | 16.2 | 17.8 | mean | 50 |
| <a id="rounds-online-p90-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>rounds-online-p90 | 21.3 | 15 | 24 | p90 | 50 |
| <a id="rounds-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>rounds-pool | 12 | 12 | 12 | mean | 6 |
| <a id="store-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>store | 20.1 MB | 20.1 MB | 20.1 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>store-engine | 19.4 MB | 19.4 MB | 19.4 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>verify-time | 318 µs | 318 µs | 319 µs | median | 496 |
| <a id="wall-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall | 1.22 s | 1.21 s | 1.23 s | median | 50 |
| <a id="wall-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-first | 1.22 s | 1.21 s | 1.23 s | median | 50 |
| <a id="wall-install-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-install | 5.79 s | 5.77 s | 5.8 s | median | 2 |
| <a id="wall-load-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-load | 63 ms | 62.1 ms | 64 ms | median | 2 |
| <a id="wall-make-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-make | 48.2 s | 48.1 s | 48.2 s | median | 2 |
| <a id="wall-new-set-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-new-set | 779 ms | 778 ms | 780 ms | median | 2 |
| <a id="wall-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-online | 1.22 s | 1.21 s | 1.23 s | median | 50 |
| <a id="wall-online-p90-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-online-p90 | 1.38 s | 1.17 s | 1.58 s | p90 | 50 |
| <a id="wall-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>wall-pool | 826 ms | 824 ms | 827 ms | median | 6 |
| <a id="writes-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0-disk-synced"></a>writes | 3.02 | 3 | 3.04 | mean | 50 |

<a id="t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>

## t = 17, n = 25, f = 16, row = 142, format = 87, signers = 17, kind = 1, blocks = 5, groups = 2, tree = 1, more = 0, setup = 1, generated = 1

[Run 12](#run-12)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>accept | 0.101 | 0.0794 | 0.118 | mean | 1520 |
| <a id="blocks-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>blocks | 1.52 | 1.25 | 1.7 | mean | 100 |
| <a id="bytes-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>bytes-first | 234 kB | 225 kB | 241 kB | mean | 100 |
| <a id="bytes-keygen-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>bytes-keygen | 136 kB | 136 kB | 136 kB | mean | 5 |
| <a id="bytes-later-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>bytes-later | 234 kB | 225 kB | 241 kB | mean | 100 |
| <a id="bytes-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>bytes-online | 234 kB | 225 kB | 241 kB | mean | 100 |
| <a id="bytes-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>bytes-pool | 132 kB | 132 kB | 132 kB | mean | 5 |
| <a id="bytes-setup-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>bytes-setup | 37.4 MB | 37.4 MB | 37.4 MB | mean | 5 |
| <a id="coordinator-bytes-keygen-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>coordinator-bytes-keygen | 9.82 MB | 9.82 MB | 9.82 MB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>coordinator-bytes-later | 11.7 MB | 11.5 MB | 12 MB | mean | 100 |
| <a id="coordinator-bytes-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>coordinator-bytes-online | 11.7 MB | 11.5 MB | 12 MB | mean | 100 |
| <a id="coordinator-bytes-setup-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>coordinator-bytes-setup | 607 MB | 607 MB | 607 MB | mean | 5 |
| <a id="cpu-coordinator-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>cpu-coordinator | 90.6 ms | 82.7 ms | 98.1 ms | median | 100 |
| <a id="cpu-coordinator-keygen-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>cpu-coordinator-keygen | 14.5 ms | 14.1 ms | 16.3 ms | median | 5 |
| <a id="cpu-coordinator-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>cpu-coordinator-online | 90.6 ms | 82.7 ms | 98.1 ms | median | 100 |
| <a id="cpu-coordinator-setup-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>cpu-coordinator-setup | 1.42 s | 1.4 s | 1.43 s | median | 5 |
| <a id="cpu-party-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>cpu-party | 1.06 s | 1.06 s | 1.07 s | median | 100 |
| <a id="cpu-party-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>cpu-party-first | 1.06 s | 1.06 s | 1.07 s | median | 100 |
| <a id="cpu-party-keygen-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>cpu-party-keygen | 1.76 s | 1.76 s | 1.94 s | median | 5 |
| <a id="cpu-party-mean-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>cpu-party-mean | 1.05 s | 1.05 s | 1.06 s | median | 100 |
| <a id="cpu-party-mean-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>cpu-party-mean-online | 1.05 s | 1.05 s | 1.06 s | median | 100 |
| <a id="cpu-party-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>cpu-party-online | 1.06 s | 1.06 s | 1.07 s | median | 100 |
| <a id="cpu-party-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>cpu-party-pool | 811 ms | 801 ms | 814 ms | median | 5 |
| <a id="cpu-party-setup-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>cpu-party-setup | 31.6 s | 31.4 s | 31.8 s | median | 5 |
| <a id="file-bytes-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>format-pass | 0.98 | 0.952 | 1 | mean | 102 |
| <a id="in-bytes-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>in-bytes-first | 689 kB | 677 kB | 705 kB | mean | 100 |
| <a id="in-bytes-keygen-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>in-bytes-keygen | 393 kB | 393 kB | 393 kB | mean | 5 |
| <a id="in-bytes-later-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>in-bytes-later | 689 kB | 677 kB | 705 kB | mean | 100 |
| <a id="in-bytes-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>in-bytes-online | 689 kB | 677 kB | 705 kB | mean | 100 |
| <a id="in-bytes-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>in-bytes-pool | 131 kB | 131 kB | 131 kB | mean | 5 |
| <a id="in-bytes-setup-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>in-bytes-setup | 24.3 MB | 24.3 MB | 24.3 MB | mean | 5 |
| <a id="mean-bytes-keygen-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>mean-bytes-keygen | 135 kB | 135 kB | 135 kB | mean | 5 |
| <a id="mean-bytes-setup-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>mean-bytes-setup | 37.4 MB | 37.4 MB | 37.4 MB | mean | 5 |
| <a id="mean-in-bytes-keygen-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>mean-in-bytes-keygen | 393 kB | 393 kB | 393 kB | mean | 5 |
| <a id="mean-in-bytes-setup-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>mean-in-bytes-setup | 24.3 MB | 24.3 MB | 24.3 MB | mean | 5 |
| <a id="pools-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>pools | 1 | 1 | 1 | mean | 100 |
| <a id="rounds-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>rounds-first | 16.6 | 15.8 | 17.2 | mean | 100 |
| <a id="rounds-keygen-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>rounds-keygen | 5 | 5 | 5 | mean | 5 |
| <a id="rounds-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>rounds-online | 16.6 | 15.8 | 17.2 | mean | 100 |
| <a id="rounds-online-p90-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>rounds-online-p90 | 21 | 15 | 27 | p90 | 100 |
| <a id="rounds-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="rounds-setup-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>rounds-setup | 24 | 24 | 24 | mean | 5 |
| <a id="runs-setup-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>runs-setup | 1 | 1 | 1 | mean | 5 |
| <a id="store-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>store | 20.3 MB | 20.3 MB | 20.3 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>store-engine | 19.4 MB | 19.4 MB | 19.4 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>verify-time | 319 µs | 318 µs | 320 µs | median | 496 |
| <a id="wall-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>wall | 1.24 s | 1.22 s | 1.24 s | median | 100 |
| <a id="wall-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>wall-first | 1.24 s | 1.22 s | 1.24 s | median | 100 |
| <a id="wall-install-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>wall-install | 5.96 s | 5.85 s | 6.06 s | median | 5 |
| <a id="wall-keygen-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>wall-keygen | 1.8 s | 1.77 s | 1.95 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>wall-load | 62.7 ms | 62.4 ms | 63 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>wall-make | 49.2 s | 47.4 s | 49.8 s | median | 5 |
| <a id="wall-new-set-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>wall-new-set | 774 ms | 770 ms | 774 ms | median | 5 |
| <a id="wall-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>wall-online | 1.24 s | 1.22 s | 1.24 s | median | 100 |
| <a id="wall-online-p90-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>wall-online-p90 | 1.36 s | 1.16 s | 1.56 s | p90 | 100 |
| <a id="wall-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>wall-pool | 824 ms | 819 ms | 826 ms | median | 5 |
| <a id="wall-setup-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>wall-setup | 34.3 s | 34 s | 35 s | median | 5 |
| <a id="writes-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup1-generated1"></a>writes | 3.02 | 3 | 3.05 | mean | 100 |

<a id="t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>

## t = 17, n = 25, f = 16, row = 141, format = 87, signers = 17, kind = 1, blocks = 5, groups = 2, tree = 1, more = 0, setup = 0

[Run 13](#run-13)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>accept | 0.0813 | 0.0536 | 0.102 | mean | 2004 |
| <a id="blocks-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>blocks | 1.67 | 1.35 | 2.1 | mean | 100 |
| <a id="bytes-first-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>bytes-first | 262 kB | 246 kB | 288 kB | mean | 100 |
| <a id="bytes-later-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>bytes-later | 262 kB | 246 kB | 288 kB | mean | 100 |
| <a id="bytes-online-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>bytes-online | 262 kB | 246 kB | 288 kB | mean | 100 |
| <a id="bytes-pool-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>bytes-pool | 142 kB | 142 kB | 142 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>coordinator-bytes-later | 12.1 MB | 11.7 MB | 13.1 MB | mean | 100 |
| <a id="coordinator-bytes-online-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>coordinator-bytes-online | 12.1 MB | 11.7 MB | 13.1 MB | mean | 100 |
| <a id="cpu-coordinator-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-coordinator | 120 ms | 94.9 ms | 125 ms | median | 100 |
| <a id="cpu-coordinator-online-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-coordinator-online | 120 ms | 94.9 ms | 125 ms | median | 100 |
| <a id="cpu-party-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party | 1.09 s | 1.07 s | 1.12 s | median | 100 |
| <a id="cpu-party-first-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-first | 1.09 s | 1.07 s | 1.12 s | median | 100 |
| <a id="cpu-party-mean-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-mean | 1.07 s | 1.06 s | 1.11 s | median | 100 |
| <a id="cpu-party-mean-online-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-mean-online | 1.07 s | 1.06 s | 1.11 s | median | 100 |
| <a id="cpu-party-online-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-online | 1.09 s | 1.07 s | 1.12 s | median | 100 |
| <a id="cpu-party-pool-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-pool | 843 ms | 842 ms | 861 ms | median | 5 |
| <a id="file-bytes-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>format-pass | 0.962 | 0.87 | 1 | mean | 104 |
| <a id="in-bytes-first-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-first | 711 kB | 686 kB | 768 kB | mean | 100 |
| <a id="in-bytes-later-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-later | 711 kB | 686 kB | 768 kB | mean | 100 |
| <a id="in-bytes-online-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-online | 711 kB | 686 kB | 768 kB | mean | 100 |
| <a id="in-bytes-pool-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-pool | 139 kB | 139 kB | 139 kB | mean | 5 |
| <a id="pools-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>pools | 1.02 | 1 | 1.1 | mean | 100 |
| <a id="rounds-first-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>rounds-first | 17.3 | 16.1 | 19.4 | mean | 100 |
| <a id="rounds-online-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>rounds-online | 17.3 | 16.1 | 19.4 | mean | 100 |
| <a id="rounds-online-p90-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>rounds-online-p90 | 21 | 15 | 48 | p90 | 100 |
| <a id="rounds-pool-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="store-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>store | 20.1 MB | 20.1 MB | 20.1 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>store-engine | 19.4 MB | 19.4 MB | 19.4 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>verify-time | 317 µs | 317 µs | 318 µs | median | 496 |
| <a id="wall-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall | 1.27 s | 1.25 s | 1.33 s | median | 100 |
| <a id="wall-first-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-first | 1.27 s | 1.25 s | 1.33 s | median | 100 |
| <a id="wall-install-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-install | 5.91 s | 5.78 s | 5.92 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-load | 54.4 ms | 54.2 ms | 55.9 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-make | 49.8 s | 49.5 s | 50.1 s | median | 5 |
| <a id="wall-new-set-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-new-set | 756 ms | 749 ms | 796 ms | median | 5 |
| <a id="wall-online-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-online | 1.27 s | 1.25 s | 1.33 s | median | 100 |
| <a id="wall-online-p90-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-online-p90 | 1.43 s | 1.22 s | 3.08 s | p90 | 100 |
| <a id="wall-pool-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-pool | 869 ms | 854 ms | 872 ms | median | 5 |
| <a id="writes-t17-n25-f16-row141-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>writes | 3.08 | 3 | 3.25 | mean | 100 |

<a id="t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>

## t = 17, n = 25, f = 16, row = 142, format = 87, signers = 17, kind = 1, blocks = 5, groups = 2, tree = 1, more = 0, setup = 0

[Run 14](#run-14)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>accept | 0.0935 | 0.0556 | 0.116 | mean | 1550 |
| <a id="blocks-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>blocks | 1.55 | 1.25 | 2.25 | mean | 100 |
| <a id="bytes-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>bytes-first | 236 kB | 225 kB | 263 kB | mean | 100 |
| <a id="bytes-later-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>bytes-later | 236 kB | 225 kB | 263 kB | mean | 100 |
| <a id="bytes-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>bytes-online | 236 kB | 225 kB | 263 kB | mean | 100 |
| <a id="bytes-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>bytes-pool | 132 kB | 132 kB | 132 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>coordinator-bytes-later | 11.6 MB | 11.5 MB | 12.1 MB | mean | 100 |
| <a id="coordinator-bytes-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>coordinator-bytes-online | 11.6 MB | 11.5 MB | 12.1 MB | mean | 100 |
| <a id="cpu-coordinator-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-coordinator | 85.3 ms | 82.4 ms | 90.3 ms | median | 100 |
| <a id="cpu-coordinator-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-coordinator-online | 85.3 ms | 82.4 ms | 90.3 ms | median | 100 |
| <a id="cpu-party-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party | 1.07 s | 1.06 s | 1.07 s | median | 100 |
| <a id="cpu-party-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-first | 1.07 s | 1.06 s | 1.07 s | median | 100 |
| <a id="cpu-party-mean-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-mean | 1.05 s | 1.05 s | 1.05 s | median | 100 |
| <a id="cpu-party-mean-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-mean-online | 1.05 s | 1.05 s | 1.05 s | median | 100 |
| <a id="cpu-party-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-online | 1.07 s | 1.06 s | 1.07 s | median | 100 |
| <a id="cpu-party-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-pool | 819 ms | 798 ms | 876 ms | median | 5 |
| <a id="file-bytes-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>format-pass | 0.99 | 0.952 | 1 | mean | 101 |
| <a id="in-bytes-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-first | 685 kB | 678 kB | 712 kB | mean | 100 |
| <a id="in-bytes-later-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-later | 685 kB | 678 kB | 712 kB | mean | 100 |
| <a id="in-bytes-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-online | 685 kB | 678 kB | 712 kB | mean | 100 |
| <a id="in-bytes-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-pool | 131 kB | 131 kB | 131 kB | mean | 5 |
| <a id="pools-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>pools | 1.01 | 1 | 1.05 | mean | 100 |
| <a id="rounds-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>rounds-first | 16.8 | 15.8 | 19.4 | mean | 100 |
| <a id="rounds-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>rounds-online | 16.8 | 15.8 | 19.4 | mean | 100 |
| <a id="rounds-online-p90-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>rounds-online-p90 | 21 | 15 | 45 | p90 | 100 |
| <a id="rounds-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="store-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>store | 20.1 MB | 20.1 MB | 20.1 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>store-engine | 19.4 MB | 19.4 MB | 19.4 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>verify-time | 317 µs | 317 µs | 318 µs | median | 496 |
| <a id="wall-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall | 1.21 s | 1.21 s | 1.23 s | median | 100 |
| <a id="wall-first-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-first | 1.21 s | 1.21 s | 1.23 s | median | 100 |
| <a id="wall-install-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-install | 5.74 s | 5.69 s | 5.91 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-load | 56.9 ms | 56.9 ms | 57 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-make | 48.3 s | 48.2 s | 49.6 s | median | 5 |
| <a id="wall-new-set-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-new-set | 798 ms | 778 ms | 803 ms | median | 5 |
| <a id="wall-online-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-online | 1.21 s | 1.21 s | 1.23 s | median | 100 |
| <a id="wall-online-p90-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-online-p90 | 1.37 s | 1.2 s | 2.88 s | p90 | 100 |
| <a id="wall-pool-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>wall-pool | 865 ms | 831 ms | 913 ms | median | 5 |
| <a id="writes-t17-n25-f16-row142-format87-signers17-kind1-blocks5-groups2-tree1-more0-setup0"></a>writes | 3.03 | 3 | 3.15 | mean | 100 |

<a id="t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>

## t = 17, n = 25, f = 16, row = 141, format = 87, signers = 17, kind = 4, blocks = 5, groups = 2, tree = 1, more = 0, setup = 0

[Run 15](#run-15)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>accept | 0.0868 | 0.0776 | 0.103 | mean | 1716 |
| <a id="blocks-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>blocks | 1.43 | 1.25 | 1.6 | mean | 100 |
| <a id="bytes-first-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>bytes-first | 229 kB | 223 kB | 235 kB | mean | 100 |
| <a id="bytes-later-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>bytes-later | 229 kB | 223 kB | 235 kB | mean | 100 |
| <a id="bytes-online-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>bytes-online | 229 kB | 223 kB | 235 kB | mean | 100 |
| <a id="bytes-pool-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>bytes-pool | 134 kB | 134 kB | 134 kB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>coordinator-bytes-later | 8.64 MB | 8.57 MB | 8.89 MB | mean | 100 |
| <a id="coordinator-bytes-online-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>coordinator-bytes-online | 8.64 MB | 8.57 MB | 8.89 MB | mean | 100 |
| <a id="cpu-coordinator-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-coordinator | 103 ms | 91.6 ms | 108 ms | median | 100 |
| <a id="cpu-coordinator-online-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-coordinator-online | 103 ms | 91.6 ms | 108 ms | median | 100 |
| <a id="cpu-party-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-party | 975 ms | 951 ms | 975 ms | median | 100 |
| <a id="cpu-party-first-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-first | 975 ms | 951 ms | 975 ms | median | 100 |
| <a id="cpu-party-mean-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-mean | 941 ms | 933 ms | 958 ms | median | 100 |
| <a id="cpu-party-mean-online-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-mean-online | 941 ms | 933 ms | 958 ms | median | 100 |
| <a id="cpu-party-online-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-online | 975 ms | 951 ms | 975 ms | median | 100 |
| <a id="cpu-party-pool-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>cpu-party-pool | 705 ms | 701 ms | 750 ms | median | 5 |
| <a id="file-bytes-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>format-pass | 0.99 | 0.952 | 1 | mean | 101 |
| <a id="in-bytes-first-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-first | 508 kB | 504 kB | 523 kB | mean | 100 |
| <a id="in-bytes-later-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-later | 508 kB | 504 kB | 523 kB | mean | 100 |
| <a id="in-bytes-online-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-online | 508 kB | 504 kB | 523 kB | mean | 100 |
| <a id="in-bytes-pool-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>in-bytes-pool | 137 kB | 137 kB | 137 kB | mean | 5 |
| <a id="pools-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>pools | 1 | 1 | 1 | mean | 100 |
| <a id="rounds-first-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>rounds-first | 17.3 | 16.8 | 17.9 | mean | 100 |
| <a id="rounds-online-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>rounds-online | 17.3 | 16.8 | 17.9 | mean | 100 |
| <a id="rounds-online-p90-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>rounds-online-p90 | 19.3 | 16 | 29 | p90 | 100 |
| <a id="rounds-pool-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="store-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>store | 20.1 MB | 20.1 MB | 20.1 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>store-engine | 19.4 MB | 19.4 MB | 19.4 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>verify-time | 317 µs | 317 µs | 318 µs | median | 496 |
| <a id="wall-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall | 1.12 s | 1.1 s | 1.17 s | median | 100 |
| <a id="wall-first-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-first | 1.12 s | 1.1 s | 1.17 s | median | 100 |
| <a id="wall-install-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-install | 5.95 s | 5.81 s | 5.96 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-load | 56.9 ms | 56.8 ms | 58.5 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-make | 50.1 s | 48 s | 51.8 s | median | 5 |
| <a id="wall-new-set-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-new-set | 765 ms | 747 ms | 848 ms | median | 5 |
| <a id="wall-online-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-online | 1.12 s | 1.1 s | 1.17 s | median | 100 |
| <a id="wall-online-p90-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-online-p90 | 1.41 s | 1.08 s | 1.6 s | p90 | 100 |
| <a id="wall-pool-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>wall-pool | 722 ms | 719 ms | 765 ms | median | 5 |
| <a id="writes-t17-n25-f16-row141-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup0"></a>writes | 3.01 | 3 | 3.05 | mean | 100 |

<a id="t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>

## t = 17, n = 25, f = 16, row = 142, format = 87, signers = 17, kind = 4, blocks = 5, groups = 2, tree = 1, more = 0, setup = 1

[Run 16](#run-16)

| Cost | Value | Low | High | Statistic | Samples |
| - | -: | -: | -: | -: | -: |
| <a id="accept-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>accept | 0.101 | 0.0686 | 0.132 | mean | 1530 |
| <a id="blocks-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>blocks | 1.53 | 1.4 | 1.75 | mean | 100 |
| <a id="bytes-first-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>bytes-first | 215 kB | 210 kB | 221 kB | mean | 100 |
| <a id="bytes-later-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>bytes-later | 215 kB | 210 kB | 221 kB | mean | 100 |
| <a id="bytes-online-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>bytes-online | 215 kB | 210 kB | 221 kB | mean | 100 |
| <a id="bytes-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>bytes-pool | 124 kB | 124 kB | 124 kB | mean | 5 |
| <a id="bytes-setup-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>bytes-setup | 37.4 MB | 37.4 MB | 37.4 MB | mean | 5 |
| <a id="coordinator-bytes-later-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>coordinator-bytes-later | 8.51 MB | 8.43 MB | 8.74 MB | mean | 100 |
| <a id="coordinator-bytes-online-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>coordinator-bytes-online | 8.51 MB | 8.43 MB | 8.74 MB | mean | 100 |
| <a id="coordinator-bytes-setup-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>coordinator-bytes-setup | 607 MB | 607 MB | 607 MB | mean | 5 |
| <a id="cpu-coordinator-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-coordinator | 83.1 ms | 82.9 ms | 101 ms | median | 100 |
| <a id="cpu-coordinator-online-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-coordinator-online | 83.1 ms | 82.9 ms | 101 ms | median | 100 |
| <a id="cpu-coordinator-setup-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-coordinator-setup | 1.47 s | 1.44 s | 1.47 s | median | 5 |
| <a id="cpu-party-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party | 944 ms | 930 ms | 959 ms | median | 100 |
| <a id="cpu-party-first-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-first | 944 ms | 930 ms | 959 ms | median | 100 |
| <a id="cpu-party-mean-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-mean | 932 ms | 919 ms | 942 ms | median | 100 |
| <a id="cpu-party-mean-online-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-mean-online | 932 ms | 919 ms | 942 ms | median | 100 |
| <a id="cpu-party-online-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-online | 944 ms | 930 ms | 959 ms | median | 100 |
| <a id="cpu-party-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-pool | 692 ms | 692 ms | 712 ms | median | 5 |
| <a id="cpu-party-setup-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>cpu-party-setup | 31.9 s | 31.6 s | 32 s | median | 5 |
| <a id="file-bytes-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>file-bytes | 619 kB | 619 kB | 619 kB | mean | 1 |
| <a id="format-pass-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>format-pass | 0.99 | 0.952 | 1 | mean | 101 |
| <a id="in-bytes-first-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-first | 501 kB | 496 kB | 514 kB | mean | 100 |
| <a id="in-bytes-later-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-later | 501 kB | 496 kB | 514 kB | mean | 100 |
| <a id="in-bytes-online-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-online | 501 kB | 496 kB | 514 kB | mean | 100 |
| <a id="in-bytes-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-pool | 128 kB | 128 kB | 128 kB | mean | 5 |
| <a id="in-bytes-setup-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>in-bytes-setup | 24.3 MB | 24.3 MB | 24.3 MB | mean | 5 |
| <a id="mean-bytes-setup-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>mean-bytes-setup | 37.4 MB | 37.4 MB | 37.4 MB | mean | 5 |
| <a id="mean-in-bytes-setup-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>mean-in-bytes-setup | 24.3 MB | 24.3 MB | 24.3 MB | mean | 5 |
| <a id="pools-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>pools | 1.01 | 1 | 1.05 | mean | 100 |
| <a id="rounds-first-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>rounds-first | 17.7 | 17.2 | 18.3 | mean | 100 |
| <a id="rounds-online-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>rounds-online | 17.7 | 17.2 | 18.3 | mean | 100 |
| <a id="rounds-online-p90-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>rounds-online-p90 | 22 | 16 | 40 | p90 | 100 |
| <a id="rounds-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>rounds-pool | 12 | 12 | 12 | mean | 5 |
| <a id="rounds-setup-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>rounds-setup | 24 | 24 | 24 | mean | 5 |
| <a id="runs-setup-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>runs-setup | 1 | 1 | 1 | mean | 5 |
| <a id="store-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>store | 20.1 MB | 20.1 MB | 20.1 MB | mean | 1 |
| <a id="store-engine-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>store-engine | 19.4 MB | 19.4 MB | 19.4 MB | mean | 1 |
| <a id="verify-bytes-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>verify-bytes | 4.63 kB | 4.63 kB | 4.63 kB | mean | 1 |
| <a id="verify-time-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>verify-time | 318 µs | 317 µs | 318 µs | median | 496 |
| <a id="wall-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall | 1.09 s | 1.05 s | 1.11 s | median | 100 |
| <a id="wall-first-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-first | 1.09 s | 1.05 s | 1.11 s | median | 100 |
| <a id="wall-install-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-install | 5.74 s | 5.71 s | 5.75 s | median | 5 |
| <a id="wall-load-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-load | 63.7 ms | 62.4 ms | 63.7 ms | median | 5 |
| <a id="wall-make-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-make | 50.5 s | 49.7 s | 51.2 s | median | 5 |
| <a id="wall-new-set-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-new-set | 774 ms | 770 ms | 778 ms | median | 5 |
| <a id="wall-online-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-online | 1.09 s | 1.05 s | 1.11 s | median | 100 |
| <a id="wall-online-p90-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-online-p90 | 1.2 s | 1.02 s | 2.18 s | p90 | 100 |
| <a id="wall-pool-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-pool | 709 ms | 706 ms | 738 ms | median | 5 |
| <a id="wall-setup-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>wall-setup | 34.6 s | 34.4 s | 35 s | median | 5 |
| <a id="writes-t17-n25-f16-row142-format87-signers17-kind4-blocks5-groups2-tree1-more0-setup1"></a>writes | 3.03 | 3 | 3.1 | mean | 100 |
