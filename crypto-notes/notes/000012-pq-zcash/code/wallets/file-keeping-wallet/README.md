# Costs of stateful wallets

These programs count the bytes that a stateful wallet puts on chain and reads from its servers. They support [the comparison of stateful and scanning wallets](../../../notes/wallets/file-keeping-wallet.md). Each `NAME.out` is the output of the program beside it. The Python programs need only Python 3, and run as `python3 NAME.py`.

| Program | What it computes |
|-|-|
| `chain_bytes.py` | The size of a payment on the recursive design, with and without its share of the block proof, and the number of payments per block at which it breaks even with Tachyon. It also sets [the flat wallet's repeats](../../systems/flat-ledger-memos/prices.out) beside Tachyon's payments |
| `lookup_cost.py` | The bytes of one batch of private lookups, from the shape of the table. The two programs on reads below import it, as do `false_hits.py` and `wire_test.py` |
| `light_wallet_reads.py` | What the stateful wallet for [the recursive design](../../../notes/wallets/stateful-light-wallet.md) reads in a day, in a restore, in an audit and after a long sleep. [The flat wallet's prices](../../systems/flat-ledger-memos/) use its functions |
| `channel_wallet_reads.py` | What the channel wallet of the recursive design's specification reads in a day and after a long sleep, as [the model of daily reads](../../../notes/systems/daily-reads.md) reports |
| `three_wallets.py` | The scanning, stateful and light wallets side by side, as in [Chapter 10](../../../10-wallets.md). The light wallet's row is read from [its own outputs](../seed-chain-payment-recovery/) |
| `false_hits.py` | The probability that accidental matches change the size of a session's reads (Theorem 10.6 of the recursive wallet), and the sizes at which other terms of its Sections 10 and 11 matter |
| `wire_test.py`, `wire_test.c` | A check of `lookup_cost.py`. It runs [the checked pass](../../sets/pruned-epoch-nonspend/reads/) on random tables of the shapes that a day's reads use, packs every message into bytes, and compares the totals with the model |
| `filter.c` | The bits per key and the false matches of Rice-coded, Golomb-coded, range-coded and ribbon filters. The overhead in `light_wallet_reads.py`, 1.5 bits per key for Rice coding, is rounded from its output |

`wire_test.py` needs clang, OpenSSL's libcrypto and about 2 GB of memory, and runs for a few minutes. `sh filter.sh` builds and runs `filter.c`, and needs a C compiler with 128-bit integers. That program draws and hashes its keys with SplitMix64, in place of a keyed hash.

## What the models take as given

The models count bytes, with truthful servers. The mix of traffic, the sizes of rows, the reads made in the clear and the sizes of block proofs are inputs. Tachyon's sizes come from [the shared count](../../shared/tachyon-sizes/). First contacts are sized for ML-KEM-1024. Each table's shape is chosen to minimize its bytes plus a fixed weight on the server's time, at assumed speeds.

`light_wallet_reads.py` counts a send, a long sleep, a restore and an audit from the rules in Sections 6 and 7 of [the recursive wallet](../../../notes/wallets/stateful-light-wallet.md). Here are the counts and what they come to, for the recursive design at ten payments per second. A *name* is a tag or nullifier, an *opening* is a first contact's label and ciphertext, and a *row* is eight payment bodies with their paths.

| Event | Lookups per round | Rounds | Total |
|-|-|-|-|
| A send | 64 names, 2 rows | One short session | 1.5 MB |
| A year asleep | 128 names, 2 openings, 8 rows | Two per epoch, counted as two separate readings of its table | 1.3 GB |
| A restore, from state posted 16 days earlier | 128 names, 2 openings, 8 rows | Two per epoch, at each of two servers | 93 MB |
| An audit of a year of chain | 128 names, 2 openings, 8 rows | Two per epoch | 0.96 GB |

All four also read the blocks' digests, and the last three ask for labels. An audit asks for the labels of $2^{18}$ addresses. A restore asks one of its servers for these, and fetches the posted state and the rows of its twelve notes. Its search for the post is not counted. For a sleep and a restore, these are the fewest rounds that the rules allow. Whatever the wallet finds in an epoch can call for more, at 2.5 MB each, so the pages round the last three totals to one digit.

`channel_wallet_reads.py` models a year asleep by repeating, once per epoch, the closing read and the clear reads of the daily model. In that script a send consists of one pass over the table of published words, a read of eight words from an epoch tree, and 192 kB of clear reads (an assumed amount).
