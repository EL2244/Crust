# Short shielded payments that a wallet finds from seed and chain

A prototype, on real bytes, of the light wallet of [the page](../../../notes/wallets/seed-chain-payment-recovery.md), for ledgers I and II (`LEDGER=1` or `2`).

Build it with `sh build.sh`. That needs gcc and clang on x86-64 with AVX2, FMA and PCLMULQDQ, and uses AVX-512 where present. Then `bash run.sh writer|reader|hostile|day|month|times|estimates` rewrites the `.out` files of one part. Each takes a few minutes, and `day` holds up to 12 GB in memory.

`python3 bounds.py` needs no build. It evaluates the page's bounds on provoked decapsulation failures and on alarms, and a few sizes in its remarks (`bounds.out`).

The code has short names for some of the page's terms.

| Code | Page | Code | Page |
|-|-|-|-|
| cell | group | cut | excerpt |
| press | approval | trip | batch |
| form | version of a bundle | file | epoch tree |
| link | channel | box | private read |
| opening | unfolding | feed | what step 1 of a pass downloads |

## The device and the host (`writer/`)

- `device.c`, with `blake3.h`, `mlkem.c` and `ct.h`, shows addresses and runs Check. `wallet.py` has the ledger, the host and Accept.
- `payments.py` and `accept.py` count the bytes and hashes of an approval. The second also tries malicious payers, wide bundles and altered requests.
- `negatives.py` sends the device malicious requests, and shows the harm that each does when the test that refuses it is switched off.
- `schedules.py` runs random clones, restores, drops and forks. Its lines marked `CONTROL` leave the prefix unbound, and so strand payments.
- `coin_selection.py` counts groups per payment and notes held.
- `size.sh` compiles the device for a Cortex-M4 and reports code size and RAM.

## The reader (`reader/`)

- `lists.c`, `opening.c` and `hash.h` have excerpts, lists, rows, tag trials, epoch trees, unfoldings and the product of the list proof. `sync.py` has the validator, the server and the sync.
- `day.py` gives the bytes per day at each rate (`day.out`) and under junk (`junk.out`). On ledger I its totals include 0.24 MB of list proofs, besides the parts that it prints. `month.py` gives a restore and a month of syncs.
- `joined.py` runs wallet and reader together under forks, stale caches and random lies. The last four lines of its output each have one rule of the reader switched off.
- `mutate.py` alters rows and feeds. The 36 altered feeds that pass on ledger I all decode to the true block roots and the true list.
- `share.py` shows that, when two batches share key material, replayed randomness reuses a secret unless it is bound to the cache.
- `pad_breaks.py` estimates how often a batch outgrows its padding, and `row_sizes.c` finds the largest rows.
- `bench.sh LANES ARCH` times trials, validator steps and reader steps with `bench.c`, and reports the fastest of several runs (`bench.out`). `times.out` has the times of `day.py` on ledger I at ten payments per second, among them the server's seconds per wallet and day. Both name their machine.
- `estimates.py` computes the page's other figures from the traffic model and the saved runs.

## The list proof (`list-proof/`)

Circuits, prover and the reader's check, in Rust, with [their own README](list-proof/README.md).

## Attacks on the prototype (`hostile/`)

- `hosts.py` runs random malicious hosts.
- `liars.py` runs lying servers, random and aimed. The modes `held`, `class` and `index` switch off a rule of the reader, so their flags show why that rule is there. Mode `size` lies about the size of an epoch tree, which moves the router between a download and a private read; it is flagged as a changed trace, and Theorem 7(a) allows for it. Traces are compared with those of one honest server, so lies that show another tip or supply other lists are left out of that comparison.
- `deletions.py`, `malformed.py`, `pads.py`, `ties.py`, `files.py` and `grind.py` stage single attacks on the reader.
- `steps.py` lets the router point at each near row of an epoch tree in turn. The batches are the same for all of them, and differ once the reader may ask for two neighbors at a time.
- `fuzz.c`, with `dump_requests.py`, fuzzes the device's requests under the address and undefined-behavior sanitizers.

## What is modeled

Outside `list-proof/`, proofs, signatures and proof of work are ideal, and the list proof is the set of true tuples. It counts as the 59,792 bytes of the real one for every 512 units, and a header as 1,500. Other people's bundles are random.

Rows of groups, of epoch trees and of the router are fetched with [the shared private read](../../shared/private-read/). `joined.py` shares key material between the two batches of a pass, a saving that the daily figures do not take.

`day.py` builds 36 units, and repeats blocks to fill the tables to 0.7 of an epoch. At 100 payments per second it builds 6 units and 0.3 of an epoch tree. In `month.py` the private read is ideal: each row is rebuilt when it is asked for, and counted at the bytes of the real read on the tables of a whole epoch.

The wallet's ledger treats each mint as a given word and does not open it to a note. It has one branch and one proof per block, whereas `day.py` and `month.py` use a single proof per 910 bundles. The reader takes transparent outputs under the same cursor as the lists. Locks on the inputs of live plans are the only guard against paying twice.
