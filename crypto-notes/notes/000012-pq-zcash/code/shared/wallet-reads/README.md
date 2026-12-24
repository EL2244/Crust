# What a wallet's private reads cost

Instead of scanning the whole chain, a wallet can fetch its payments from a server without showing which ones it wants. These programs count the reads of a wallet's day, price them, and make them. We use them for two kinds of payment channel, one [ordered by two zero-value actions](../../../notes/wallets/forgetful-wallet-payments.md) and one [linked by the fee note](../../../notes/wallets/fee-note-channel.md), and for the baseline wallet, which follows the delivery flow in Tachyon's documentation but reads the tables below.

| File | What it does |
|-|-|
| `short_read.c` | The short form of the two-level read in Appendix A.4 of [the page on pruned epochs](../../../notes/sets/pruned-epoch-nonspend.md): entries of 192 bytes, where a request may ask for the sum of up to three. The long form is in [private-read](../private-read) |
| `real_reads.py` | Tables of both forms for Python. Run alone, it times the server on twelve shapes and fits the speeds in `tables.py` (`real_reads.out`) |
| `tables.py` | The shape of each table, and the bytes, server time and memory of a pass |
| `wallets.py` | A day of reads, and an epoch of a restore, for each wallet |
| `run_day.py` | Syncs on synthetic traffic with real reads, at one rate of payments |
| `pad_schedule.py` | How the two-action wallet pads its queries to hide the number of false matches, with toy runs against honest servers, lying servers and payers who grind for matches |
| `window_ladder.py` | How many aligned windows cover a range of blocks, and the extra bits per entry when a sorted list of short hashes is split among them |

`sh build.sh` compiles both reads with clang. `run_day.py` also needs numpy, blake3, pycryptodome, 6 GB of memory and `libtrial.so` from [the fee-note prototype](../../wallets/fee-note-channel/prototype). `run_day.out` has its output at 1, 10, 30 and 100 payments per second, and `run_day_times.out` has the times, which go to standard error. The scripts that print the pages' tables are in the pages' own folders.

## The tables

Each epoch has an index of its words, a retrieval table in which a word's entry is the sum of three 8-byte cells, at a load of 0.74 words a cell; a table of bundles, two to a record where they fit, with a path to the block's root; a table of ciphertexts; and segments of the note tree. A closed epoch has its tree, in rows of eight leaves with their path, and a router that gives a word's row. The two-action wallet's pointers take a further table. Every request has its own secret. For each table the model picks the height that minimizes bytes plus server time, counting one core-second as 400 kB, and it downloads words, routers, trees or pointers whole where that is cheaper.

The traffic is assumed: all payments have two inputs and no text, a fifth are first payments, one bundle in 16 carries the epoch before its block's, and a header has 1,500 bytes. A wallet syncs three times per day with one server, which may lie, and holds no digest of its tables.

## The runs

`run_day.py` fills the first blocks of each table with real contents, and repeats blocks up to the full size. It plants a payment by the wallet, a first receipt and a later one, finds them through the lists and the index, and checks Merkle paths and absence proofs. Other people's bundles are random bytes, a fast mixer stands in for the keyed hash of labels, and boxes are not opened. It then makes each pass of the day twice: alone, and among 64 requests to the same table. Downloads in the clear are counted at the model's sizes, except the two-action wallet's lists, which are coded.
