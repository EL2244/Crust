# Table lookups

This comparison times constant-time lookups in a table of P-384 points and is one of the [ablations](../README.md) of [this note](../../../README.md). [Scanning by byte planes](../../../writeup/05-fixed-base.md#batched-table-scans) is fastest on Ice Lake, Granite Rapids, Zen 4 and Zen 5 at every table size. A byte plane holds the same byte of every entry, which lets many lookups share one shuffle.

    CORES=0-7 sh run.sh my-machine      # x86-64 Linux with AVX-512, gcc and clang; a minute; writes ../results/my-machine/tables.csv

[scan.c](scan.c) reads 13 entries of 96 bytes from one table of 32, 64 or 128 entries. The results below are for a table of 64 entries, in cycles per lookup and table entry, and each value is the range over the four cores. For the planes, gcc needs up to 1.5 at 32 entries and up to 1.2 at 128 entries.

| form | method | clang | gcc |
|---|---|---|---|
| planes-128 | byte planes in 128-bit registers, with the transposition back to words | 0.4 to 0.5 | 0.8 to 0.9 |
| masks-128 | a masked pass over the table for each lookup, in 128-bit registers | 4.0 to 5.6 | 3.8 to 5.0 |
| masks-256 | the same in 256-bit registers | 2.1 to 3.7 | 2.2 to 3.2 |
| ternlog-256 | the same, with one instruction for mask and sum | 1.6 to 2.3 | 2.2 to 3.3 |
| plain-masks | a masked pass in plain C | 4.5 to 6.1 | 10.1 to 13.7 |
| plain-folded | plain C on a table of exclusive ors of entries, which are recombined by masks from the bits of the index | 3.2 to 4.2 | 3.2 to 4.2 |

Each form is tested with every index in each of the 13 lookups, and changing a byte in the planes or in the folded table must make the test fail. The forms are compiled C, and each is timed on its own through [turns.h](../turns.h) with the table in the first-level cache. The scans in the shared assembly of the C and Rust implementations are timed inside key generation, in [layouts](../layouts/README.md).
