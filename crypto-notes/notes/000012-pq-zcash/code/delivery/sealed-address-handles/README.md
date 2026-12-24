# Sealed address handles: an executable model

This is a model of the protocol in [Sealed address handles and a 25-byte scan record](../../../notes/delivery/sealed-address-handles.md). It runs payers and wallets through random histories, to see whether the scan finds every note that it should and credits nothing false.

- `model.py` implements Issue, Open, Accept, the key schedule, Note, Try, Memo, the block tree, the stream, Scan, Sync and recovery.
- `histories.py` adds the payer's rule and generates the histories. Transactions are delayed, censored or abandoned, and payers lose their counters. An attacker copies outputs, makes dust and malformed outputs with the channel key, and alters entries, handshakes and memos. It also posts handshakes that were made without the handle's secret, or that name a late start block. The script then repeats the run four times, each time without one rule: the gap, the deadline, the wait after losing counters, or taking a smaller start block.
- `sizes.py` prints the sizes of the handle, entry, handshake, header and record.
- `costs.py` computes the downloads, the work and the terms of the bounds that Sections D to F of the page quote.

Run each of the last three as `python3 NAME.py`; their outputs are in the `.out` files. The model needs the Python package `blake3`, and a C compiler to build the ML-KEM-1024 in `../trial-decapsulation/mlkem_plain.c`. As on the page, `blob` is a handshake. Mode `S` marks a self handle.

Epochs and lifetimes are short, a receiver has twelve indices per epoch, and one hash stands in for the shielded core. Only outputs have records. Entries go straight to payers, and streams, handshake lists and memos straight to wallets, so the streams and lists are authentic by construction. Blocks are never reverted, and no receiver is restored during a history. Misses are counted over final notes, leaving out those in mode M whose handshake arrived after the retention period.
