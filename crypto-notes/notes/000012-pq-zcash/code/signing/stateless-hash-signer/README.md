# Figures and small cases for the stateless hash-based signer

These scripts go with [the page on the signer](../../../notes/signing/stateless-hash-signer.md). Run each as `python3 NAME.py`, and compare with the stored output `NAME.out`. The first two need mpmath.

- `figures.py` computes the sizes, the counts of hash calls, the density of the windowed set, the numbers of targets in Theorem A, and the bits that Theorems A to C give.
- `cover.py` computes $X$ and $X_2$, the two moments in Lemma 4, which govern the share of digests that a key's signatures cover.
- `toys.py` checks two things at tiny parameters: Lemma 4, exactly, and the routing constraints of Lemma 5, exhaustively.

`signer.c` is a signer and verifier for Section 2, for test keys only. `device.py` runs [the firmware](../../shared/hash-tree-device/) on the Cortex-M4 emulator, compares its signatures with those of `signer.c`, and prints cycles and memory. `device_faults.py` injects the faults of Section 9 into it, and takes a few hours of one core. `sh run.sh` writes every `.out` file.

In the output of `figures.py`, the labels *fixed*, *random* and *compressing* stand for Theorems A, B and C. Bits are $\log_2$ of the work at which a bound reaches 1. Theorem B takes the hash as a random function, and the other figures assume the generic values of Section 5 or, where marked *wider*, the wider hypotheses of Section 8.

[`circuit/`](circuit/) has a signer, the routed and unrouted circuits for the statement of Section 7, and their proofs.

The figures of Section 9, for a one-time key that signs two digests, come from [`two_uses.py`](../../shared/one-time-key-reuse/two_uses.py) with the argument 128.
