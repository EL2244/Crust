# The hash-chain binder

These programs go with [A mercurial commitment from run-length hash chains](../../../notes/commitments/hash-chain-binder.md).

| File | What it does |
|-|-|
| `binder.py` | The reference implementation: Soft, Open, Hard and Ver, and the relations Vr and Hd as the loops that a circuit would run, for sets 0 to 2 |
| `test.py` | Runs every algorithm on random inputs and counts its hash calls. It checks that altered openings are refused, and so are witnesses that break one rule on a loop's shape or hold other numbers in place of bits. It prints test vectors and forges on a soft key that has been opened 32 times |
| `counts.py` | Computes the search for a valid digest, the quantum bounds of Lemmas 3 and 4, also for keys that share a label, the bits that the collision terms leave, the lower bounds of Section 3 and the calls saved by trees. It also estimates the median of $p_n$, for a key opened $n$ times, from 500 samples |
| `open.c`, `device.py` | Open as firmware for [the Cortex-M4 emulator](../../shared/cortex-emulator/), on [the device kit](../../shared/device-kit/). The script compares the openings with the reference, and fits the cycles to a fixed part and a cost per try of the search |

To run them, use `python3 test.py`, `python3 counts.py` or `python3 device.py`. All three depend on blake3. The last two also depend on numpy, and `device.py` on the emulator's tools. The seed in each is fixed. `test.py` is the slowest, at two to five minutes. Saved output for each program is in the `.out` file that shares its name.

The test vectors use the bytes 0 to 31 as the label, 32 to 63 as the seed and 64 to 95 as the message.
