# Code for the wider hash-based signer

These programs go with [the page on the recursive design's signer](../../../notes/signing/recursive-hash-signer.md). `sh run.sh` builds the signer and writes every `.out` file. It needs gcc, Python 3, mpmath and the tools of [the Cortex-M4 emulator](../../shared/cortex-emulator/).

| File | What it does |
|-|-|
| `signer.c` | Implements the signer and verifier of Section 2. It signs under test keys, flips every bit of one signature in turn, and converts signatures to a mirror key (Section 7). |
| `device.py`, `device_wallet.py` | Run [the firmware](../../shared/hash-tree-device/) on the Cortex-M4 emulator, alone and inside [the wallet firmware](../../shared/device-shell/). They check its signatures and print cycles and memory. |
| `device_faults.py` | Injects faults into that firmware. It takes a few hours of one core. |
| `figures.py` | Computes the sizes, call counts and densities, and the classical and quantum bits that Theorems A′ and B′ give. It also samples the cost of a forgery after a one-time key has signed twice. |
| `swap.py` | Checks on a toy hash that the counter swap reproduces the signer's search, and that digests can be drawn in advance. Each check has a control that should fail. |
| `cover_count.py` | Checks on toy hashes the steps "Cover" and "Running out" in the proof of Theorem A′. |
| `rows.py` | Searches toy models of the routing, the tally and the spread rule (Section 6) for a false acceptance. It then deletes some checks in turn. A count of 0 after `deleted:` means that the toy stays sound without that check. |

`build/signer words 2` prints the vectors in `words.out`, which [the Lean test](../../../lean/signing/recursive-hash-signer) reads. [Its output](../../../lean/runs/WideSignerVectors.out) is among the Lean runs.

The costs of a forgery after two builds have signed under one seed come from [`two_uses.py`](../../shared/one-time-key-reuse/two_uses.py), with the argument 192.

The bits for Theorem A′ rest on the assumed values of its games, which Section 3 lists. The C signer is for test keys: it does not run in constant time or resist faults, and no test reaches the case where a search gives up.
