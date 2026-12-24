# The hash-tree signers on a device

This is the firmware of [the 17 kB signer](../../../notes/signing/stateless-hash-signer.md) and of [the wider one](../../../notes/signing/recursive-hash-signer.md), for [the Cortex-M4 emulator](../cortex-emulator/). The scripts that print figures are in the folders of those pages.

| File | What it holds |
|-|-|
| `tree.c` | The signer, for either set. It makes two or three passes, each from the seed. The first keeps a digest of every 256 bytes of the signature, the others compare, and the last sends what agrees |
| `kernels.py` | Writes `kernels128.s`, `kernels192.s` and their headers: a BLAKE3 compression for each shape of input, such as a chain step or a try in a search. A second form keeps state in FPU registers |
| `latch.c` | A bare firmware that shows a message, reads a button twice and signs |
| `trees.py` | Builds and measures the firmware, runs the pages' C signers, and has a verifier in Python. `ledger` gives the flags for a ledger's identifier and its known answer |
| `campaign.py` | The fault runs |
| `checks.py` | Makes signatures that break one rule each, and shows that the verifiers refuse them and that each passes once its check is deleted. It also compares the firmware with the vectors of Lean's signers (`checks.out`) |

The firmware has the identifier of a test ledger unless it is given another, and the scripts use fixed seeds.

A fault run counts a one-time key as reopened if the device sends a value on one of its chains above the value that an honest signature shows. Instructions inside IT blocks are left out.
