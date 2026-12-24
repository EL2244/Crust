# The ladder signer on a device

`ladder.c` is [the guarded signer](../reference/src/guarded.rs) for [the Cortex-M4 emulator](../../../shared/cortex-emulator/), with the main set of [the page](../../../../notes/signing/ladder-hypertree-signatures.md) or its form with shared roots. It has the two passes, the gate, the fingerprint and the padding of Section H. The approval and the display belong to the firmware around it. `python3 kernels.py` writes its BLAKE3 compressions, in `kernels.s` and `kernels.h`.

`python3 run.py` compares the device's replies with those of the reference signer, and prints cycles and memory. Its output is in `run.out`. It needs Rust and the emulator's tools.

Padding fixes the number of calls in a pass. The cycles still vary a little, because a try in a search costs more than a padding call.
