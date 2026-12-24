# The many-message signer on a Cortex-M4

Firmware for [the scheme](../../../../notes/keys/rerandomisable-lattice-signatures.md) on [the emulator](../../../shared/cortex-emulator/), in the format of the many-message key in [`shifted-keys`](../../../shared/shifted-keys/), with the tables of `../table_full.h`. It shares files with [the other signers under shifted keys](../../../shared/shifted-key-device/), and needs the same tools and mpmath. `sh run.sh` writes the three outputs.

| File | What it holds |
|-|-|
| `signer.c` | Keys, the shift, and the three ways of rechecking |
| `sampler.h`, `big.h`, `finish.h` | A trial up to the exact test; its long products; the verifier's tests and the encoding |
| `kernels.py` | Writes `kernels.s`, the inner loops, and `second.s`, the transform modulo a second prime |
| `model.py` | Appendix B in exact integers |
| `test.py`, `test.c` | Compare single trials with the model, on streams crafted to reach each cell of the tables, and compare their times |
| `measure.py` | Compares replies, exports and refusals with the reference, and counts cycles and memory |
| `fault_runs.py` | Injects one fault a run, and works out what the host learns |

The two products of the exact test are kept to 224 bits, and taken in an order that suits the device: the weights $m_x$ are raised to their counts. The signer keeps $y_1$ as transforms and never stores $y_2$, since the verifier's equation gives $u$ and the hints.

Up to the exact test, the time of a trial depends only on which draws the mask discards. A trial that passes then takes longer. Some addresses in RAM and in the table of weights for $y_0$ depend on secret values, which costs no time on a core without a data cache.

The runs use the test vectors of `shifted-keys`. In `fault_runs.out` *halt* is refusal 6, and the device's random word is the same in the honest and the faulty run, as if its generator were stuck. Then any change of path gives another valid signature, which does no harm unless it shares the mask. A polynomial of $x_1$ counts as found if it is sent, or follows from the two replies by one division in the ring.
