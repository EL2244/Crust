# The link

This folder proves that the hints of one slice of a table are right for its rows. Appendix E of [the page](../../../../notes/delivery/keyless-window-tie.md) gives the cubes, trees and rounds.

| File | What it holds |
|-|-|
| `build.c`, `queries.c` | The box's Build with its digits kept, the coded table, the noiseless queries and the quotients. Products over the integers use floating-point transforms on short pieces, and every equation is tested before it is committed |
| `prover.h`, `prover_run.h`, `prover_code.h` | The prover: the steps in order, and the rounds that undo the two codes |
| `byte_forest.h`, `bit_layers.h` | The large trees over bytes. Their lowest levels are recomputed from the bytes and never stored |
| `verifier.h`, `verifier_end.h` | The verifier, as constraints for a recursive step. Outside a circuit the same constraints are interpreted |
| `wallet.h` | The values that follow from the challenges, which the wallet recomputes |
| `link_test.cc` | Proves and checks one slice; its usage is at the top |

[`../common`](../common) has the field of $2^{127}$ elements, product trees, the change of field and ring switch, and the opening, each with its constraints.

    bash faults.sh > faults.out

The tests take about ten minutes on 8 cores and 9 GB. They prove small slices of both codes and compare the hints with the box's. Then come cheating provers. Each plants a false hint, row, digit, query or export, and most adjust later messages to hide it for as long as they can. One check then stands in the way, and the proof passes once that check is deleted. Others skip the grinding of one round. Hints of 32 bits pass the verifier, and so do faults that are made up for in a value left to the wallet. It is the wallet that refuses these.

The code requires GCC, Clang and AVX-512 with GFNI, VNNI and VPCLMULQDQ. Only public data passes through it. The tests use fixed tables, seeds and salts. The outside oracle that expands the masks, the sparse code and the $\varphi_t$ is instantiated with ChaCha20.
