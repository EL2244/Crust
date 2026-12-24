# Shuffling lattice keys with one short broadcast: code

These programs support Sections I and J of [the page of that name](../../../notes/delivery/broadcast-key-shift.md).

| Program | What it does | Output |
|-|-|-|
| `python3 sizes.py` | Chooses the six parameter sets. Prints the bounds of a hop, the sizes, the statistical errors and the core-SVP block sizes, using [the shared estimator](../../shared/lattice_size.py). Compares them with the least valid modulus and with longer lists | `sizes.out` |
| `sh run.sh` | Builds `hop.c` and runs it on the sets of `sizes.out` | Checks in `hop.out`, times in `hop_time.out` |
| `table.c` | Counts failed builds of the retrieval table at several lengths. Its first line gives the command | `table.out` |
| `sh rate.sh` | Times [the hiding prover for BLAKE3](../../shared/blake3-proof/) on two shapes | `rate.out` |
| `python3 costs.py` | Counts the hash calls of a hop proof and the terms of the matrix products in each proof, and computes the estimates for the election, the ledger, restored wallets and young notes, from the sizes and the two saved timings | `costs.out` |

`hop.c` issues 1,024 entries, shuffles them, follows and opens them, and tries false openings, under the bounds and table length of a list of $M$ entries. It has no proofs. Its matrix products are in `kernels.h`, and its table is in `table.h`. In the sets for $2^{32}$ entries, few of these owners ever need a hint bit, so the sets for $2^{20}$ are the ones that test the table. A 48-byte $hd$ keys BLAKE3 by its first 32 bytes. Gaussians are rounded Box–Muller samples, seeds are fixed, and nothing is constant-time.

`run.sh` needs GCC on x86-64 and the variable `BLAKE3`, which names the folder of the BLAKE3 C sources. It writes the times to stderr. `table.c` needs OpenMP and about 130 MB per thread. The saved times are from one core of a Xeon Platinum 8488C.
