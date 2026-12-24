# The flat ledger's oracles

The flat design's wallet provers, records and test chains take their random oracles $G$, $G'$ and $G''$ from these files. Once its items are hashed, [the block prover](../keccak-block-proof/) makes only short calls of $G'$, and it has its own code for them. There are two builds. By default $G$, and $G''$, which gives the keys of Merkle trees, are [keyed BLAKE3](../../../notes/systems/hash-modes.md), and $G'$ is BLAKE2b on whole inputs. With `-DBLAKE2B_CHAIN`, or `BLAKE2B_CHAIN=1` in the environment for Python and the build scripts, they are [chains of one-block BLAKE2b calls](../../../notes/quantum-proofs/chained-blake2b-oracles.md).

| File | What it holds |
|-|-|
| `oracles.h` | Both builds in portable C, one call at a time and in vector lanes |
| `wallet_oracle.h` | $G$ on the vectors of [the tower kernels](../tower-kernels/), with the grinding step, for the wallet provers |
| `block_proof_sizes.json`, `wallet_figures.json` | measured sizes and times, which scripts read through `figures.py`; `run.sh` rewrites those scripts' outputs |
| `oracles.py` | The same functions from `hashlib` and the `blake3` package |
| `test.sh` | Compares the two on inputs from 0 to 128 kB, for three instruction sets (`test.c`, `test.py`, `test.out`); `sh test.sh time` times them |

A label is its text filled with spaces to 40 bytes: `pq ledger G ` and the role for $G$, and the 16 bytes of the personalization string for a long call of $G'$. BLAKE3's key is the first 32 bytes of the label.
