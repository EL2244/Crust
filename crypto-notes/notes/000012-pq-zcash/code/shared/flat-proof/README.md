# Shared parts of two short proofs for BLAKE3 circuits

[The flat wallet proof](../../../notes/short-proofs/flat-wallet-proof.md) and [the commit-first block proof](../../../notes/short-proofs/commit-first-block-proof.md) share these files. Each one's `build.sh` compiles them with [`../binary-kernels`](../binary-kernels/), for AVX-512 with VBMI, VBMI2, GFNI and VPCLMULQDQ.

| File | What it holds |
|-|-|
| `program.h`, `builder.h` | A format and a builder for the verifier as a list of hash calls and field operations. Under `-DHOOKS`, the environment variable `SKIP` names a check for a test to remove |
| `kernels.h`, `cauchy.h` | The prover's inner loops, and Cauchy sums by a product tree |
| `keccak8.h`, `blake3.c` | Keccak on eight states at once, and BLAKE3 |
| `keccak_search.h` | Grinding (the search for a proof-of-work nonce) and field inversion. `make_keccak_search.py` generates it |
| `portable/` | Versions of the vector kernels for AVX2, or for SSE4.1 with carry-less multiplication. A script `make_portable.py`, [one for the first proof](../../short-proofs/flat-wallet-proof/portable/make_portable.py) and [one for the second](../../short-proofs/commit-first-block-proof/portable/make_portable.py), puts them in place |
| `list_test_bound.py` | The errors of [the projected-quotient test](../../../notes/short-proofs/projected-quotient-testing.md) for uniform challenges, rounded up |
| `sample_circuit.py` | A generator of small circuits, made of Merkle paths and adders, and of witnesses for them |

The last two scripts give their usage at the top.
