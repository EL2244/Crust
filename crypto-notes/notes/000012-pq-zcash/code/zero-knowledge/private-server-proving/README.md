# Private proving on one server: programs

These programs produce the figures in Section H of [Private proving on one server that the client never checks](../../../notes/zero-knowledge/private-server-proving.md). [The page on encrypted runs](../../../notes/zero-knowledge/encrypted-run-proofs.md) uses some of them too.

| Program | What it does |
|-|-|
| [`client-proofs/`](client-proofs/) | Makes and verifies three proofs with [the BLAKE3 prover](../../shared/blake3-proof/): the whole chain of 500 compressions (`chain`), the blind refuter's statement (`refuter`), and the decryption proof of the page on encrypted runs (`verdict`). Each run also forces proofs of false statements, which the verifier must refuse |
| `client.c` | Times BLAKE3 compressions across SIMD lanes and AES in counter mode, and measures the rate of the time-stamp counter |
| `keyswitch.c` | Times transforms over 30-bit primes and key switches at degrees 2^12 to 2^15, and checks their noise |
| `wide.c` | Times arithmetic modulo a 100-bit prime and a range check by logarithmic derivatives |
| `binary.c` | Times the inner loops of a Ligero argument over GF(2^16) |
| `fold_norms.py` | Simulates the fold of honest rows, with and without signs (numpy, about 20 s) |
| `costs.py` | Sizes fold-decrypt and adds up the costs of both constructions, from the saved times. It also prints the error terms, block sizes and key sizes of Section H. `sizes.py` holds the shape of the inner proof |

`sh run.sh` builds and runs the timed programs and rewrites their `.out` files, and fails if a check does. They need AVX-512 with IFMA, GFNI and carry-less multiplication. Then run `python3 costs.py`, which also reads `cost_model.out` in [the other page's folder](../encrypted-run-proofs/).

The saved times come from one core of a Xeon Platinum 8488C, in ticks of its 2.4 GHz counter. The C programs give the least of several readings, on random data. The degrees and moduli in `keyswitch.c` are chosen for timing, and are not parameters for an encryption scheme. `client-proofs` gives the median of 41 runs: `check` is the chain computed in the clear, `fixed_setup` the setup of an empty circuit, which hashes the system's fixed matrices, and `layout` the rest of the setup. Only `refuter` and `verdict` have constants that change with the session, so `costs.py` charges them their layout. `prove` includes making the witness and verifying the result. Its ciphertexts are random, with a valid witness planted, and its keys come from a fixed seed.
