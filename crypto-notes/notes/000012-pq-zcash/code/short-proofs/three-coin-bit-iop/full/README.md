# The prover and verifier at full size

This is the wallet proof of Sections B and F of [the page](../../../../notes/short-proofs/three-coin-bit-iop.md), with the BLAKE3 layout of Section H. It runs the eight three-challenge parameter sets for 512 MB in `../bounds.out`. It needs GCC, a processor with AVX-512, GFNI and VPCLMULQDQ, and the Python package blake3.

    python3 run.py check > check.out    # about five minutes
    python3 run.py time > time.out      # about one minute

For each set, `check` makes one proof and counts its bytes, hash calls and field products. It compares the hashes and the statement with the blake3 package, and averages 32 proofs made without grinding. Then it tries altered proofs and cheating provers, with 4 grinding bits, and runs each cheating prover again without the checks that refuse it. `time` gives the time of each stage on one core, and the peak memory of a process that proves and verifies.

## The statement and the hashes

Call $j$ computes $`x_{j+1}=\mathrm{BLAKE3}(x_j,x_{j-1})`$ on 64 bytes. The witness starts from $x_0$ and $`x_{-1}`$, and the statement is the last output. The glue fixes each chaining value, and ties each message to the call before.

The tree hash, the digest hash and the oracle are BLAKE3 in keyed mode, with a tag and an address as the key. The statement's calls are not keyed, so their flag word differs. Digests have 32 bytes and nonces 3. The start of the chain and the prover's seed are fixed test values in `main.cpp`. The digest hash absorbs the previous digest and the new message, and then the nonce in one more call.

## Files

| File | Contents |
|-|-|
| `field.h` | The fields $\mathbb{K}$, $\mathbb{F}$ and $\mathbb{E}$, vectors over $\mathbb{K}$, and the additive FFT of [Lin, Chung and Han](https://arxiv.org/abs/1404.3458), with the change of basis of [Gao and Mateer](https://doi.org/10.1109/tit.2010.2079016) |
| `blake3.h` | Keyed BLAKE3, on one input or sixteen |
| `protocol.h` | Parameters, cells, slots and strands, the glue, the challenges, and formula (2) |
| `quotient.h` | The assignment and the coefficients of the symbol rows |
| `prover.h`, `verifier.h` | The three rounds and the body; the validator and $\mathrm{Check}$ |
| `main.cpp`, `run.py` | Tests and timing |

The lanes' points, the $\xi_i$ and the first domain are elements of $\mathbb{K}$ numbered by their bit patterns. The second domain lies in sets $`y_0\mathbb{K}^{*}`$ with $y_0\notin\mathbb{K}$, so that its encoding is again an FFT over $\mathbb{K}$, on the coordinates of the rows.
