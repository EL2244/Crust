# The key proof on a small device

A prover for the key proof of [hash-based key blinding](../../../../notes/keys/hash-key-blinding.md), for a Cortex-M4 and for the host. It makes the SHAKE128 format of Section 9 and the BLAKE3 format of Section 8, which is the signature of [one signer's proof per payment](../../../../notes/signing/signer-proof-payments.md). Masks, messages and bytes are those of the Lean prover, as [`prove.py`](../row/prove.py) computes them from their definitions.

| File | What it holds |
|-|-|
| `row.c`, `row.h` | The signer: keys, masks, commitment, sumcheck and openings |
| `field.h`, `kernels.py` | Field products and maps on bit planes, in C and in Thumb-2 assembly |
| `hash.h`, `tables.py` | The calls and the constants of each format |
| `build.py`, `host.c` | Builds for the emulator and the host, and the reference signer |
| `firmware.py` | The signer inside [the wallet shell](../../../shared/device-shell/) |
| `recover.py`, `equal_masks.py`, `campaign.py` | Key recovery from replies with repeated or degenerate masks, and fault runs |

## How it fits

The eight polynomials are stored as bit planes over $\mathrm{GF}(2^{16})$, where a product by an evaluation point is a few table reads at public offsets. Columns are computed 32 at a time, once to commit and once more to open. The sumcheck borrows the room of the polynomials, which are then rebuilt from the mask calls. Its first five rounds come from products of bits on the grid $\{0,1,\infty\}^5$.

No byte leaves before every call has been made. The reply is the blinded key and then exactly the bytes that the verifier reads. No branch or address depends on a secret.

The *self-checking* form tests every constraint on the witness, makes commitment and messages twice from the seed, and compares each stratum's tree with the first before it opens a column. A *stratum* is a range of columns of which the proof opens one. The *known-answer test* is a run on fixed inputs, with two strata and no search for nonces.

## Running it

`python3 run.py` tests the prover against the reference and the verifiers, and measures cycles, memory and hash calls. Its output is in `run.out`. There the mean is taken at the expected number of nonces, while the breakdown by function averages the runs as they fell, `blake-short` is the shape with 24 openings, `flash1` and `flash2` are the emulator's two models of slow flash, and RAM includes the stack.

`sh faults.sh` runs the fault campaigns, in about ten core-hours. Its output is in `faults.out`. A line that starts with `KEY` counts runs after which `recover.py` finds the secret from the bytes sent, or that sent the key from which the masks follow, and names the functions or variables that were hit. These counts are lower bounds, since only a few ways of recovering the key are tried.

Besides what [the emulator](../../../shared/cortex-emulator/) needs, the scripts use the Python packages blake3 and pycryptodome.
