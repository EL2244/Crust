# Firmware for keys that the device shifts

Signers for [the Cortex-M4 emulator](../cortex-emulator/), in the formats of [`shifted-keys`](../shifted-keys/): the [one-message key](../../../notes/keys/either-order-signing.md) of the tower (scheme 1) and [under a debt](../../../notes/keys/deferred-authorization-debts.md) (scheme 2), and the [key shifted twice](../../../notes/keys/either-order-under-recursion.md) (scheme 3). The many-message signer shares some of these files, and is in [its page's folder](../../keys/rerandomisable-lattice-signatures/device/).

`sh run.sh` writes the three outputs. It needs the emulator's tools, Rust for the test vectors, and the Python packages numpy, blake3 and pycryptodome.

| File | What it holds |
|-|-|
| `signer.c`, `common.h` | The signer, behind `signer.h` of [the device kit](../device-kit/). The options are at the top |
| `kernels.py` | Writes `kernels.s`: a row of the matrix product, and the product of a challenge with a short polynomial |
| `build.py`, `frame.c` | Link a signer with its matrix, alone |
| `host.py` | Requests, the verifier and ring arithmetic, written from the format |
| `measure.py` | Compares replies, exports and refusals with the reference, and counts cycles and memory, from the message to the wiped memory |
| `whole.py` | Runs schemes 2 and 3 inside [the wallet shell](../device-shell/), from reset, in 16,384 bytes of RAM |
| `fault_runs.py`, `attack.py` | Inject one fault a run, and work out what the host learns from the reply |

**Memory.** The transformed matrix is in flash, at 57 kB. A trial keeps the seven transforms of the mask, and 16 bits for each coefficient of $Ay$: the high part, and the distance of the low part from the nearer end of its range. After the accepted trial the signer computes the shifted key and the mask again, and finds $u$ and the hints from the verifier's equation.

**Rechecks.** With two runs, the setup, every trial and the last step are computed twice and compared, and a check sum guards what they share. The last step hashes $w_1$ again and compares the challenge. The secret is wiped after the final test, since the second run needs it, and before anything is sent.

**Time.** A trial stops at the first polynomial that fails, as the proofs allow. With `FIXED` it makes all its tests. `measure.out` lists the functions whose time then still varies. They read the challenge, the hints or the shift, and not the secret or the mask. Some addresses in RAM depend on secret values, which costs no time on a core without a data cache.

**The shell.** It rebuilds the message of the recursive design's default signer. For scheme 2 this is the message $m$. For scheme 3 it stands in for the word $\phi$ of Appendix B of that scheme's page, and the sighash lacks the hash of the shifted keys.

**Faults.** In `fault_runs.out`, the host has the honest reply to the same request and knows the shifts. A polynomial of $s_1$ counts as found if it follows by one division in the ring. *Halt* means that nothing is sent. Seeds and requests come from fixed test seeds.
