# The device's signer on a Cortex-M4

Firmware for KeyGen, Tag and Sign of [the scheme](../../../../notes/keys/shift-after-sign-signature.md), on [the emulator](../../../shared/cortex-emulator/), at sets I, II and III. Keys, tags, challenges and replies are those of `../signer.h`, whose Shift and Verify finish each reply. `sh run.sh` writes `run.out`. It needs GMP, mpmath and the tools of [the other lattice signers](../../../shared/shifted-key-device/), from which it takes some kernels.

| File | What it holds |
|-|-|
| `signer.c`, `trial.h` | Keys, the filter and three ways of rechecking; a trial and the reply |
| `tables.py` | The sampler's tables, and its bounds in interval arithmetic |
| `kernels.py`, `build.py`, `params.c` | Write the inner loops and the constants; run the host's side |
| `model.py` | The signing loop in exact numbers |
| `run.py`, `test.c` | Compare trials and replies with the model, and count cycles and memory |

**The sampler.** No coordinate is drawn at high precision. As in [the many-message signer](../../rerandomisable-lattice-signatures/device/), the nonce $y$ is proposed from 32-bit tables whose weights $\varpi$ are known integers, with $D\le\nu\varpi$ on their support. It is kept with probability $D(y)/(\nu\varpi(y))$, computed once a trial to 224 bits and lowered by $2^{-170}$. The two decisions of a trial compare a 192-bit uniform value with a ratio, and the device halts if the value falls in a window around it, of width at most $2^{-166}$. Outside the window each decision is the exact one, up to $2^{-190}$, so only the window, the margin of $2^{-170}$ and the mass outside the support are lost. This is an $\eta_s$-sampler for the whole nonce, and for the decision to accept, at $\eta_s=2^{-165}$. It costs a factor $\nu<1.003$ in trials.

**Products.** $Ay_1$ is computed over the integers, modulo two primes with a full transform, and then reduced modulo $q$.

**The stream.** A 64-byte seed is hashed from the inputs that Section B lists, with the 32-byte digest of the firmware as $ver$. Each trial reads SHAKE256 of that seed and its number. The tests take seeds, requests and $\mathrm{rnd}$ from fixed values.

**The message.** The signer compares the sighash in the request with the 32 bytes that the firmware around it passes in. In set III the sighash has 48 bytes, and the last 16 are signed as the host sent them.

**Time.** A trial's time depends on which draws it discards and on the challenge. The number of tries of KeyGen is a property of the key, and shows in the time of every signature.
