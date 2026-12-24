# ML-DSA for a small device

`mldsa.h` is ML-DSA (FIPS 204) for a Cortex-M4 that keeps only a seed. It serves the three parameter sets and runs on [the emulator](../cortex-emulator/), with the Keccak, NTT and product kernels of [the device kit](../device-kit/). Vectors take three bytes a coefficient, and the signature is built where the commitment was. Its running time shows the number of attempts and which test rejected each.

| Layout | Flags | What it does |
|-|-|-|
| small | none | Expands the matrix at each use, and keeps $t_1$ and $t_0$ |
| least | `-DKEEP_T=0` | Also recomputes $t$, one row at a time |
| fast | `-DMATRIX=2 -DKEEP_S=1` | Expands the matrix and the secrets once, into RAM |
| shared | `-DMATRIX=1` | Reads one fixed matrix from flash ([the shared-matrix variant](../../../notes/signing/hidden-stock-signatures.md)). Adding `-DKEEP_S=1` expands the secrets once |

- `plain.c` puts the signer under `signer.h`. With `-DCHECK=2` it verifies and repeats the accepted attempt, and with `-DCHECK=3` it repeats everything. `expanded.h` hashes the expanded key in the encoding of Appendix E.1 of [the standard-parts design](../../../notes/systems/standard-parts-design.md).
- `mldsa.py` is the host's reference, and `openssl.py` calls OpenSSL 3.5. `kat.py` writes the known answers, for the standard's matrix only.
- `python3 run.py` compares replies byte for byte with both, tries altered signatures on the three verifiers (the device's is in `verify_test.c`), and prints cycles and memory (`run.out`). Time is a line in the number of attempts, so it fits that line to 300 runs and reads it at the mean and the 99th percentile of 20,000 signatures (`fit.py`, `attempts.out`).
- `python3 checks.py` makes signatures that break one rule of the verifier each, and shows that each passes once its check is deleted (`checks.out`).
- `python3 totals.py` adds these calls up for [hidden standard signatures](../../../notes/signing/hidden-stock-signatures.md), [the standard-parts design](../../../notes/systems/standard-parts-design.md) and [the wallet options](../../../notes/wallets/wallet-options.md), with an encapsulation and a KMAC call from `calls.c` (`totals.out`).

The scripts need numpy and blake3 besides the emulator's requirements, and use fixed seeds.
