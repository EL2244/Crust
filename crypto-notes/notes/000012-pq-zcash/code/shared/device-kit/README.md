# Common parts of the device firmware

The signers that run on [the Cortex-M4 emulator](../cortex-emulator/) share these parts.

| File | What it holds |
|-|-|
| `device.h`, `device.c` | The ports, copying and wiping, and the BLAKE3 hash |
| `blake3_asm.py` | Writes `blake3.s`, the BLAKE3 compression in Thumb-2 assembly |
| `shake.h`, `shake.c` | SHAKE, cSHAKE256 and KMAC256 around the emulator's Keccak assembly, or portable C on a host |
| `ntt.h`, `ntt_asm.py` | Arithmetic modulo the prime of FIPS 204; the script writes `ntt_asm.s`, the transform and its inverse |
| `blake3_fpu.py` | Writes `blake3_fpu.s`, a faster replacement that keeps part of the state in FPU registers, which it does not save (callers are built with `-mfloat-abi=soft`), and makes compressions for fixed shapes of input |
| `calls.c`, `calls.py` | The cycles of one call of BLAKE3 and of Keccak, in `calls.out` |
| `mlkem.h`, `mlkem.c` | ML-KEM-1024 for a sender: the key from its seed, the key test and encapsulation, in 4.6 kB |
| `mac.h`, `mac_asm.py` | Pointwise products with a matrix entry as FIPS 204 samples it; the script writes `mac_asm.s` |
| `sparse.h`, `sparse_asm.py` | Products with a sparse challenge polynomial; the script writes `sparse_asm.s` |
| `sha2.h`, `sha2.c`, `sha2_k.h` | SHA-256 and SHA-512; `sha256_asm.py` and `sha512_asm.py` write the assembly, which [the SLH-DSA signer](../slh-signer/) tests |
| `signer.h` | The three calls that a signer offers: key, sign and known-answer test |
| `bare.c` | The least firmware around a signer, for the cost of signing alone |
| `kit.py` | Links a signer and writes requests for `bare.c` |

`python3 test.py` compares the hash with the Python package blake3, tries each kind of fault on a toy signer, and tries skipped instructions in an IT block on `test_it.s`. Its output is in `test.out`. `test_shake_ntt.py` tests the sponge against hashlib and pycryptodome and the transforms against their definition, and counts their cycles (`test_shake_ntt.out`). `test_kernels.py` calls single kernels, here and of the signers, checking memory and saved registers against their definitions; [`assembly_test.py`](../assembly_test.py) runs it.
