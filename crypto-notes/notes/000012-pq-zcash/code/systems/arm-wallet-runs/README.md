# Wallet provers on AArch64

The programs and runs behind [Wallet provers on 64-bit Arm](../../../notes/systems/arm-wallet-runs.md).

| File | What it does |
|---|---|
| `payment.sh`, `tower.sh` | The wallet provers and the verifier of the recursive design, and the provers of the short and the graded tower |
| `leaf.sh`, `flat.sh`, `verifiers.sh` | The BLAKE3 leaf proof, the flat design's wallet proof, and the towers' block verifiers with a light one (`verify_block.c`). With `tower.sh` they share `runs.sh` |
| `verifier_inputs.sh` | The circuit files and proofs that `verifiers.sh` reads. It needs AVX-512 with GFNI, 6 GB and about 25 core-minutes |
| `trial.sh` | Times trial decapsulation |
| `wallet_neon.patch`, `flat_neon.py`, `verifiers_neon.py` | NEON kernels and short tasks, applied to copies of the x86 sources |
| `measured/` | Saved runs on one core of an Arm server, or on eight where the name ends in `-all`. Verifiers keep the fastest of their runs, and trials the median |
| `tables.py`, `sync_bytes.py` | The tables of the page, from `measured/`, and a scanning wallet's download and trial times |

Without an argument, each script but `trial.sh` builds for AArch64, runs the programs there or under QEMU in user mode, and writes the `.out` file of its name. For the provers it compares the digests of the proofs with those that the argument `x86` writes on x86-64. The argument `measure`, and `trial.sh`, repeat the saved runs on an AArch64 machine, without transparent huge pages for the provers and verifiers.

The drivers (`payment/`, `tower_pay.cpp`, `tower-sign/`, `leaf/`, `flat_pay.cpp`) use fixed seeds and test keys, so that runs can be compared. They are not wallets.

It needs Clang, GCC for AArch64, Rust with its AArch64 target, Python 3 and, on other machines, QEMU in user mode.
