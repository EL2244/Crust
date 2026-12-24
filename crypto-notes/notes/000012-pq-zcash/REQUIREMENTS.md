# Requirements

The Lean proofs need Python 3.11 or later, Bash 4.4, Git and elan. The programs are written for x86-64 Linux, and the saved outputs were checked with the versions below. The commands target Ubuntu 24.04.

    sudo apt install build-essential clang lld llvm libomp-dev libssl-dev libgmp-dev pkg-config xxd time nodejs pari-gp \
        g++-aarch64-linux-gnu qemu-user valgrind cmake libclang-rt-18-dev python3-venv git curl elan

- **Lean** 4.34.1 and a commit of Mathlib, for the proofs and for the programs that compare a prototype with compiled definitions. [elan](https://github.com/leanprover/elan) fetches the version in [`lean-toolchain`](lean/lean-toolchain); [`lake-manifest.json`](lean/lake-manifest.json) pins Mathlib. For the programs, run `lake exe cache get` in `lean`. Because some scripts call `lean` from a work folder, also run `elan default $(cat lean-toolchain)` there.
- **Python** 3.12 or 3.13 for the programs, with the packages of [`requirements.txt`](code/requirements.txt). In `code`: `python3 -m venv outside/venv; . outside/venv/bin/activate; pip install -r requirements.txt`. Most scripts need only the standard library, numpy, scipy or mpmath.
- **C and C++.** GCC 13 and Clang 18, with OpenMP, GMP and OpenSSL. Programs that call ML-KEM or SLH-DSA need OpenSSL 3.5 or later. If the system's is older, `bash outside.sh openssl` in `code` builds it; `. outside/env` selects it. Many programs need the AVX-512, GFNI, VAES and VPCLMULQDQ instructions. The assembler of Clang 18 and 19 encodes a GFNI instruction with a broadcast memory operand wrongly (LLVM 20 has it right), so the Clang builds of GFNI code pass `-fno-integrated-as`.
- **Rust** 1.99.1, per [`rust-toolchain.toml`](code/rust-toolchain.toml), which [rustup](https://rustup.rs) installs, with the AArch64 target, at the first `cargo` call in `code`. Each workspace has a `Cargo.lock`. Where a prototype does not bring its own, it takes hashes, ciphers and standard schemes from the crates `blake3`, `blake2b_simd`, `tiny-keccak`, `sha3`, `shake`, `sha2`, `aes`, `ml-kem`, `ml-dsa`, `fips204` and `fips205`, and its timings include theirs. The head of a record in `results/` names the machine's default Rust; the programs are built with the pinned one.
- **The BLAKE3 C sources,** for the AES signatures and the many-key KEM. They are the folder `c/` of the `blake3` crate, version 1.8.7. The variable `BLAKE3` names that folder. In `code`: `(cd shared/blake3-proof; cargo fetch); export BLAKE3=$(echo ~/.cargo/registry/src/*/blake3-1.8.7/c)`.
- **Sanitizers, Miri and fuzzing** need `libclang-rt-18-dev` and, for Miri, `rustup toolchain install nightly-2026-11-14 --profile minimal -c miri -c rust-src`.
- **Firmware.** The Cortex-M4 programs need Clang, LLD and the LLVM binary tools.
- **Other notes.** The proofs import the Lean files of [note 000014](../000014-standards/lean/). Three folders use the code of [note 000001](../000001-threshold-ml-dsa/code/) or [note 000003](../000003-fast-mlkem-mldsa/code/), and one the test vectors of note 000003, in place in this repository.
- **The [lattice estimator](https://github.com/malb/lattice-estimator),** at commit `53da5982597709ba0fdf94ea37a84d822310fd84` and under SageMath (the stored runs used `passagemath-standard` 10.8.13 from PyPI), only for [the script](code/shared/lattice_prices_estimator.py) that repeats the stored lattice prices. It is not run by any check.
- **Single folders** use Node.js, CMake, PARI/GP, Valgrind, an AArch64 cross compiler or QEMU in user mode.
- **The leak tests** use the tools in [tools/ct](../../tools/ct/README.md), which says how to build them, and its Valgrind on the path. An unmodified Valgrind loses track of some secrets; [the tool's page](../../tools/ct/valgrind/README.md#the-build) describes what this build changes and which gaps remain. For the wallet prover's test, `bash outside.sh valgrind` builds the variant that runs any program, with [the same script](../../tools/ct/valgrind/build.sh), and `. outside/env` selects the result.

| Command | What it runs | What it needs |
| --- | --- | --- |
| `./check.sh quick` | links, some Python programs behind the figures of the README, stored records | Python with its packages, Git |
| `./check.sh one` | the proofs of the polynomial-multiplier test, or of the folders in `FOLDERS` | Lean |
| `./check.sh full` | the sanitizers, Miri, fuzzing and `quick`; then all the proofs, also in the kernels nanoda and con-leche, and the test programs written in Lean | everything above, and in `LEAN435` an unpacked [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0) |
| `./check.sh mutants` | changed Lean definitions and statements, the runs of [`mutants.md`](code/mutants.md) and the sets of [`mutants.toml`](mutants.toml) | everything above |
| `./check.sh timing` | [the leak tests](bench/ct/README.md) on this processor | C and C++, Rust, `BLAKE3`, Python, the tools in tools/ct |
| `python3 code/check.py [full] [FOLDER..]` | the programs of [`runs.tsv`](code/runs.tsv) | everything above, by folder |

[SOUNDNESS.md](SOUNDNESS.md#running-the-checks) gives time and memory.
