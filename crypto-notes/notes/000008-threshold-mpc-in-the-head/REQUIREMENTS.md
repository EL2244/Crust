# Requirements

The checks rely on three other notes, placed beside this one: [note 000006](../000006-faest/README.md) for the MPC crates and the Lean library on which the Rust code and the proofs build, [note 000014](../000014-standards/README.md) for AES, SHAKE and CTR_DRBG in Lean, and [note 000005](../000005-pq-voprf/README.md) for two lists that the tests of the [proofs on the Rust code](lean/ties/README.md) read. `check.sh` also uses the [tools](../../tools/README.md) at the root of the repository. The commands below are for Ubuntu 24.04.

    sudo apt install --no-install-recommends build-essential binutils python3 python3-venv python3-dev git curl ca-certificates elan
    sudo apt install --no-install-recommends latexmk lmodern texlive-latex-recommended texlive-latex-extra
    sudo apt install --no-install-recommends cmake libssl-dev

Python 3.12 through 3.14 is required, as are the packages pinned in [requirements.txt](requirements.txt). If there is a `./venv`, `check.sh` uses it.

    python3 -m venv venv && venv/bin/pip install -r requirements.txt

Rust is pinned to 1.99.0 in [rust-toolchain.toml](rust/rust-toolchain.toml), and rustup fetches that version. The Rust code runs on Linux, on x86-64 processors that support AES-NI, PCLMULQDQ and AVX2. Taint tracking also needs AVX-512.

    curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain 1.99.0 && . ~/.cargo/env

For Lean, elan downloads version 4.34.1 as given in [lean-toolchain](lean/lean-toolchain). The proofs about the Rust code fetch Mathlib and [the library of Aeneas](../../tools/aeneas/README.md). Translating the code again requires [Charon and Aeneas](../000006-faest/lean/ties/README.md#tools).

| Command | What it runs | What it needs |
| --- | --- | --- |
| `./check.sh quick` | operation counts, constants, tables, known answers, tests and stored records | Python |
| `./check.sh one` | Theorem 2(a), from source | Python, Lean |
| `./check.sh full` | all Python programs, [the README's figure](figures/README.md), the C module of the [symbolic models of the signing protocol](code/model/README.md), the paper, the Rust tests, sanitizers, fuzzing, taint tracking, the reference code, the [proofs](lean/README.md#checking-the-proofs), those on the Rust code and the [comparison of Lean with Rust](lean/README.md#comparison-with-the-rust-code) | Python with its headers, cc, Rust with Miri and cargo-fuzz, Lean, TeX Live 2023, `addr2line`, Charon, Aeneas, and the three folders below |
| `./check.sh mutants` | changes of the Python code, the Rust code and the Lean definitions | Python, Rust with `cargo install --locked cargo-mutants@27.1.0`, Lean, Charon, Aeneas |
| `./check.sh timing` | [timing tests](bench/ct/README.md) | Rust, cc, Python with the packages of `tools/ct/requirements.txt` |
| `sh build-pdf.sh` | the build of `paper.pdf` | TeX Live 2023 |

If a stage lacks a program, a feature of the processor or one of these folders, it is skipped and the check ends with `INCOMPLETE`.

- `LEAN435` names the unpacked [release of Lean 4.35.0](lean/README.md#checking-the-proofs), which contains two other kernels.
- `MQOM_TREE` and `SDITH_TREE` name the source trees of the [reference code](vectors/README.md). The checks run its verifiers, compare its known answers and compare the single signer in Rust with it. These steps need cc, make, cmake and OpenSSL with its headers.

Fuzzing needs cargo-fuzz 0.13.2, and Miri a nightly compiler:

    cargo install --locked cargo-fuzz@0.13.2
    rustup toolchain install nightly-2026-11-14 --profile minimal --component miri,rust-src

The [tests for leaks](bench/ct/README.md) use the tools in `tools/ct` at the root of the repository, which document their requirements. Further scripts for the Rust code are explained in [its README](rust/README.md).
