# Requirements

The commands assume Debian or Ubuntu on an x86-64 processor with AES-NI, PCLMULQDQ and AVX2. The proofs also build on arm64 Linux; the scripts that compute bounds run on any processor.

    sudo apt install --no-install-recommends build-essential libssl-dev pari-gp python3 python3-venv git curl ca-certificates elan
    sudo apt install --no-install-recommends latexmk lmodern texlive-latex-extra texlive-plain-generic    # to rebuild the papers
    sudo apt install --no-install-recommends meson ninja-build strace valgrind libc6-dbg unzip zstd      # see the table

Python 3.11 to 3.13, with the packages of [requirements.txt](requirements.txt):

    python3 -m venv venv && . venv/bin/activate && python3 -m pip install -r requirements.txt

Rust 1.89 or newer. Under rustup, [rust-toolchain.toml](potluck/rust/rust-toolchain.toml) selects 1.99.0:

    curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain none && . ~/.cargo/env
    rustup toolchain install 1.99.0 --profile minimal --component rust-src

Lean 4.34.1, which elan fetches as named in [lean-toolchain](lean/lean-toolchain). Beyond core Lean, the proofs use only the Lean package of [note 000014](../000014-standards/README.md), by its relative path, except those in `lean/ties`.

The table lists what each part needs; the [README](README.md#contents) describes the folders.

| Part | Needs |
| --- | --- |
| [check.sh](check.sh) | bash and [tools](../../tools/README.md) at the root of the repository; for the level `full` also cargo-fuzz 0.13.2, the toolchain `nightly-2026-11-14` with `miri` and `rust-src`, and the folders that the variables `LEAN435` and `FAEST_REF` name (rows below) |
| [lean](lean/README.md#checking-the-proofs) | elan, bash, Python 3.11 and note 000014 beside this one; 17 GB of memory at `JOBS=10` |
| the stage `kernels`, the check in two other proof kernels | `LEAN435`, the unpacked release of [Lean 4.35.0](lean/README.md#checking-the-proofs); 16 GB of memory |
| [lean/ties](lean/ties/README.md#checks), the proofs about the Rust signer and verifier | elan, bash, `git`, `curl`, Rust and Mathlib's cache; Charon and Aeneas, which a script in note 000005 builds, for two of its stages |
| [lean/Test/Potluck/run.sh, lean/Test/Replay/run.sh](lean/TESTS.md) | elan, bash and Python; for some parts, the needs of `faest-v3-security/python` and `potluck/rust` |
| [faest-v3-security/python](faest-v3-security/python/README.md) | `numpy`, `mpmath` and `cryptography`; gcc and g++ (tested with 13.3) with the headers of OpenSSL 3.0; PARI/GP (tested with 2.15) for `constraints/check_bits_needed.py` |
| [potluck/rust](potluck/rust/README.md#building-and-running) | Rust, `cc`, glibc and Python |
| its `scripts/taint.sh` | Rust 1.99.0 with `rust-src`, `addr2line`, `pkill`, Valgrind 3.22 and the ports 17500 to 17549 |
| its mutants | cargo-mutants 27.1.0, `ps` and a processor with AVX-512 |
| its `fuzz/` and `tools/miri.py` ([install lines](potluck/rust/docs/testing.md#fuzzing-and-miri)) | the crates of `fuzz/Cargo.lock`; cargo-fuzz 0.13.2 and `c++` for `fuzz/`; nightly-2026-11-14 with `miri` and `rust-src` for `tools/miri.py` |
| its other tools | `unzip` for the sources of `vectors/convert.py`, `strace` for `tools/lifecycle.py --crashes`, OpenSSL 3.5 or newer for `tools/mlkem_vectors.py`, `cryptography` for `gcm_vectors.py` |
| [bench/ct](bench/ct/README.md#running) | Rust 1.99.0, `make`, `cc`, binutils and the needs of [tools/ct](../../tools/ct/README.md) |
| [potluck/scripts](potluck/README.md#building-and-checking) | Python; `cryptography` halves the time of `attacks.py` |
| [schnorr-tricks/python](schnorr-tricks/python/README.md) | Python and gcc or clang |
| comparisons with the [reference code](faest-v3-security/python/README.md#the-reference-code) | `FAEST_REF`, a build of faest-ref at the tag `v3.0.3`, meson 1.1 or newer and ninja |
| [build-pdfs.sh](build-pdfs.sh) | latexmk and TeX Live (tested with 2023) |
| [figures](figures/README.md) | `playwright`, `pillow`, `numpy`, `mpmath`, Chromium and two fonts |
