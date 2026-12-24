# Requirements

The example needs a C toolchain for linking, and rustup, which installs the compiler named in [rust-toolchain.toml](rust-toolchain.toml). The checks also need the folder [tools](../../tools) and [note 000014](../000014-standards) where the repository keeps them. The commands below are for Debian 13, whose Python packages have the versions of the first four entries in [requirements.txt](requirements.txt).

    sudo apt install --no-install-recommends build-essential ca-certificates curl git rustup python3 python3-mpmath python3-numpy python3-scipy python3-sympy

The levels one and full of [check.sh](check.sh) need the further packages of the [Dockerfile](Dockerfile), Nix among them. `tools/setup.sh` fetches Lean 4.34.1, Mathlib and the release of Lean 4.35.0, which carries most of the other Lean kernels that replay the proofs, and builds Aeneas and its front end Charon, all from [pinned sources](tools/pins.toml). Valgrind, QEMU, cross compilers, browsers and the TypeScript compiler come from a pinned nixpkgs. Lake confines the other kernels with bubblewrap, or tools/jail does where that cannot run. The Dockerfile prepares a machine and runs the level full. From the root of the repository:

    docker build -t sylvanite -f notes/000005-pq-voprf/Dockerfile . && docker run --rm sylvanite

| Command | What it needs |
| --- | --- |
| `./check.sh quick` | Linux 5.19 or later, git, Rust, Python 3.11 or later, and notes 000001, 000002, 000009, 000012 and 000014, which the pages link to |
| `./check.sh one` | x86-64, the packages of the Dockerfile, about 20 GB of memory |
| `./check.sh full` | the same with AVX-512, cargo-fuzz 0.13.2, and nightly-2026-11-14 with `miri` and `rust-src`; memory and disk on the order of 100 GB; roughly a day and a half, or some hours if the stages are split across several machines |
| `./check.sh mutants` | the same, with cargo-mutants 27.1.0; for the mutants of code/ct also an aarch64 machine with DIT and SB |
| `./check.sh timing` | Rust, a C compiler, Python and five free cores |
| [writeup/build.sh](writeup/build.sh) | Python, latexmk, pdfinfo and the TeX packages that the script names |
| [params/evidence](params/evidence/README.md) | for some scripts Sage, the lattice estimator, fpylll, gmpy2 or cypari2, as its table says |
| [figures/draw.py](figures/README.md) | playwright, Pillow, Chromium and two fonts |
