# Requirements

The scripts run on 64-bit Linux with bash and the GNU tools. The commands below target Ubuntu 24.04 (gcc 13, LLVM 18, Python 3.12) and are to be run from this folder. The runs and tests in the folder machine use Python 3.13, installed from the deadsnakes archive, and the virtual environment below, made with it, serves the other folders too.

    sudo apt install --no-install-recommends build-essential cmake git curl ca-certificates patch rsync python3 python3-venv elan
    sudo apt install --no-install-recommends clang libclang-rt-18-dev llvm valgrind libc6-dbg    # timing checks, machine
    sudo apt install --no-install-recommends binutils-x86-64-linux-gnu binutils-aarch64-linux-gnu    # machine
    sudo apt install --no-install-recommends software-properties-common && sudo add-apt-repository ppa:deadsnakes/ppa
    sudo apt install --no-install-recommends python3.13 python3.13-venv

Rust 1.99.1 comes through [rustup](https://rustup.rs), which fetches the version that [the toolchain file](code/rust-toolchain.toml) names when cargo first runs. Crates are pinned in the files Cargo.lock.

    curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain none && . ~/.cargo/env

Python packages, in a virtual environment. The list for [code](code/calc/requirements.txt) and the list for [machine](machine/requirements.txt) agree on the packages that they share.

    python3.13 -m venv ~/venv && . ~/venv/bin/activate
    pip install -r code/calc/requirements.txt -r machine/requirements.txt

Go 1.27, for one [second program](terms.md#second-program) (an independent implementation exercised against a crate's test vectors):

```sh
curl -fsSL https://go.dev/dl/go1.27.5.linux-$(dpkg --print-architecture).tar.gz | sudo tar xz -C /usr/local
export PATH=/usr/local/go/bin:$PATH
```

Lean 4.34.1 comes through elan, as [lean-toolchain](lean/lean-toolchain) names it, and Mathlib at the commit in [lake-manifest.json](lean/lake-manifest.json). The folders of [note 000014](../000014-standards/README.md) and of [the shared tools](../../tools/README.md) must sit next to this note, where the repository keeps them. The stage `kernels` expects, in `LEAN435`, the unpacked [release of Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), which ships con-leche, nanoda and the source of the exporter. The scripts that [prove premises on files](lean/BOUNDS.md#premises-that-a-program-tests) read the same release from `RELEASE`, which check.sh does not set. The audit of the largest folders maps more files than Linux allows by default and runs faster after `sysctl vm.max_map_count=262144`.

    (cd lean && lake exe cache get) && bash ../../tools/aeneas/get.sh

## By folder

| Folder | Needs |
|-|-|
| [code](code/README.md#how-do-i-run-it), [commonware](commonware/README.md) | Rust, a C compiler, CMake, Python 3.11 to 3.13; for commonware, [note 000002](../000002-fast-p521-p384/code/small/rust/README.md#building) beside this note and, on AArch64, one run of `sh ../000002-fast-p521-p384/code/parts/join.sh`, which `check.sh`, `code/ct.sh`, `code/bench.sh` and `code/check.sh` on crates make; for all targets, about 50 GB of disk in code and 90 GB in commonware, and up to 18 GB of memory for one link |
| `code/check.sh calc`, `reference` | the Python packages; Go 1.27 for the second program of two forms of Moulin (majority and helped); outside the check, SageMath with the lattice estimator to [estimate the cost of lattice instances anew](code/calc/margins/README.md); a Python built against OpenSSL 3 for that of unaided Moulin |
| `code/ct.sh` | x86-64 or AArch64, objdump, Valgrind; [a patched Valgrind 3.27.1](code/common/ct/README.md#running-the-check) also sees divisions and floating point, and is needed on AArch64 |
| `code/vectors.sh` | [the published vectors](code/common/mldsa/vectors/README.md#the-full-set) of ACVP, Wycheproof and the crate sha3, in folders that `check.sh full` takes from `ACVP`, `WYCHEPROOF` and `SHA3` |
| `code/fuzz/run.sh` | a C++ compiler, patch, cargo-fuzz 0.13.2 (`cargo install --locked cargo-fuzz@0.13.2`) |
| `check.sh mutants` | cargo-mutants 27.1.0 (`cargo install --locked cargo-mutants@27.1.0`), through [tools/mutate](../../tools/mutate/README.md) |
| `code/calc/variants/joint_engines.py --solve` and `joint_engines_search.py` | g++ with libquadmath |
| `code/tools/sanitize.py` | rsync, patch, LLVM's symbolizer; Rust nightly-2026-11-14 with miri and rust-src for [ThreadSanitizer and Miri](code/tools/README.md#sanitizers-and-miri) |
| `code/translate.sh` | Charon and Aeneas at [fixed commits](code/tools/README.md), built with OCaml 5.5.0 |
| `code/tools/machine-code.py`; under `code/experiments`, `unit-times/run.sh`, `nibble-sums/run.sh` and `attacks-general/compiled.py`; under `code/prototypes`, `serac-sets/run.sh`, `timed-changes/run.py` and `graupel-acyclic/runs.py`; `code/yardsticks/runs/native.sh`; four scripts that [`code/check.sh calc`](code/calc/README.md#layout-and-requirements) reports as not run elsewhere | x86-64 |
| `commonware/handshake/model/check.sh` | tamarin-prover 1.12 with Maude 3.5.1 |
| `commonware/handshake/vectors/Bouncy.java`, outside the check | Java 21 and the jar bcprov-jdk18on of Bouncy Castle 1.85.2 |
| [lean](lean/README.md#how-is-it-built-and-checked) | Lean, Mathlib, git, Python 3.11 or newer; Aeneas's library for the [ties](terms.md#tie); make, cargo, patch, rsync or the Python packages for some scripts; Linux 6.12 on x86-64 for `--sandbox`; up to 21 GB for a process, with mapped files, 50 GB for the scans or the stage `kernels` over all folders at once, and 2.3 to 3 GB for each job of the scripts that test Moraine's lists in the kernel; for `check.sh full`, about 480 core-hours and 525 more for the scripts of `--vectors` |
| [bench/ct](bench/ct/README.md) | Rust, a C compiler, make, the Python packages; for taint tracking, what [the shared tools](../../tools/ct/README.md) name |
| [figures](figures/README.md), [map](map/README.md) | Node 22.12 or newer, the packages of package-lock.json, the font Inter (`fonts-inter`) |
| [machine](machine/README.md#requirements) | Lean (with Mathlib for the folder bridge alone), the Lean sources of notes 000007, 000010, 000014 and 000015 beside this note, Python 3.13 with the packages, gcc 13, binutils for both processors, LLVM 18, make, flock, Rust; up to 8 GB for a process and 4.5 GB of disk for a program |
