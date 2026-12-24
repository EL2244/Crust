# Requirements

The commands below assume Ubuntu 24.04 (gcc 13, binutils 2.42, clang 18, Python 3.12, QEMU 8.2.2) on x86-64 or AArch64, and the tests were run with these two compilers (clang 22 for macOS). In `code/`, `make` needs only `build-essential`, plus Python for `make check` on x86-64. The scripts run on Python 3.11 or later with its standard library; the timing tests also need the packages that [tools/ct](../../tools/ct/requirements.txt) pins. `check.sh` needs Bash and the folder [tools](../../tools) of this repository.

    sudo apt install --no-install-recommends build-essential python3 git curl ca-certificates
    sudo apt install --no-install-recommends clang lld llvm zstd rustup elan libgmp-dev zlib1g-dev
    sudo apt install --no-install-recommends gcc-aarch64-linux-gnu libc6-dev-arm64-cross qemu-user    # on x86-64
    sudo apt install --no-install-recommends gcc-x86-64-linux-gnu libc6-dev-amd64-cross    # on AArch64
    sudo apt install --no-install-recommends libclang-rt-18-dev cmake ninja-build    # fuzzing
    rustup default 1.100.0
    rustup toolchain install nightly-2026-11-14 --profile minimal -c miri -c rust-src

The crate in `code/` builds with Rust from 1.82 onward.

[lean-toolchain](lean/lean-toolchain) specifies Lean 4.34.1, which elan fetches. [build.sh](lean/tools/build.sh) fetches Mathlib at commit d13f23b7, as recorded in [lake-manifest.json](lean/lake-manifest.json). The proof checkers con-leche and nanoda, both independent of Lean's kernel, ship with [Lean 4.35.0](../../tools/lean/README.md#other-kernels).

    r=lean-4.35.0-linux    # lean-4.35.0-linux_aarch64 on AArch64
    curl -fsSL https://github.com/leanprover/lean4/releases/download/v4.35.0/$r.tar.zst | tar x --zstd
    export LEAN435=$PWD/$r

## By level of check.sh

Stages whose tools are missing are skipped, and the run then ends with `INCOMPLETE`.

- `quick`: the tools for `make check` and Rust.
- `one`: those for lean/.
- `full`: what the table below lists for code/, lean/, lean/models and bench/taint, with the source of AWS-LC in `AWSLC`.
- `mutants`: also `cargo install --locked cargo-mutants@27.1.0`, Miri, and processors with AVX-512 VBMI2 and with SHA-3, DIT and SB.
- `timing`: what the table lists for bench/ct.

## By directory

| directory | needs |
|---|---|
| [code](code/README.md#tests) | gcc or clang, and on x86-64 awk and, for `check`, Python and GNU objdump; Python for `gen`, `check-gen`, `check-plain` and the scripts in `tools`; clang for `check-formats` and `check-selects`; both compilers for `check-options` and `check-lto`; Rust for the crate and `check-rust`, with clang for `check-rust-sanitize`; Miri and Python for `check-miri`; clang with its run-time libraries, CMake and the source of AWS-LC (`bench/compare/compare.py fetch awslc`) for `tests/fuzz/run.sh`; all of these, lld, llvm and Ninja for `tests/record.sh` |
| [lean](SOUNDNESS.md#running-the-checks) | Lean, Mathlib, Python and the folders of notes [000014](../000014-standards) and [000015](../000015-processor-model) beside this one for `check.sh one` (the proof of one routine); for `full` (all proofs and tests) also gcc and binutils 2.42 for both architectures, clang and what `lean/models` needs; `LEAN435` for con-leche and nanoda |
| [lean/models](lean/models/README.md#running-the-tests) | Lean, Python, gcc with binutils 2.42 or later, clang, lld and llvm; the cross compiler and QEMU for running `a64.sh` on x86-64 |
| [lean/tests/cerberus.py](lean/models/README.md#cerberus) | Lean, Mathlib, Python, gcc, clang, git and the packages [below](#cerberus); processors that run the assembly targets |
| [bench/ct](bench/ct/README.md) | gcc or clang, Python and [tools/ct](../../tools/ct/README.md) with what its page names; both compilers for `placed.sh` and `reloads.py` |
| [bench/taint](bench/taint/README.md) | gcc, clang, Python and the tools of [tools/ct](../../tools/ct/README.md) with what their pages name |
| [bench/ideas](bench/ideas/README.md) | Python and a C compiler |
| [bench/compare](bench/compare/README.md) | [below](#comparison-with-other-libraries) |
| [bench/dmp](bench/dmp/README.md), `bench/compare/macos.sh` | macOS on Apple silicon with its command line tools |
| [bench/results](bench/README.md), [figures](figures/), [vectors](vectors/README.md) | Python alone |

## Cerberus

[cerberus.sh](lean/tests/cerberus.sh) fetches Cerberus and Lem at pinned commits and builds them with the OCaml 4.14 of Ubuntu 24.04 in five minutes. Running all sets of [cerberus.py](lean/tests/cerberus.py) needs roughly 75 core-hours; a single call may need up to two hours and 10 GB.

    sudo apt install --no-install-recommends ocaml ocaml-dune ocaml-findlib ocamlbuild menhir libmenhir-ocaml-dev \
      lib{sha,pprint,ppx-sexp-conv,sexplib,cmdliner,yojson,ppx-deriving,zarith,result,num}-ocaml-dev

## Comparison with other libraries

The script requires Python, gcc, and clang with lld and llvm. The libraries depend on Rust through rustup, Go 1.27.5, [Zig 0.16.0](https://ziglang.org/download/) on the path and the packages below; hacl-pulse needs F\* at the commit recorded in its [lib.json](bench/compare/plugs/haclpulse/lib.json), in `FSTAR_ROOT`.

    sudo apt install --no-install-recommends cmake ninja-build gyp autoconf automake libtool perl unzip python3-jinja2 python3-jsonschema
    curl -fsSL https://go.dev/dl/go1.27.5.linux-$(dpkg --print-architecture).tar.gz | sudo tar xz -C /usr/local
    export PATH=/usr/local/go/bin:$PATH

For the published timings, the other libraries were built with GCC 14 and 15, Clang 22, Rust 1.99, Go 1.27, and Zig 0.16, while our library was built with GCC 13. `./compare.py help` lists the variables for choosing the C compilers.
