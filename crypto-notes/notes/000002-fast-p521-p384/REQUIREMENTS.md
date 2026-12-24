# Requirements

The subject of [this note](README.md) is fast constant-time P-384 and P-521. The commands below set up the tools for its code, proofs and measurements on Ubuntu 24.04 (gcc 13.3, binutils 2.42, clang 18, Python 3.12), for x86-64 or AArch64 hosts. Few tasks need the full set. [The per-directory lists](#by-directory) give the tools by check, apart from the checks covered under [Rust](#rust) and [Lean](#lean-charon-and-aeneas), and [a separate list](#programs-that-need-an-x86-64-host) names the checks that require an x86-64 host. `make check` in `code/small`, the folder of our [C and Rust implementations](code/small/README.md), requires only libssl-dev and the first line of system packages below. The level `quick` of [check.sh](check.sh) needs the same, and the level `one` needs [Lean and its libraries](#lean-charon-and-aeneas).

## System packages

    sudo apt install --no-install-recommends build-essential python3 python3-venv git curl ca-certificates xz-utils unzip
    sudo apt install --no-install-recommends clang llvm lld libclang-rt-18-dev libssl-dev libgmp-dev valgrind cmake perl qemu-user elan singular pari-gp pari-seadata
    sudo apt install --no-install-recommends gcc-aarch64-linux-gnu libc6-dev-arm64-cross    # on x86-64
    sudo apt install --no-install-recommends gcc-x86-64-linux-gnu libc6-dev-amd64-cross     # on AArch64
    sudo apt install --no-install-recommends gcc-{mips64el-linux-gnuabi64,powerpc64le-linux-gnu,riscv64-linux-gnu,s390x-linux-gnu} libc6-dev-{mips64el,ppc64el,riscv64,s390x}-cross    # for check-targets in code/small

## Valgrind

The taint checks, which follow secrets into branches and addresses, run under a Valgrind with [three gaps closed](code/small/CHECKS.md#valgrind-for-check-taint). A script builds it from the source of version 3.22.0; the system package supplies the headers.

    curl -fsSLo valgrind.tar.bz2 http://archive.ubuntu.com/ubuntu/pool/main/v/valgrind/valgrind_3.22.0.orig.tar.bz2
    echo 'c811db5add2c5f729944caf47c4e7a65dcaabb9461e472b578765dd7bf6d2d4c  valgrind.tar.bz2' | sha256sum -c
    sh code/small/tools/valgrind.sh valgrind.tar.bz2 ~/valgrind && export PATH=~/valgrind/bin:$PATH

## Python

Python packages, in a virtual environment ([requirements.txt](requirements.txt)):

    python3 -m venv ~/venv && . ~/venv/bin/activate && pip install -r requirements.txt

## Rust

The crate of our [Rust implementation](code/small/rust/README.md) builds with any stable compiler, version 1.89 or later. These commands install three toolchains for the checks:

    curl -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain none && . ~/.cargo/env
    for t in 1.100.0 1.89.0 nightly-2026-08-15; do
      rustup toolchain install $t --profile minimal -c llvm-tools -t aarch64-unknown-linux-gnu -t x86_64-unknown-linux-gnu
    done
    rustup component add rust-src miri --toolchain nightly-2026-08-15
    rustup default nightly-2026-08-15

The default is the nightly toolchain (rustc 1.99.0), because the [`make` targets](code/small/CHECKS.md) `check-miri`, `check-miri-long` and `check-rust-targets` in `code/small` depend on unstable options. Any script that requires 1.89.0 or 1.100.0 switches to that version automatically: the proofs read the LLVM IR that 1.89.0 emits, and the baseline Verified Garbage is built with 1.100.0.

[commands.txt](bench/results/commands.txt) records the versions under which 30 `make` targets in `code/small` passed. Two checks of the Rust implementation need additional tools. `check-kani` needs [Kani](https://github.com/model-checking/kani) 0.67.0:

    cargo install --locked kani-verifier@0.67.0 && cargo kani setup

`check-cosim` compares `Fastp`, the crate's translation into Lean, with the compiled crate. It needs [Charon and Aeneas](#lean-charon-and-aeneas), a build of the Lean library of Aeneas (`lake build Fastp` in `proofs/`), and x86-64 Linux with AVX-512. The [cases for AArch64](proofs/tools-aeneas/README.md#running) are written on a core with DIT and the speculation barrier `sb`.

## Go

Install Go 1.27.5:

    curl -fsSL https://go.dev/dl/go1.27.5.linux-$(dpkg --print-architecture).tar.gz | sudo tar xz -C /usr/local
    export PATH=/usr/local/go/bin:$PATH

On first use, Go downloads the modules pinned in each `go.mod` and `go.sum`. This note's [Go implementation](go/README.md) needs `golang.org/x/sys`; the generators in `code/small/gen` and `go/_asm` (which `go test` runs) need [avo](https://github.com/mmcloughlin/avo) 0.6.0 and `golang.org/x/tools`; the proofs of the Go implementation need `golang.org/x/tools` 0.53.0.

## The AArch64 assembly

The AArch64 assembly of the C and Rust implementations is stored in [two parts](code/parts/join.sh). `make` and `check.sh` join them; before `cargo` on AArch64 and before other scripts, run `sh code/parts/join.sh` once.

## Lean, Charon and Aeneas

The proofs need Lean 4.34.1 (elan fetches the version named in [lean-toolchain](proofs/lean-toolchain)), Mathlib at the commit recorded in [lake-manifest.json](proofs/lake-manifest.json), the standards of [note 000014](../000014-standards/REQUIREMENTS.md) and the processor model of [note 000015](../000015-processor-model/REQUIREMENTS.md), which Lake finds in this repository, and the Lean library of [Aeneas](https://github.com/AeneasVerif/aeneas) at the commits given in [library.sh](proofs/tools-aeneas/library.sh):

    (cd proofs && bash tools-aeneas/library.sh && lake exe cache get)

The checks in `proofs/NistP/GoSmall`, the proofs of the Go implementation, need a case-sensitive file system, since a generator there writes a folder such as `elements` next to `Elements` before it renames it.

A complete build is large. The longest module took an hour and a half, and the build's objects fill roughly 1.8 TB. The modules that join many cases map up to 280 GiB of objects and are slow on machines with less than about 450 GiB of memory. The mathematics, the formulas, the Go implementation and single families build on an ordinary machine ([what each check costs](SOUNDNESS.md#running-the-checks)).

Charon and Aeneas, which translate the Rust implementation's crate into Lean, are required to check that translation. Once [Nix](https://nixos.org/download/) is installed, a script builds both from pinned sources and installs the nightly-2026-08-18 toolchain:

    bash proofs/tools-aeneas/tools.sh ~/aeneas && export CHARON=~/aeneas/bin/charon AENEAS=~/aeneas/bin/aeneas

The proofs in [`proofs/sail`](proofs/sail/README.md), which carry results over to two public processor models written in Sail, build on [the proofs of note 000015](../000015-processor-model/lean/sail/README.md#checking). In their first stage, those proofs fetch Sail, lean-sail, sail-arm and sail-x86 at pinned commits and build Sail, with Nix if it is installed and with dune otherwise.

The stage `replay` of `NistP/Small/check.sh`, for the proofs of the C and Rust implementations, and of `NistP/GoSmall/check.sh`, both in `proofs/`, needs three [other kernels that check Lean proofs](proofs/tools-machine/second/README.md). The command `python3 tools-machine/second.py build` in `proofs/` builds two of them, lean4lean and nanoda, with Lake and cargo. The third, con-leche, is also needed by `tools-machine/verify.sh third` and comes with a later release of Lean. The variable `RELEASE` names the directory of that release:

    elan toolchain install leanprover/lean4:v4.36.0-rc1 && export RELEASE=$(lean +leanprover/lean4:v4.36.0-rc1 --print-prefix)

## By directory

Below, *the cross compiler* is gcc for the other of x86-64 and AArch64, and *both targets* are these two architectures.

[code/small](code/small/):

- libssl-dev for `make check`, `check-combs`, `check-methods`, `check-sanitize` and `fuzz`; libcrypto.so.3 for `check-rust` and `check-rust-long`;
- ptrace for `check-mutants` and for the single-stepping tests, which belong to `make check` on Linux and to `check-rust`;
- Rust with both targets; Go for `check-plain` and the searches for instruction orders in `tools/order` and `tools/order64`, and Go plus perl for `check-gen`;
- [the patched Valgrind](#valgrind) for `check-taint`, `check-rust-taint`, `check-methods` (with Rust) and `check-trapv` (with gcc);
- clang 18, llvm and libclang-rt for `check-coverage` and fuzzing; clang for `check-stacks`; clang, llvm and Rust for `check-macho`;
- the cross compiler and qemu-user for `check-cpus`, `check-arm`, `check-bti`, `check-rust-bti` and `check-plain`; the cross compiler and clang for `check-bytes`; qemu-user for `check-rust-cpus`;
- clang, qemu-user and all the cross compilers above for `check-targets`; rust-src for `check-rust-targets`;
- a core with AVX-512 IFMA or SVE2 for `check-rust-cover`; a core with AVX-512 IFMA or a Neoverse V2 for `check-coverage`; on x86-64, a core with AVX-512 IFMA for `check-plain`;
- for `check-all`, everything that its checks need, including the patched Valgrind, the tools for other targets and these cores.

[examples/schnorr](examples/schnorr/): Python and ptrace; [the patched Valgrind](#valgrind) for `make taint`.

[go](go/):

- Go; llvm for testing the instruction encodings; ptrace for the tests that single-step; a core with AVX-512 IFMA for the [tests](go/README.md#tests) TestOtherCores and TestPaces;
- gcc, qemu-user and Go 1.26.0 (fetched by `go`) for `testdata/modes.sh`.

[proofs](proofs/):

- Lean, Mathlib and the Lean library of Aeneas;
- for `tools-machine/verify.sh`, these plus clang 18, llvm 18, the cross compiler, qemu-user, Rust 1.89.0, Go 1.27.5, Charon and Aeneas; Lean 4.36.0-rc1 for con-leche (above);
- Nix for `NistP/Small/Rust/test/differ.sh`, which obtains LLVM 23.1.0 from a pinned package set; Rust nightly-2026-02-27 with llvm-tools to repeat the stored run of `compare.sh` in the same directory;
- Go, gcc, ptrace and z3-solver for `tools-linked`; gcc, clang and Rust for `tools-machine/fuzz`; numpy, g++ with OpenMP and GMP for `tools-divstep`; PARI/GP 2.15 with seadata for `scripts/primecert.gp`;
- Go 1.27.5, gcc and binutils for both architectures and 64 GB of memory for `sail`; the source and build inputs of the nixpkgs package cerberus for `NistP/Edge/test/cerberus.sh`.

[formulas](formulas/): the Lean of `proofs` for `tools/compare_lean.py`, which `tools/verify.sh` runs, and for `tools/test_compare.py`; Singular 4.3.2 for new proofs; ortools and g++ for `search`.

[writeup/programs](writeup/programs/) and [writeup/arguments](writeup/arguments/):

- sympy, numpy, scipy, ortools, gcc, g++, GMP and Singular;
- clang and gcc for `arguments/wide-builds` and `arguments/builds` (plus libclang-rt); clang, gcc for both targets, qemu-user on x86-64, and the nightly Rust toolchain for `arguments/compiled-carries`;
- gcc 11 through 15 and clang 16 through 22 for the stored run of `arguments/builds` (gcc 13 and clang 18 for [clearing.txt](writeup/arguments/builds/out/clearing.txt)).

[bench](bench/):

- cmake, perl, Rust and Go for the baselines ([versions](bench/VERSIONS.md)); clang for `make small-clang`; AWS-LC as built for the baselines, gcc, clang and Rust for `differential`; perl and gcc, plus clang on x86-64, for `tuning/build.sh`; numpy and scipy;
- in `ablations`: gcc and binutils; clang for `methods`, `tables` and `verification`; Go for `divsteps`, `orders` and `shapes`; ptrace for `double-base`;
- in `ct`: the repository's [shared tools](../../tools/ct/README.md), gcc, clang, Rust, Go and perl; ptrace for `steptaint` and `scan`, and the crate [iced-x86](https://github.com/icedland/iced), which `steptaint` uses as its decoder; the kernel module msr for `host.sh`;
- [the patched Valgrind](#valgrind) for `ct/taint.sh` and `ct/steptaint/valgrind.sh`, and also an unpatched build of the same source for `ct/valgrinds.sh`; clang 14 through 20 (on AArch64, 15 through 20) and gcc 9 through 14 for the stored runs of `ct/taint.sh` and `ct/steptaint/compilers.sh` (clang 16 through 20 and gcc 11 through 14 for `barrier.sh`);
- perf_event_open for `clock/counted`, `ablations/vector/heat.py`, `ct/count` and `ct/go/walks`; a Mac with Apple silicon for `mac` and the `make` targets `marked` and `marked-go` in `ct`; an AArch64 host for `tuning/arm`.

[figures](figures/): covered [below](#figures). [map](map/) and [vectors](vectors/): Python only.

## Programs that need an x86-64 host

These programs assemble or run x86-64 code:

- in `code/small`: `check-rust-cpus`;
- in `proofs`, with AVX-512 IFMA: the stage `match` of `tools-machine/verify.sh`, the stage `read` of `NistP/Small/check.sh`, and the stages `go` and `refused` of `NistP/GoSmall/check.sh`;
- also in `proofs`: the stage `refused` of `NistP/Small/check.sh`, `NistP/GoSmall/Asm/check.sh`, the controls (runs on injected faults) that `tools-machine/controls.sh` marks for x86-64, `NistP/Small/Rust/test/differ.sh`, `tools-machine/fuzz` and `NistP/Edge/Isa/test/needs.sh`;
- in `bench`: `clock`, `tuning/ports.py`, `uarch/run.sh` and `uarch/lint_small.sh`;
- in `bench/ablations`: `programs`, `layouts`, `scalar`, `vector`, `tables` (with AVX-512), and `divsteps`, `routines`, `search` and `shapes` (with AVX-512 IFMA);
- in `bench/ct`: `steptaint/run.sh` and the `small.sh` next to it (both with AVX-512 IFMA), `steptaint/compilers.sh` (with AVX-512), `steptaint/barrier.sh`, `count`, `go/walks`, `aim` and `many.sh`;
- in `figures/src/experiments`: `decode` and `waterfall`;
- in `writeup/arguments`: `builds`, `wide-builds` and `executed-counts` (with AVX-512 IFMA).

## Figures

The [scripts for the figures](figures/README.md) need the [Python packages](#python), a browser and two fonts:

    playwright install --with-deps --only-shell chromium
    mkdir -p ~/.fonts && cd ~/.fonts
    curl -fsSLO https://github.com/rsms/inter/releases/download/v4.1/Inter-4.1.zip && unzip -jo Inter-4.1.zip Inter.ttc
    curl -fsSLO https://github.com/adobe-fonts/source-serif/archive/refs/tags/4.005R.zip && unzip -jo 4.005R.zip '*/TTF/*.ttf'

The PNG files were rendered by Chromium 159.0.8154.58 with Inter 4.1 and Source Serif 4.005. Playwright fetches 159.0.8154.6, and setting `CHROME` selects a different browser in its place. The bytes can change under another version of the browser or the fonts.
