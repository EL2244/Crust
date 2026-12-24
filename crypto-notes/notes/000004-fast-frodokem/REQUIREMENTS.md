# Requirements

Package names follow Ubuntu 24.04 on x86-64. The Rust and Lean releases are set by [rust-toolchain.toml](rust-toolchain.toml) and [lean-toolchain](lean/lean-toolchain). The library and the tools written in Rust each have a lock file. The library depends on `zeroize` alone; its tests and fuzz targets compare with RustCrypto's `aes`, `sha2` and `sha3`. The leftmost column of the table lists levels and stages of [check.sh](check.sh).

| For | Tool | Source |
|---|---|---|
| the library in [code/](code/), `quick` | Rust 1.99.0; Python 3.11 or later; Git; gcc 13, binutils 2.42, LLVM 18 | [rustup](https://rustup.rs/); `python3 git gcc libc6-dev binutils llvm` |
| `one`, build, audit, basis, lock, replay, controls | Lean 4.34.1, with notes 000014 and 000015 beside this one; rsync and pkill | [elan](https://github.com/leanprover/elan); `rsync procps` |
| build/rust and the stages after it | Mathlib and Aeneas's Lean library, which the stage fetches; for vectors/translation and mutants/translation, note 000002 beside this one | `git curl` |
| generated/translation, mutants/translation | Charon b104e24 and Aeneas 86158eb with our edits, in `CHARON` and `AENEAS` | [tools.sh](lean-rust/tools/tools.sh), with rustup and [Nix](https://nixos.org/) |
| kernels, kernels/rust | Lean 4.35.0, in `LEAN435` | [release](https://github.com/leanprover/lean4/releases/tag/v4.35.0), unpacked |
| vectors/botan | `frodokem_kat.vec`, in `FRODO_BOTAN_KAT` | [Botan 3.13.0](https://github.com/randombit/botan/blob/3.13.0/src/tests/data/pubkey/frodokem_kat.vec) |
| generated/vectors | the sources of Botan 3.13.0, with its library built in place, and of liboqs 0.15.0, in `BOTAN_SOURCE` and `LIBOQS_SOURCE` | [code/tests/vectors](code/tests/vectors/README.md) |
| vectors/specification | optionally `cryptography`, for AES | `python3-cryptography` |
| build/verus, controls/verus, controls/contracts | Verus 0.2026.11.02.8bf68ee with Z3 4.16.0, in `VERUS_BIN`; Rust 1.99.1 | [release](https://github.com/verus-lang/verus/releases/tag/release%2F0.2026.11.02.8bf68ee), unpacked; `rustup toolchain install 1.99.1 -t aarch64-unknown-linux-gnu`; `c++filt` of binutils |
| tests/targets, tests/guards | the source of Rust's library; make | `rustup component add rust-src`; `make` |
| build/kani | Kani 0.67.0, on the path or in `KANI` | `cargo install --locked kani-verifier@0.67.0 && cargo kani setup` |
| tests/aarch64, taint/compiled | QEMU 11.1.1 and Valgrind 3.27.1, in `EMULATORS`; a cross compiler; for taint/compiled, make and a processor with AVX-512, VNNI and VAES | below |
| `mutants` | cargo-mutants 27.1.0; QEMU and the cross compiler; a processor with AVX-512, VNNI and VAES | `cargo +stable install --locked cargo-mutants@27.1.0` |
| [mutants.py](tools/mutants.py) | the tools of the check that it runs | `rsync procps` |
| sanitize, fuzz, controls/fuzz, [fuzz/](fuzz/README.md) | Rust nightly-2026-11-14 with Miri; cargo-fuzz 0.13.2; the source of liboqs 0.16.0 or 0.15.0, in `LIBOQS_SOURCE`; CMake, g++ and gdb | `rustup toolchain install nightly-2026-11-14 -c miri -c rust-src`; `cargo install --locked cargo-fuzz@0.13.2`; `cmake make g++ gdb` |
| [bench](bench/README.md) | clang 18, CMake, OpenSSL 3.0, autotools | `clang cmake make libssl-dev autoconf automake libtool` |
| `timing`, [bench/ct](bench/ct/README.md) | NumPy and SciPy | [requirements.txt](../../tools/ct/requirements.txt) |
| [figures](figures/README.md) | Matplotlib 3.10.9, Pillow 13.0.0, Inter 4.0 | [requirements.txt](figures/requirements.txt); `python3-venv fonts-inter` |

On an aarch64 host, `cargo test --locked --release` in `code/` runs the tests natively, and `ONLY='^(build|audit)$' ./check.sh full` checks the proofs and their axioms.

## QEMU and Valgrind

The branch and address check requires QEMU for aarch64, Valgrind for both architectures, and both dynamic linkers' symbols. QEMU and Valgrind are built from [qemu-11.1.1.tar.xz](https://download.qemu.org/qemu-11.1.1.tar.xz) and [valgrind-3.27.1.tar.bz2](https://sourceware.org/pub/valgrind/valgrind-3.27.1.tar.bz2), Valgrind by the repository's [build.sh](../../tools/ct/valgrind/build.sh), which unpacks the archive itself. `REPOSITORY` is the folder of the repository.

```
apt install make bzip2 ninja-build pkg-config libglib2.0-dev python3-venv python3-pip python3-setuptools python3-wheel \
    perl gcc-aarch64-linux-gnu libc6-dev-arm64-cross libc6-dbg libc6-dbg-arm64-cross
export EMULATORS=$HOME/tools
(cd qemu-11.1.1 && ./configure --prefix=$EMULATORS/qemu --target-list=aarch64-linux-user --disable-docs && make install)
for arch in x86_64 aarch64; do
    PLAIN=1 bash $REPOSITORY/tools/ct/valgrind/build.sh valgrind-3.27.1.tar.bz2 $EMULATORS/valgrind-$arch --host=$arch-linux-gnu
done
```
