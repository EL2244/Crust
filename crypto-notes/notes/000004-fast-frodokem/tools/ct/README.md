# Branch and address check

The [Lean theorems](../../lean/README.md) cover the assembly routines of our FrodoKEM crate ([terms](../../writeup/names.md)) but leave out the Rust around them. A compiler can emit a branch on a secret from constant-time source. This check runs the compiled library on chosen inputs under Valgrind and under a tracer, reporting secret-dependent branches, addresses and instructions. It observes what the binary executes and makes no timing measurements. Together with the [taint runs](../../bench/ct/README.md#taint-tracking), it is the evidence for claim C12 of [SOUNDNESS.md](../../SOUNDNESS.md) and for the statements in [chapter 5](../../writeup/5-constant-time.md) about the compiled Rust.

```
python3 -m unittest discover -s tools/ct     # the parts of check.py that decide what passes
python3 tools/ct/check.py --tools DIR        # every case, build and configuration; planted faults
python3 tools/ct/plain.py --tools DIR        # plain loads of values that depend on an input
```

Of the 6,480 checks in a full run, 342 are planted faults. The run needs roughly 43 processor-hours and several gigabytes of disk. It writes `out/RESULTS.txt`, stored for this code as [taint-compiled.txt](../../results/taint-compiled.txt). The file records the counts, the tool versions, the routines' instructions, the instructions outside the routines that moved or computed on a value differing between secrets, and which of these are absent from Intel's list of instructions with data-independent timing. The options `--arch`, `--build`, `--configuration` and `--case` restrict a run; `--case` also omits the planted faults. Runs on whole builds can be spread over machines and put together with `--join`.

## Cases, configurations and builds

Each of the 138 cases is one operation at one of the twelve parameter sets. [harness.rs](harness.rs) and [frodo.rs](frodo.rs) link against cargo's release build of the library and call all public functions on a key except `algorithm`. The harness marks secrets by Valgrind's client requests, whose instruction sequence and codes it restates in Rust from Valgrind's headers. All inputs, public keys and ciphertexts included, are treated as secret, so that any dependence on an input has to be accounted for.

A configuration is the set of routines chosen for one processor. There are seven for x86-64 (`aesni` and `vaes` without AVX-512; `clx`, `icx`, `spr` and `gnr` for Cascade Lake, Ice Lake, Sapphire and Granite Rapids; `zen4`) and four for aarch64 (`n1`, `v1`, `nosha3`, meaning V1 without the SHA-3 instructions, and `sha3`, a different core that has them). Cases run in every configuration and in four builds, release plus three settings of link-time optimization.

## Methods

A case is examined in three modes: `memcheck`, `trace` and `values`.

In `memcheck`, [Valgrind](https://doi.org/10.1145/1273442.1250746) (Nethercote and Seward, PLDI 2007) runs the case with the secrets marked undefined; it reports every branch on a secret and every address computed from one. Memcheck can merge two branches that reach the same point, which lets a public condition hide a secret one, and it discards a load whose value is overwritten before any read. It also loses track of a secret when old flags feed into the new flags of an instruction, as the carry does in `inc` and `dec` on x86-64 and in `adcs` and `sbcs` on AArch64. [build.sh](../../../../tools/ct/valgrind/build.sh) builds a Valgrind that reports these cases. Without it the check fails. This build still misses the address of a prefetch, of a cache operation and, on AArch64, of a load into the zero register.

In `trace`, the tracer [trace.c](trace.c) steps through the case on 23 secrets, in a second, static build of the harness from the same library. It is built on [x86step](../../../../tools/ct/x86step/README.md), which runs on the processor with all routines in place, and on [armstep](../../../../tools/ct/armstep/README.md), which runs under [QEMU](https://www.usenix.org/conference/2005-usenix-annual-technical-conference/qemu-fast-and-portable-dynamic-translator) (Bellard, USENIX ATC 2005) as Neoverse N1 or V1. The branches taken and the addresses accessed must agree across all runs; they are compared by a 64-bit hash per instruction. The check also fails on a division or a prefetch outside the C library, and on a call of a routine or C library function that is not listed.

In `values`, the tracer runs the case on 7 secrets and records the values that differ between runs. Outside the routines, an unlisted instruction may do no more than move such a value, and no shift count may differ. On entry to a matrix product, MXCSR must hold `0x1FBF`. Work on secrets must run in the DIT mode in all aarch64 configurations apart from `n1`.

## Allowed dependences

[expected.toml](expected.toml) lists everything that is allowed, together with the reason for each entry. The three values declassified in chapter 5 appear there as five branches and as the table reads in the AES key schedule of seedA. The file also names the instructions that may compute on secrets. The check compares the linked routines with [lean/kernels.toml](../../lean/kernels.toml) to establish that these are the bytes the theorems concern, and every routine listed for a configuration must run in at least one case.

## Planted faults

The check also runs on copies of the binary with deliberate faults, and must report every one. Some have a leak planted at a routine's entry, for instance a branch (also of the kinds above), an address, a prefetch, a division, the count of a repeated move, the mask of a load, a conditional move or a shift. Others lack the MXCSR loads or the code that sets the DIT mode. For each x86-64 configuration, two cases are also run with the [stepper's tests](../../../../tools/ct/x86step/README.md#tests) against the kernel's single steps and page protection.

## Plain loads

On Ice Lake, the time of a reload by one of the encodings that note 000002 calls [plain loads](../../../000002-fast-p521-p384/writeup/13-constant-time.md#avoiding-plain-loads) can depend on whether the words passing through a location [repeat](../../../000002-fast-p521-p384/writeup/13-constant-time.md#reload-timing-on-ice-lake). [plain.py](plain.py) counts the plain loads in each x86-64 routine. Next it runs key generation, loading, encapsulation and decapsulation for the six FrodoKEM sets as `values` does, with the release build and the `icx` configuration, and reports every plain load in the compiled Rust that reads a value which differs between the runs. The output is [plain.txt](plain.txt).

Of the routines, the AES products and the scalar permutation read Keccak lanes with plain loads, and the routines that expand rows of A read seedA. [Chapter 5](../../writeup/5-constant-time.md#reloads-on-ice-lake) sets out what these loads and those of the compiled Rust read, and which of the words are secret.

## Limitations

- Valgrind does not execute AVX-512 code. Under it, the Rust for the processors of the configurations `clx`, `icx`, `spr`, `gnr` and `zen4` runs with AES-NI, AVX2 or scalar routines, or stubs that call them, in place of the AVX-512 routines; the code that clears vector registers 16 to 31 and the mask registers does not run.
- The runs under Valgrind skip the configuration `vaes`, substitute the scalar Keccak permutation, or stubs that call it, for the three routines that use the aarch64 SHA-3 instructions, and leave out the code that sets the DIT mode. The tracer runs all of this code, and the [taint runs](../../bench/ct/README.md#taint-tracking) the part for x86-64.
- The tracer and Valgrind examine two builds, of which only the routines are compared byte for byte. On x86-64 the tracer cannot tell `memmove` from `memcpy`, which share their code in glibc.
- In the AES parameter sets, the runs that a trace compares use the same seedA wherever its key schedule is computed.
- A value derived from a secret may be identical in all 7 runs of `values`. The mode follows such a value from register to register, but not through memory, a call or a return, and a later read of it by an unlisted instruction is not reported. The mode compares 256 bits of the first 16 vector registers on x86-64, and no mask register, and 128 bits of each on aarch64. It ignores values inside the routines and the C library.
- The result applies to this compiler, these four builds and these eleven configurations; other processor features can select other routines. Because the harness supplies the random bytes, the code that reads them from the kernel does not run. The compared runs exclude the first use of processor detection and any code run after a panic.

## Requirements

The check requires an x86-64 Linux host with AVX-512 (F, BW, VL, VNNI) and VAES, `make`, static C libraries, the crate iced-x86 (fetched by cargo), Python 3.11, and a Rust toolchain with the `aarch64-unknown-linux-gnu` target. The option `--tools DIR` names a folder that holds the install prefixes under the names below. A tool whose folder is missing is searched for in `PATH`, except Valgrind for aarch64, whose folder is required. Valgrind needs the dynamic linker's symbols. [REQUIREMENTS.md](../../REQUIREMENTS.md#qemu-and-valgrind) lists the commands that build the first three folders on Ubuntu 24.04. The table gives the versions of the recorded run, which found that distribution's gcc and binutils in `PATH`.

| Folder | Holds | Version recorded |
|---|---|---|
| `qemu` | `qemu-aarch64` | 11.1.1 |
| `valgrind-x86_64`, `valgrind-aarch64` | memcheck, built by [build.sh](../../../../tools/ct/valgrind/build.sh); the second runs under qemu | 3.27.1 |
| `gcc-x86_64`, `gcc-aarch64` | compilers and C libraries | 13.3.0 |
| `binutils-x86_64`, `binutils-aarch64` | `objdump`, `nm`, `addr2line` | 2.42 |
