# aggregate-simd

The provers of [Moraine](../../../ideas/aggregate/aggregate.md) use the x86 vector intrinsics from this crate. The [specification](../../../specs/aggregate-proof-system.md) describes the proof system that they implement.

In the module `isa`, each intrinsic has one of two implementations. When the build enables the target features of the instruction, the intrinsic is that instruction; otherwise it is an emulation giving identical results. As a result one source runs on any 64-bit little-endian target, and runs fast with AVX-512. Anything compiled with target features must be run only on processors that support them.

## Build and test

Because the target features of the build decide which paths an emulation follows, the tests have to be run twice:

- `cargo test -p aggregate-simd` checks the plain paths of every emulation against recorded digests and, on processors that have the instruction, against the instruction itself as well.
- `RUSTFLAGS=-Ctarget-cpu=x86-64-v3 cargo test -p aggregate-simd` exercises the AVX2 paths, the ones executed by a prover built for x86-64-v3.

With `RUSTFLAGS=-Ctarget-cpu=native`, the build selects the instructions themselves. The NEON paths are used on aarch64 targets and nowhere else. On processors with GFNI, AES-NI or PCLMULQDQ, the emulations of those instructions call the hardware at run time, which is why their plain and AVX2 paths are covered by the unit tests in `src/emu/crypto.rs`.

Nothing in this crate is tied to a theorem. Its tests also run under [AddressSanitizer and Miri](../../tools/README.md#sanitizers-and-miri), where `tests/bounds.rs` places each load, store and gather on a block that holds only the bytes it may touch.

## Source layout

| Contents | Path |
|-|-|
| the list of intrinsics that operate on values | `src/list.rs` |
| the selection by target features | `src/isa.rs` |
| the emulations | `src/emu/` |

## Limitations

The emulations are intended for public data. They are not constant-time, and Rust leaves the sign and payload of a NaN unspecified. Unsafe code appears in `isa.rs` and in every file of `src/emu` other than `types.rs`; it consists of vector-instruction calls and pointer loads and stores.
