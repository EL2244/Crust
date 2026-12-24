//! The x86 vector intrinsics that the provers of the aggregates and the lattice verifiers use, under the names and signatures of core::arch.
//!
//! The module [isa] gives each as the instruction where the build has its target features, and else as the emulation
//! in [emu]. An emulation gives the bits of the instruction on each input, but for the sign and payload of a NaN. It
//! uses narrower instructions where the build or the processor has them, NEON on aarch64, and plain Rust elsewhere.
//! The emulations do not run in constant time, and must not see secrets.
#![allow(unsafe_code, missing_docs, non_camel_case_types)]

#[cfg(target_endian = "big")]
compile_error!("the emulations take lanes to be little-endian");
#[cfg(all(target_arch = "aarch64", not(target_feature = "neon")))]
compile_error!("the emulations use NEON on aarch64");

pub mod emu;
pub mod isa;
mod list;
