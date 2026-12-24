//! The logic of the library's client (holder.rs) and of the WebAssembly module (code/wasm), without I/O. Freed memory is
//! the allocator's to erase: the module's own, or `Wiping` in a native program. Rules for this crate: tools/README.md.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod codec;
pub mod handles;
pub mod holder;
pub mod ops;
