//! The reductions of the security proofs as programs. Not part of the library: these functions exist so that
//! their running time can be proved. Contracts: README.md.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod act;
pub mod cache;
pub mod books;
pub mod consts;
pub mod draw;
pub mod dummy;
pub mod extract;
pub mod guess;
pub mod forger;
pub mod keys;
pub mod layer;
pub mod omu;
pub mod publish;
pub mod serve;
pub mod sponge;
pub mod table;
pub mod trie;
pub mod victim;
