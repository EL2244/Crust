// Names: the escrow is a witness encrypted under the wallet's own key, for the extractor of the security proof; a leaf is a wallet proof; the seal is the block proof.
#![allow(clippy::all,static_mut_refs)]
pub mod algebra;
pub mod base;
pub mod circuit;
pub mod compiler;
pub mod convert;
pub mod field16;
pub mod keccak;
pub mod leaf;
pub mod pcs;
pub mod relation;
pub mod seal;
pub mod shape;
