//! The prover's side of the lattice half: the product trees over bits (dense, then bottom), the prover of the
//! inner proof (inner), FIPS 204's transform and the fields of the two halves on eight lanes (fq), products
//! in E on eight lanes (products), the claims that the trees take and give (claims), the pieces of a
//! signature that the witness needs (signature), and parallel passes (pool). The parameter set of ML-DSA-65
//! comes from circuits::lattice::set.
#![allow(clippy::needless_range_loop)]
// A *mut made from the pointer of a shared reference carries a read-only tag, so writing through it is
// undefined behaviour. Writes go through Buf::ptr or as_mut_ptr, and clippy refuses the cast in these
// modules.
#![deny(clippy::as_ptr_cast_mut)]

pub mod pool;

pub mod signature;

pub mod dense;

pub mod bottom;

pub mod inner;

pub mod fq;

pub mod products;

pub mod claims;

pub use circuits::lattice::set;
#[cfg(test)]
mod tests;
