//! Only a block builds on the long engine. Sessions of other kinds build on the engine of their specification:
//!
//! ```
//! use moulin_unaided::engine::Lattice;
//! std::hint::black_box(moulin_unaided::Keygen::<Lattice>::party as *const ());
//! std::hint::black_box(moulin_unaided::Batch::<Lattice>::party as *const ());
//! std::hint::black_box(moulin_unaided::Reshare::<Lattice>::party as *const ());
//! std::hint::black_box(moulin_unaided::Join::<Lattice>::round as *const ());
//! type Block = moulin_block::Block<moulin_unaided::engine::long::Lattice, moulin_block::Eighteen>;
//! std::hint::black_box(Block::party as *const ());
//! ```
//!
//! The same lines fail on the long one.
//!
//! ```compile_fail,E0080
//! use moulin_unaided::engine::long::Lattice;
//! std::hint::black_box(moulin_unaided::Keygen::<Lattice>::party as *const ());
//! ```
//!
//! ```compile_fail,E0080
//! use moulin_unaided::engine::long::Lattice;
//! std::hint::black_box(moulin_unaided::Batch::<Lattice>::party as *const ());
//! ```
//!
//! ```compile_fail,E0080
//! use moulin_unaided::engine::long::Lattice;
//! std::hint::black_box(moulin_unaided::Reshare::<Lattice>::party as *const ());
//! ```
//!
//! ```compile_fail,E0080
//! use moulin_unaided::engine::long::Lattice;
//! std::hint::black_box(moulin_unaided::Join::<Lattice>::round as *const ());
//! ```
