//! The core of Sylvanite. Rules for this crate: tools/README.md.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod ext;
pub mod fp;
pub mod fp_lanes;
pub mod halves;
pub mod keccak;
pub mod merkle;
pub mod ntt;
pub mod pack;
pub mod par;
pub mod ring;
pub mod rs;
pub mod slot;
pub mod sponge;
pub mod transcript;
pub mod xof;
pub mod zq;
pub mod sample;
pub mod sample_table;
pub mod suites;
pub mod params;
pub mod tags;
pub mod nizk;
pub mod nizk_a;
pub mod nizk_b;
pub mod nizk_decs;
pub mod nizk_pk;
pub mod nizk_proj;
pub mod nizk_stmt;
pub mod nizk_vec;
pub mod client;
pub mod params_ctx;
pub mod keygen;
pub mod linalg;
pub mod params_prf;
pub mod phash;
pub mod server;
pub mod server_check;
pub mod wire;
pub mod api;
pub mod erase;
pub mod error;
pub mod sizes;
pub mod scheme;
pub mod sum;
