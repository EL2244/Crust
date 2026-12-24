//! The logic of the Privacy Pass layer (writeup/USE.md; the API is sylvanite::tokens), without I/O. Rules for this crate: tools/README.md.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod accept;
pub mod auth;
pub mod b64;
pub mod bytes;
pub mod desk;
pub mod directory;
pub mod engine;
pub mod error;
pub mod host;
pub mod issuer;
pub mod json;
pub mod kind;
pub mod lists;
pub mod mac;
pub mod machine;
pub mod message;
pub mod mirror;
pub mod origin;
pub mod record;
pub mod serve;
pub mod sha256;
pub mod spent;
pub mod table;
