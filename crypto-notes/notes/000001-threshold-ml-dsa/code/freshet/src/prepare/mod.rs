//! The preparation of a session: nine rounds through an untrusted coordinator, after the key generation of range
//! keys. [party] holds the steps of a party and [coordinator] those of the coordinator. Parcels and columns are
//! separate strings. A host that sends parcels from party to party fetches a missing one through the coordinator,
//! who tests it with `Checking::fits` and leaves out a dealer that does not supply it.
pub mod coordinator;
#[cfg(feature = "parts")]
pub mod deal;
#[cfg(not(feature = "parts"))]
mod deal;
#[cfg(feature = "parts")]
pub mod echo;
#[cfg(not(feature = "parts"))]
mod echo;
#[cfg(feature = "parts")]
pub mod label;
#[cfg(not(feature = "parts"))]
mod label;
#[cfg(feature = "parts")]
pub mod lot;
#[cfg(not(feature = "parts"))]
mod lot;
pub mod party;
#[cfg(feature = "parts")]
pub mod shape;
#[cfg(not(feature = "parts"))]
mod shape;
#[cfg(feature = "parts")]
pub mod spares;
#[cfg(not(feature = "parts"))]
mod spares;
#[cfg(feature = "parts")]
pub mod values;
#[cfg(not(feature = "parts"))]
mod values;

pub use shape::{Group, Shape};

/// A secret that a party keeps for good. It enters each draw, so that a weak source of seeds alone shows nothing.
pub type Lasting = [u8; 32];
/// Fresh uniform bytes for one draw.
pub type Seed = [u8; 64];
