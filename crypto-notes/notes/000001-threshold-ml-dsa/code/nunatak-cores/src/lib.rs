//! Nunatak on cores: f + 1 of 2f + 1 or more parties make stock ML-DSA-65 signatures (specs/nunatak-cores.md). Batches
//! on the engine on seeds prepare attempts, and what an attempt has not opened serves a later one.
//!
//! A caller reads the key of a group, and cannot change it.
//!
//! ~~~
//! fn read(group: &nunatak_cores::key::Group) -> u8 {
//!     group.tr()[0]
//! }
//! ~~~
//!
//! ~~~compile_fail,E0616
//! fn change(group: &mut nunatak_cores::key::Group) {
//!     group.tr[0] = 0;
//! }
//! ~~~
//!
//! ~~~compile_fail,E0616
//! let change = |group: &mut nunatak_cores::key::Group| group.pk[0] = 0;
//! ~~~
//!
//! ~~~compile_fail,E0616
//! let change = |group: &mut nunatak_cores::key::Group| group.a.rows[0][0][0] = 0;
//! ~~~
//!
//! ~~~compile_fail,E0616
//! let change = |group: &mut nunatak_cores::key::Group| group.t[0][0] = 0;
//! ~~~
#![forbid(unsafe_code)]

#[cfg(feature = "parts")]
pub mod batch;
#[cfg(not(feature = "parts"))]
mod batch;
#[cfg(feature = "parts")]
pub mod circuit;
#[cfg(not(feature = "parts"))]
mod circuit;
pub mod coordinator;
#[cfg(feature = "lab")]
pub mod ideal;
pub mod import;
#[cfg(feature = "lab")]
pub mod items;
#[cfg(not(feature = "lab"))]
mod items;
pub mod key;
pub mod keygen;
#[cfg(feature = "parts")]
pub mod layout;
#[cfg(not(feature = "parts"))]
mod layout;
pub mod party;
mod pool;
pub mod profile;
#[cfg(feature = "lab")]
pub mod rule;
#[cfg(not(feature = "lab"))]
mod rule;
mod sign;
#[cfg(feature = "parts")]
pub mod values;
#[cfg(not(feature = "parts"))]
mod values;
#[cfg(feature = "lab")]
pub mod view;
#[cfg(not(feature = "lab"))]
mod view;

pub use coordinator::Coordinator;
pub use party::Approval;
pub use party::Party;
pub use seed_engine::Abort;
