//! Frazil: an honest majority makes stock ML-DSA-65 signatures in three or two rounds, from a nonce on two shared
//! tables, an open commitment, a late coin and a chain of attempts (specs/frazil.md). As an option, one round
//! follows a late approval of an announced message.
//!
//! A caller reads the key, t, A and tr of a group, and cannot change them.
//!
//! ~~~
//! fn read(group: &mut frazil::key::Group) {
//!     let _ = (group.pk(), group.t(), group.matrix(), group.tr());
//!     let _ = &mut group.kid;
//! }
//! ~~~
//!
//! ~~~compile_fail
//! fn change(group: &mut frazil::key::Group) {
//!     let _ = &mut group.pk;
//! }
//! ~~~
//!
//! ~~~compile_fail
//! fn change(group: &mut frazil::key::Group) {
//!     let _ = &mut group.t;
//! }
//! ~~~
//!
//! ~~~compile_fail
//! fn change(group: &mut frazil::key::Group) {
//!     let _ = &mut group.a;
//! }
//! ~~~
//!
//! ~~~compile_fail
//! fn change(group: &mut frazil::key::Group) {
//!     let _ = &mut group.tr;
//! }
//! ~~~
//!
//! Key generation of the robust form is public under the feature inner alone, and the start of a batch under lab alone.
#![cfg_attr(feature = "inner", doc = "~~~")]
#![cfg_attr(not(feature = "inner"), doc = "~~~compile_fail")]
//! let _ = frazil::keygen::Keygen::firm;
//! ~~~
#![cfg_attr(feature = "lab", doc = "~~~")]
#![cfg_attr(not(feature = "lab"), doc = "~~~compile_fail")]
//! let _ = frazil::batch::Batch::start;
//! ~~~
#![forbid(unsafe_code)]
#![cfg_attr(not(test), deny(clippy::float_arithmetic))]

/// A call that each build compiles, and that a feature makes public.
macro_rules! public_under {
    ($feature:literal, $(#[$doc:meta])* fn $($rest:tt)*) => {
        #[cfg(feature = $feature)]
        $(#[$doc])*
        pub fn $($rest)*

        #[cfg(not(feature = $feature))]
        #[allow(dead_code)]
        $(#[$doc])*
        pub(crate) fn $($rest)*
    };
}

#[cfg(any(feature = "lab", feature = "parts"))]
pub mod batch;
#[cfg(not(any(feature = "lab", feature = "parts")))]
mod batch;
#[cfg(any(feature = "lab", feature = "parts"))]
pub mod commit;
#[cfg(not(any(feature = "lab", feature = "parts")))]
mod commit;
pub mod coordinator;
#[cfg(feature = "parts")]
pub mod draw;
#[cfg(not(feature = "parts"))]
mod draw;
pub mod families;
pub mod fixed;
#[cfg(feature = "lab")]
pub mod garble;
#[cfg(not(feature = "lab"))]
mod garble;
#[cfg(feature = "lab")]
pub mod ideal;
pub mod items;
pub mod key;
pub mod keygen;
#[cfg(feature = "lab")]
pub mod lab;
#[cfg(feature = "levers")]
pub mod levers;
mod list;
pub mod party;
pub mod profile;
pub mod rule;
#[cfg(feature = "sealed")]
pub mod sealed;
#[cfg(feature = "lab")]
pub mod small;
#[cfg(not(feature = "lab"))]
mod small;
#[cfg(any(feature = "lab", feature = "parts"))]
pub mod sources;
#[cfg(not(any(feature = "lab", feature = "parts")))]
mod sources;
mod stock;
pub mod tables;
pub mod view;

pub use coordinator::Coordinator;
pub use list::Waiting;
pub use party::Announcement;
pub use party::Approval;
pub use party::Party;
pub use seed_engine::Abort;
