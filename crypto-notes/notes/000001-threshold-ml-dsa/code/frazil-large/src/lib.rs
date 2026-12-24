//! Frazil for large groups: any T of N holders, in five sizes from 5 of 7 to 67 of 100, make stock ML-DSA-65
//! signatures on pair keys (specs/frazil-large.md).
#![cfg_attr(
    not(feature = "lab"),
    doc = "",
    doc = "The start of a batch and the helpers of the dealer are public under the feature lab alone.",
    doc = "~~~compile_fail\nlet _ = frazil_large::batch::Batch::start;\n~~~",
    doc = "~~~compile_fail,E0603\nlet _ = frazil_large::dealer::correlation;\n~~~",
    doc = "~~~compile_fail,E0603\nlet _ = frazil_large::dealer::meets;\n~~~",
    doc = "~~~compile_fail,E0603\nlet _ = frazil_large::dealer::share::<large_engine::base::Q>;\n~~~"
)]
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
pub mod dealer;
#[cfg(feature = "lab")]
pub mod ideal;
pub mod items;
pub mod key;
pub mod keygen;
mod list;
pub mod party;
pub mod profile;
#[cfg(feature = "lab")]
pub mod rule;
#[cfg(not(feature = "lab"))]
#[allow(dead_code)]
mod rule;
#[cfg(any(feature = "lab", feature = "parts"))]
pub mod stock;
#[cfg(not(any(feature = "lab", feature = "parts")))]
mod stock;
#[cfg(any(feature = "lab", feature = "parts"))]
pub mod view;
#[cfg(not(any(feature = "lab", feature = "parts")))]
mod view;

pub use coordinator::Coordinator;
pub use large_engine::Abort;
pub use party::Approval;
pub use party::Party;
