//! Detection of the processor's features, once a process, and Arm's data-independent timing mode.
//!
//! A routine that needs a feature above the crate's floor is reached through a token type, of
//! which a value exists only where detection found the feature.

use core::marker::PhantomData;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

macro_rules! define_tokens {
    ($(
        $(#[$attr:meta])*
        $name:ident => |$f:ident| $available:expr;
    )+) => {$(
        $(#[$attr])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub struct $name(());

        impl $name {
            #[must_use]
            #[inline]
            pub(crate) fn available_in($f: &Features) -> bool {
                $available
            }

            /// The token, if this processor has the feature.
            #[must_use]
            #[inline]
            pub fn get() -> Option<Self> {
                Self::available_in(&features()).then_some(Self(()))
            }
        }
    )+};
}

mod cell;
mod overrides;

#[cfg(test)]
pub(crate) use overrides::ENV_VAR as DISABLE_ENV_VAR;

#[cfg(target_arch = "aarch64")]
pub mod aarch64;
#[cfg(target_arch = "x86_64")]
pub mod x86_64;

#[cfg(target_arch = "aarch64")]
use aarch64 as native;
#[cfg(target_arch = "x86_64")]
use x86_64 as native;

pub use native::{Features, features};

/// The processor lacks a feature that this build needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnsupportedCpu {
    feature: &'static str,
}

impl core::fmt::Display for UnsupportedCpu {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "fastfrodo: unsupported CPU: {} is not available", self.feature)
    }
}

impl std::error::Error for UnsupportedCpu {}

/// Detects the processor's features, and reports one below the floor as an error where the first
/// operation would panic. The check is a best effort: compiled code can reach a missing
/// instruction first.
///
/// # Errors
///
/// The first missing feature.
///
/// # Panics
///
/// If an earlier detection panicked.
pub fn try_init() -> Result<(), UnsupportedCpu> {
    native::try_init()
}

/// While a value lives, `PSTATE.DIT` is set on an aarch64 processor that has it. On x86-64 it only
/// runs detection.
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
#[must_use = "DIT is only enabled while the guard is alive; bind it to a variable"]
pub(crate) struct DitGuard {
    #[cfg(target_arch = "aarch64")]
    clear_on_drop: bool,
    /// The mode belongs to a thread.
    _not_send: PhantomData<*mut ()>,
}

impl DitGuard {
    #[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
    #[inline]
    pub(crate) fn new() -> Self {
        #[cfg(target_arch = "aarch64")]
        {
            Self { clear_on_drop: aarch64::dit::enable(), _not_send: PhantomData }
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            let _ = features();
            Self { _not_send: PhantomData }
        }
    }
}

impl Drop for DitGuard {
    #[inline]
    fn drop(&mut self) {
        #[cfg(target_arch = "aarch64")]
        if self.clear_on_drop {
            aarch64::dit::disable();
        }
    }
}
