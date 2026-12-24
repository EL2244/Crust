//! Blocks that the allocator may refuse. A refusal gives Own, so that the call ends and wipes what it holds. A host that
//! overcommits memory refuses nothing here, and ends the process later. Wiped has no such fallback.
#[cfg(not(lean))]
mod wiped;

use crate::Abort;
#[cfg(lean)]
pub use std::boxed::Box as Wiped;
#[cfg(not(lean))]
pub use wiped::Wiped;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The value of a `memory::Wiped`, out of its block.
#[cfg(all(feature = "parts", not(lean)))]
#[macro_export]
macro_rules! unboxed {
    ($held:expr) => {
        $held.into_inner()
    };
}

/// The same for the translation to Lean.
#[cfg(all(feature = "parts", lean))]
#[macro_export]
macro_rules! unboxed {
    ($held:expr) => {
        *$held
    };
}

/// An empty vector with this capacity.
pub fn space<T>(count: usize) -> Result<Vec<T>, Abort> {
    let mut out = Vec::new();
    if out.try_reserve_exact(count).is_ok() { Ok(out) } else { Err(Abort::Own) }
}

/// A vector of count copies of a value, most often zero.
pub fn zeros<T: Clone>(count: usize, zero: T) -> Result<Vec<T>, Abort> {
    let mut out = space(count)?;
    out.resize(count, zero);
    Ok(out)
}

/// The same for secrets.
pub fn room<T: Clone + Zeroize>(count: usize, zero: T) -> Result<Zeroizing<Vec<T>>, Abort> {
    Ok(Zeroizing::new(zeros(count, zero)?))
}

/// A copy of a string.
pub fn copy(x: &[u8]) -> Result<Vec<u8>, Abort> {
    let mut out = space(x.len())?;
    out.extend_from_slice(x);
    Ok(out)
}
