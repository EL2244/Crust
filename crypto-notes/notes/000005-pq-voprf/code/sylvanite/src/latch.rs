//! A key stops at its first `Fault`. Which calls end in `Fault` can depend on the key, so only the first may show.
//! Its check value (code/core/src/sum.rs) is compared before and after each call.
//! Model: lean/Sylvanite/Spec/Fault.lean.

use crate::Error;
use alloc::boxed::Box;
use core::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use sylvanite_core::sum::{Sum, same};
use sylvanite_ct::hide_ref;
use sylvanite_ct::guard::guarded;
use zeroize::{Zeroize, Zeroizing};

/// The flag, and the check value from a second load of the key. It depends on the secrets.
pub(crate) struct Latch(AtomicUsize, Box<Zeroizing<Sum>>);

/// Closes the latch unless it is forgotten, so also when the call unwinds. Under panic = "abort" the process ends instead.
struct Closing<'a>(&'a AtomicUsize);

impl Drop for Closing<'_> {
    fn drop(&mut self) {
        self.0.store(1, SeqCst)
    }
}

impl Latch {
    /// The check value is still to be stored.
    pub(crate) fn new() -> Self {
        Latch(AtomicUsize::new(0), Box::default())
    }

    pub(crate) fn store(&mut self, value: Sum) {
        **self.1 = value
    }

    pub(crate) fn closed(&self) -> bool {
        self.0.load(SeqCst) != 0
    }

    /// The result of f, or `Fault` if the check value of `key` is wrong before or after f, or if this call or one
    /// that ended before it, on any thread, gave `Fault` or unwound.
    pub(crate) fn run<K, T: Zeroize>(&self, key: &K, value: fn(&K) -> Sum, f: impl FnOnce() -> Result<T, Error>) -> Result<T, Error> {
        if self.closed() {
            return Err(Error::Fault);
        }
        let closing = Closing(&self.0);
        let intact = || same(&value(hide_ref(key)), hide_ref(&self.1));
        guarded(|| {
            let mut r = if intact() { f() } else { Err(Error::Fault) };
            if !matches!(r, Err(Error::Fault)) && intact() {
                core::mem::forget(closing);
                if !self.closed() {
                    return r;
                }
            }
            r.iter_mut().for_each(Zeroize::zeroize);
            Err(Error::Fault)
        })
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;

    /// A call that unwinds or meets a fault closes the latch, and a call that is under way then releases nothing.
    #[test]
    fn overlapping() {
        for unwinds in [false, true] {
            let latch = Latch::new();
            let run = |f: &dyn Fn() -> Result<u8, Error>| latch.run(&(), |_| [0; 8], f);
            assert_eq!(run(&|| Ok(1)), Ok(1));
            let other = || {
                let hit = || run(&|| if unwinds { panic!() } else { Err(Error::Fault) });
                assert_eq!(std::thread::scope(|t| t.spawn(hit).join()).ok(), (!unwinds).then_some(Err(Error::Fault)));
                Ok(1)
            };
            assert_eq!([run(&other), run(&|| Ok(1))], [Err(Error::Fault); 2]);
        }
    }
}
