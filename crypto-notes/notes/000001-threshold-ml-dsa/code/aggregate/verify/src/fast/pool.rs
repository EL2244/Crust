//! Memory that evaluations hand on to one another, so that the two partial evaluators of a check neither allocate
//! nor clear it. The plans of a whole table take new memory each time.
use alloc::boxed::Box;
use core::ptr::null_mut;
use core::sync::atomic::AtomicPtr;
use core::sync::atomic::Ordering::AcqRel;
use core::sync::atomic::Ordering::Relaxed;

/// The most values kept.
const SLOTS: usize = 4;

/// Values lent to one caller at a time, with no lock. Each slot is null or holds a pointer from Box::into_raw
/// that nothing else holds.
pub(crate) struct Pool<T: Send>([AtomicPtr<T>; SLOTS]);

impl<T: Send> Default for Pool<T> {
    fn default() -> Self {
        Self([const { AtomicPtr::new(null_mut()) }; SLOTS])
    }
}
impl<T: Send> Pool<T> {
    fn take(&self) -> Option<Box<T>> {
        let held = self.0.iter().filter(|s| !s.load(Relaxed).is_null());
        let p = held.map(|s| s.swap(null_mut(), AcqRel)).find(|p| !p.is_null())?;
        // SAFETY: the swap took p out of its slot, so this caller alone holds it, and it came from
        // Box::into_raw.
        Some(unsafe { Box::from_raw(p) })
    }
    fn put(&self, value: Box<T>) {
        let p = Box::into_raw(value);
        if !self.0.iter().any(|s| s.compare_exchange(null_mut(), p, AcqRel, Relaxed).is_ok()) {
            // SAFETY: no slot took p, so this caller still holds it alone.
            drop(unsafe { Box::from_raw(p) })
        }
    }
    /// Runs f on a kept value, as an earlier caller left it, or on a new one.
    pub(crate) fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R
    where
        T: Default,
    {
        let mut value = self.take().unwrap_or_default();
        let r = f(&mut value);
        self.put(value);
        r
    }
}
impl<T: Send> Drop for Pool<T> {
    fn drop(&mut self) {
        while self.take().is_some() {}
    }
}
