//! Secret values in memory. A Secret is overwritten with zeros when it is dropped or replaced, so that the allocator
//! does not hand it on. Copies on the stack are left to clearing, and registers are not reached.
use core::fmt;
use core::ops::{Deref, DerefMut};

use zeroize::{DefaultIsZeroes, Zeroize};

/// What a Secret may hold.
pub trait Wipe {
    /// Overwrites the value with zeros.
    fn wipe(&mut self);
}

impl<T: Zeroize, const N: usize> Wipe for [T; N] {
    fn wipe(&mut self) {
        self.zeroize();
    }
}

/// Fills the whole buffer, its unused room too, behind a barrier that keeps the writes.
impl<T: DefaultIsZeroes> Wipe for Vec<T> {
    fn wipe(&mut self) {
        self.clear();
        self.resize(self.capacity(), T::default());
        zeroize::optimization_barrier(&self[..]);
        self.clear();
    }
}

/// A secret value, wiped when it is dropped. It has no equality, which would stop at the first difference, and its
/// Debug shows no value. A clone is wiped too, where a clone of the inner value would not be.
#[derive(Clone, Default)]
#[cfg_attr(any(test, feature = "testing"), derive(PartialEq))]
pub struct Secret<T: Wipe>(T);

impl<T: Wipe> Secret<T> {
    /// Holds a value.
    pub fn new(value: T) -> Self {
        Self(value)
    }
}

impl<T: Wipe> From<T> for Secret<T> {
    fn from(value: T) -> Self {
        Self(value)
    }
}

/// A vector that grows frees its old buffer unwiped, so these calls take the place of Vec's own and wipe it. Other ways
/// to grow, shrink or assign the inner vector are not for secret vectors.
impl<T: DefaultIsZeroes> Secret<Vec<T>> {
    fn room(&mut self, more: usize) {
        if self.0.capacity() - self.0.len() < more {
            let mut larger = Vec::with_capacity((self.0.len() + more).max(2 * self.0.capacity()));
            larger.append(&mut self.0);
            *self = Self(larger);
        }
    }

    /// Vec::push, which wipes the old buffer.
    pub fn push(&mut self, value: T) {
        self.room(1);
        self.0.push(value);
    }

    /// Vec::extend, which wipes the old buffer.
    pub fn extend(&mut self, values: impl IntoIterator<Item = T>) {
        let values = values.into_iter();
        match values.size_hint() {
            (_, Some(most)) => {
                self.room(most);
                self.0.extend(values);
            }
            (_, None) => values.for_each(|value| self.push(value)),
        }
    }

    /// Vec::extend_from_slice, which wipes the old buffer.
    pub fn extend_from_slice(&mut self, values: &[T]) {
        self.room(values.len());
        self.0.extend_from_slice(values);
    }
}

/// Vec::reserve on a list that the caller holds, which wipes the old buffer.
#[cfg(not(lean))]
pub(crate) fn reserve<T: DefaultIsZeroes>(list: &mut Vec<T>, more: usize) {
    let mut held = Secret(core::mem::take(list));
    held.room(more);
    *list = core::mem::take(&mut held.0);
}

impl<T: DefaultIsZeroes> FromIterator<T> for Secret<Vec<T>> {
    fn from_iter<I: IntoIterator<Item = T>>(values: I) -> Self {
        let mut out = Self(Vec::new());
        out.extend(values);
        out
    }
}

impl<T: Wipe> Deref for Secret<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T: Wipe> DerefMut for Secret<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

impl<T: Wipe> Zeroize for Secret<T> {
    fn zeroize(&mut self) {
        self.0.wipe();
    }
}

impl<T: Wipe> Drop for Secret<T> {
    fn drop(&mut self) {
        self.0.wipe();
    }
}

impl<T: Wipe> fmt::Debug for Secret<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Secret(..)")
    }
}

/// Runs f in frames of its own, on 256 KiB of stack that it overwrites before and after.
pub fn clearing<T>(f: impl FnOnce() -> T) -> T {
    #[inline(never)]
    fn apart<T>(f: impl FnOnce() -> T) -> T {
        f()
    }
    #[inline(never)]
    fn clear() {
        core::hint::black_box(&mut [0u8; 1 << 18]);
    }
    clear();
    let out = apart(f);
    clear();
    out
}

/// The same on 4 KiB and after f alone, for a call that gives nothing and runs often.
pub fn clearing_near(f: impl FnOnce()) {
    #[inline(never)]
    fn clear() {
        core::hint::black_box(&mut [0u8; 1 << 12]);
    }
    #[inline(never)]
    fn apart(f: impl FnOnce()) {
        f()
    }
    apart(f);
    clear();
}

#[cfg(test)]
mod tests;
