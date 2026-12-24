//! A list that is overwritten when it is freed. An empty place and the padding of a value take along old bytes of the
//! stack, which no drop of a field reaches. The translation to Lean reads this type as Vec.
use core::ops::{Deref, DerefMut};
use zeroize::Zeroize;

/// Values on the heap.
pub struct WipedVec<T>(Vec<T>);

impl<T> WipedVec<T> {
    /// An empty list.
    #[allow(clippy::new_without_default)]
    pub fn new() -> Self {
        Self(Vec::new())
    }

    /// An empty list with room for so many values.
    pub fn with_capacity(count: usize) -> Self {
        Self(Vec::with_capacity(count))
    }

    /// Makes room for so many more values. A list that needs a larger block moves, and wipes the old one.
    pub fn reserve_exact(&mut self, more: usize) {
        if self.0.capacity() - self.0.len() < more {
            let mut larger = Self::with_capacity(self.0.len() + more);
            larger.0.append(&mut self.0);
            *self = larger;
        }
    }

    /// Appends a value. It is inlined, so that an empty value need not pass through the stack with its unset bytes.
    #[inline(always)]
    pub fn push(&mut self, value: T) {
        if self.0.len() == self.0.capacity() {
            self.reserve_exact(self.0.len() + 1);
        }
        self.0.push(value);
    }
}

impl<T> Deref for WipedVec<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.0
    }
}

impl<T> DerefMut for WipedVec<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.0
    }
}

impl<T> Drop for WipedVec<T> {
    fn drop(&mut self) {
        self.0.clear();
        self.0.spare_capacity_mut().zeroize();
    }
}
