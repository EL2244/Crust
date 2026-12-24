//! A box that is overwritten when it is freed. An empty field and the padding of a value take along old bytes of the
//! stack, which no drop of a field reaches. The translation to Lean reads this type as Box.
use core::ops::Deref;
use core::ops::DerefMut;
use zeroize::Zeroize;

/// One value on the heap. A vector holds it, since a vector keeps its block after the value has gone. The vector lies
/// in a box, so that an empty place for this type is one word that is set.
#[allow(clippy::box_collection)]
pub(crate) struct Wiped<T>(Box<Vec<T>>);

impl<T> Wiped<T> {
    /// Moves a value to the heap.
    pub(crate) fn new(value: T) -> Self {
        let mut block = Vec::with_capacity(1);
        block.push(value);
        Self(Box::new(block))
    }

    /// Moves the value out, and wipes the block.
    pub(crate) fn into_inner(mut self) -> T {
        self.0.swap_remove(0)
    }
}

impl<T> Deref for Wiped<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0[0]
    }
}

impl<T> DerefMut for Wiped<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0[0]
    }
}

impl<T> Drop for Wiped<T> {
    fn drop(&mut self) {
        self.0.clear();
        self.0.spare_capacity_mut().zeroize();
    }
}
