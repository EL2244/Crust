//! A list that is overwritten whole when it is freed. The padding of its values takes along old bytes of the stack,
//! which no drop of a value reaches.
use core::ops::Deref;
use core::ops::DerefMut;
use zeroize::Zeroize;

/// The list, which must have its whole room from the start.
pub(crate) struct Emptied<T>(pub Vec<T>);

impl<T> Deref for Emptied<T> {
    type Target = Vec<T>;
    fn deref(&self) -> &Vec<T> {
        &self.0
    }
}

impl<T> DerefMut for Emptied<T> {
    fn deref_mut(&mut self) -> &mut Vec<T> {
        &mut self.0
    }
}

impl<T> Drop for Emptied<T> {
    fn drop(&mut self) {
        self.0.clear();
        self.0.spare_capacity_mut().zeroize();
    }
}
