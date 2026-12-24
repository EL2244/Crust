//! Secret values in memory. A `Secret` overwrites its value with zeros when it is dropped or replaced, so
//! that the allocator does not hand the value on. `clearing` and `clearing_near` clear copies on the stack,
//! and registers are not reached.
use core::fmt;
use core::mem::MaybeUninit;
use core::ops::{Deref, DerefMut};

use zeroize::{DefaultIsZeroes, Zeroize};

/// What a `Secret` may hold: arrays and vectors of plain values.
pub trait Wipe {
    /// Overwrites the value with zeros.
    fn wipe(&mut self);
}

impl<T: Zeroize, const N: usize> Wipe for [T; N] {
    fn wipe(&mut self) {
        self.zeroize();
    }
}

/// A run wipes many large vectors, and zeroize writes each byte alone. This fills the whole buffer at once,
/// its unused capacity included, and the optimization barrier keeps the writes from being removed.
impl<T: DefaultIsZeroes> Wipe for Vec<T> {
    fn wipe(&mut self) {
        self.clear();
        self.resize(self.capacity(), T::default());
        zeroize::optimization_barrier(&self[..]);
        self.clear();
    }
}

/// A secret value, wiped when it is dropped. It has no equality, since a derived one stops at the first
/// difference and so leaks timing, and its Debug shows no value. A type that holds a `Secret` therefore
/// cannot derive an equality, and a Debug that it derives shows its public fields only. `guard::alike` and
/// `link::same` compare secret values, with no exit at the first difference.
#[derive(Clone, Default)]
pub struct Secret<T: Wipe>(T);

impl<T: Wipe> Secret<T> {
    /// Wraps a value as a secret.
    pub fn new(value: T) -> Self {
        Self(value)
    }
}

impl<T: Wipe> From<T> for Secret<T> {
    fn from(value: T) -> Self {
        Self(value)
    }
}

/// A box for a value with unused bytes, such as an enum or an empty Option. Such bytes keep what lay on the
/// stack when the value was built, so the box writes zeros over its whole place when it is dropped.
pub struct Wiped<T>(Box<Place<T>>);

#[repr(usize)]
enum Place<T> {
    Live(T),
    Gone(MaybeUninit<T>),
}

impl<T> Wiped<T> {
    pub fn new(value: T) -> Self {
        Self(Box::new(Place::Live(value)))
    }
}

impl<T: Default> Default for Wiped<T> {
    fn default() -> Self {
        Self::new(T::default())
    }
}

impl<T: Clone> Clone for Wiped<T> {
    fn clone(&self) -> Self {
        Self::new(T::clone(self))
    }
}

impl<T> Deref for Wiped<T> {
    type Target = T;
    fn deref(&self) -> &T {
        let Place::Live(value) = &*self.0 else { unreachable!("the value lives until the drop") };
        value
    }
}

impl<T> DerefMut for Wiped<T> {
    fn deref_mut(&mut self) -> &mut T {
        let Place::Live(value) = &mut *self.0 else { unreachable!("the value lives until the drop") };
        value
    }
}

impl<T> Drop for Wiped<T> {
    fn drop(&mut self) {
        *self.0 = Place::Gone(MaybeUninit::zeroed());
        core::hint::black_box(&mut *self.0);
    }
}

/// The translation to Lean reads `Tidy` as `Vec`.
#[cfg(lean)]
pub use std::vec::Vec as Tidy;

/// A list of values with unused bytes. It writes zeros over each block that it leaves, as it grows and when it
/// is dropped.
#[cfg(not(lean))]
pub struct Tidy<T>(Vec<T>);

#[cfg(not(lean))]
impl<T> Tidy<T> {
    pub fn new() -> Self {
        Self(Vec::new())
    }

    pub fn with_capacity(count: usize) -> Self {
        Self(Vec::with_capacity(count))
    }

    /// Appends a value. A full list moves to a larger block first, and the drop wipes the old one.
    pub fn push(&mut self, value: T) {
        if self.0.len() == self.0.capacity() {
            let mut larger = Vec::with_capacity(2 * self.0.len() + 4);
            larger.append(&mut self.0);
            *self = Self(larger);
        }
        self.0.push(value);
    }
}

#[cfg(not(lean))]
impl<T> Default for Tidy<T> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(not(lean))]
impl<T> Deref for Tidy<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.0
    }
}

#[cfg(not(lean))]
impl<T> Drop for Tidy<T> {
    fn drop(&mut self) {
        self.0.clear();
        self.0.spare_capacity_mut().zeroize();
    }
}

/// A Vec that grows past its capacity frees its old buffer without wiping it. `push`, `extend` and
/// `extend_from_slice` take the place of Vec's own methods and wipe that buffer. Vec's other ways to grow,
/// such as `resize` and `insert`, must not be used on secret vectors, and neither must `shrink_to_fit` or an
/// assignment to the inner value, since they free a buffer unwiped. Nothing wipes a copy taken through the
/// inner value, and the inner value's equality and Debug leak it through timing or a log.
impl<T: DefaultIsZeroes> Secret<Vec<T>> {
    fn room(&mut self, more: usize) {
        if self.0.capacity() - self.0.len() < more {
            let mut larger = Vec::with_capacity((self.0.len() + more).max(2 * self.0.capacity()));
            larger.append(&mut self.0);
            // The old vector is empty now, and dropping it wipes its whole buffer.
            *self = Self(larger);
        }
    }

    /// Appends a value, moving to a larger buffer and wiping the old one if needed.
    pub fn push(&mut self, value: T) {
        self.room(1);
        self.0.push(value);
    }

    /// Appends values, reserving room for the upper bound of their size hint when there is one, and wiping
    /// any buffer that is outgrown.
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

    /// Appends a copy of a slice, wiping the old buffer if the vector must grow.
    pub fn extend_from_slice(&mut self, values: &[T]) {
        self.room(values.len());
        self.0.extend_from_slice(values);
    }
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

/// Runs `f` in frames of its own and writes zeros over 256 KiB of stack before and after, so that copies of
/// secrets on the stack do not outlive the call, whether it returns or panics.
pub fn clearing<T>(f: impl FnOnce() -> T) -> T {
    drop(Clear::<{ 1 << 18 }>);
    let _after = Clear::<{ 1 << 18 }>;
    apart(f)
}

/// Like `clearing`, but clears 4 KiB and only after `f`, for a call that returns nothing, has short frames
/// and runs too often for more.
pub fn clearing_near(f: impl FnOnce()) {
    let _after = Clear::<{ 1 << 12 }>;
    apart(f);
}

/// Writes zeros over N bytes of stack when it is dropped, also as a panic unwinds.
struct Clear<const N: usize>;

impl<const N: usize> Drop for Clear<N> {
    #[inline(never)]
    fn drop(&mut self) {
        core::hint::black_box(&mut [0u8; N]);
    }
}

#[inline(never)]
fn apart<T>(f: impl FnOnce() -> T) -> T {
    f()
}
