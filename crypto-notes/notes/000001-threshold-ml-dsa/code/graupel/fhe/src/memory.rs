//! Buffers of one size, reused.
//!
//! The engine's working memory is made of limbs of 61,440 words, and of the bounds of the noise certificate,
//! which hold 30,720 numbers. A block takes and drops such buffers by the thousand. A fresh one of that size
//! costs the system a map, page faults and zeroing, and threads that fault at once wait on each other in the
//! system. So a dropped buffer goes to a pool of its type, and the next request takes it back with its old
//! contents. The pool keeps what the busiest moment needed. Nothing wipes a buffer, so no secret may stay in
//! one.
//!
//! Each buffer starts on a cache line if its allocator lets an item lie there, and successive buffers start at one
//! of sixteen offsets in a page, so that the buffers of one sum do not all meet the same sets of a cache.
use crate::noise::{Complex, H};
use crate::plaintext::DEGREE;
use std::cell::Cell;
use std::ops::{Deref, DerefMut};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

/// The idle buffers of one type, each with the place of its first item.
type Pool<T> = Mutex<Vec<(Box<[T]>, usize)>>;

/// A type of pooled buffer: its item, its length and its pool.
pub trait Pooled: Copy + Send + Sync + 'static {
    const LEN: usize;
    /// The value that fills a new buffer in unit tests and debug builds, so that a read before a write shows.
    const SPOILED: Self;
    fn pool() -> &'static Pool<Self>;
}

macro_rules! pooled {
    ($t:ty, $len:expr, $spoiled:expr) => {
        impl Pooled for $t {
            const LEN: usize = $len;
            const SPOILED: Self = $spoiled;
            fn pool() -> &'static Pool<Self> {
                static POOL: Pool<$t> = Mutex::new(Vec::new());
                &POOL
            }
        }
    };
}
pooled!(u32, DEGREE, u32::MAX);
pooled!(f32, DEGREE, f32::NAN);
pooled!(f64, H, f64::NAN);
pooled!(Complex, H, Complex { re: f64::NAN, im: f64::NAN });

/// The count of buffers made so far, which picks the offset of the next.
static MADE: AtomicUsize = AtomicUsize::new(0);

/// One buffer of T::LEN items.
pub struct Buffer<T: Pooled> {
    data: Box<[T]>,
    start: usize,
}

impl<T: Pooled> Buffer<T> {
    /// A buffer whose items are unknown: a step must write each before it reads it.
    pub fn new() -> Self {
        let taken = T::pool().lock().unwrap_or_else(|e| e.into_inner()).pop();
        let (data, start) = taken.unwrap_or_else(|| {
            let (line, size) = (64, size_of::<T>());
            let mut data = vec![T::SPOILED; T::LEN + 17 * line / size].into_boxed_slice();
            // No item lies on a line if the block is aligned to less than the size of an item. Only speed asks for it.
            let aligned =
                Some(data.as_mut_ptr().align_offset(line)).filter(|&at| at < line / size).unwrap_or(0);
            let offset = MADE.fetch_add(1, Ordering::Relaxed) % 16 * (line / size);
            (data, aligned + offset)
        });
        let mut buffer = Self { data, start };
        if cfg!(any(test, debug_assertions)) {
            buffer.fill(T::SPOILED);
        }
        buffer
    }

    /// A buffer that holds this value in each place.
    pub fn filled(value: T) -> Self {
        let mut buffer = Self::new();
        buffer.fill(value);
        buffer
    }

    /// A copy of these items, which must number T::LEN.
    pub fn copied(items: &[T]) -> Self {
        let mut buffer = Self::new();
        buffer.copy_from_slice(items);
        buffer
    }
}

impl<T: Pooled> Deref for Buffer<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.data[self.start..self.start + T::LEN]
    }
}

impl<T: Pooled> DerefMut for Buffer<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.data[self.start..self.start + T::LEN]
    }
}

impl<T: Pooled> Clone for Buffer<T> {
    fn clone(&self) -> Self {
        Self::copied(self)
    }
}

impl<T: Pooled> Drop for Buffer<T> {
    fn drop(&mut self) {
        let data = std::mem::take(&mut self.data);
        T::pool().lock().unwrap_or_else(|e| e.into_inner()).push((data, self.start));
    }
}

/// A limb: the residues of an element of the main ring modulo one prime.
pub type Limb = Buffer<u32>;

/// A list of limbs, one for each prime of a level and perhaps some special primes.
#[derive(Clone, Default)]
pub struct Limbs(Vec<Limb>);

impl Limbs {
    /// This many limbs whose words are unknown.
    pub fn new(count: usize) -> Self {
        Self((0..count).map(|_| Limb::new()).collect())
    }

    pub fn zeros(count: usize) -> Self {
        Self((0..count).map(|_| Limb::filled(0)).collect())
    }

    /// The limbs of words that lie limb after limb.
    pub fn from_words(words: &[u32]) -> Self {
        assert!(words.len().is_multiple_of(DEGREE));
        Self(words.chunks(DEGREE).map(Limb::copied).collect())
    }

    /// All words, limb after limb.
    #[cfg(test)]
    pub fn to_vec(&self) -> Vec<u32> {
        let mut out = Vec::with_capacity(self.len() * DEGREE);
        self.0.iter().for_each(|limb| out.extend_from_slice(limb));
        out
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &[u32]> {
        self.0.iter().map(|limb| &limb[..])
    }

    pub fn iter_mut(&mut self) -> impl ExactSizeIterator<Item = &mut [u32]> {
        self.0.iter_mut().map(|limb| &mut limb[..])
    }

    /// The limbs as slices, for calls that take lists.
    pub fn slices(&self) -> Vec<&[u32]> {
        self.iter().collect()
    }

    pub fn slices_mut(&mut self) -> Vec<&mut [u32]> {
        self.iter_mut().collect()
    }

    /// Takes the limbs from this place on, with no copy.
    pub fn split_off(&mut self, at: usize) -> Self {
        Self(self.0.split_off(at))
    }

    /// Adds the limbs of another list after these.
    pub fn append(&mut self, other: Self) {
        self.0.extend(other.0)
    }
}

impl std::ops::Index<usize> for Limbs {
    type Output = [u32];

    fn index(&self, i: usize) -> &[u32] {
        &self.0[i]
    }
}

impl std::ops::IndexMut<usize> for Limbs {
    fn index_mut(&mut self, i: usize) -> &mut [u32] {
        &mut self.0[i]
    }
}

impl PartialEq for Limbs {
    fn eq(&self, other: &Self) -> bool {
        self.iter().eq(other.iter())
    }
}

thread_local! {
    /// Limbs that stay with a thread, so that its cache holds them.
    static SCRATCH: Cell<Limbs> = Cell::default();
}

/// Runs work on limbs of this thread whose words are unknown.
pub fn with_scratch<const COUNT: usize>(work: impl FnOnce([&mut [u32]; COUNT])) {
    let mut limbs = SCRATCH.take();
    limbs.0.extend((limbs.len()..COUNT).map(|_| Limb::new()));
    let mut each = limbs.iter_mut();
    work(std::array::from_fn(|_| each.next().expect("the list has grown")));
    drop(each);
    SCRATCH.set(limbs);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn limbs_start_on_cache_lines_and_keep_their_words() {
        let words: Vec<u32> = (0..3 * DEGREE as u32).collect();
        let mut limbs = Limbs::from_words(&words);
        assert!(limbs.iter().all(|limb| (limb.as_ptr() as usize).is_multiple_of(64) && limb.len() == DEGREE));
        assert!(limbs.to_vec() == words && limbs.clone() == limbs);
        let top = limbs.split_off(2);
        assert!(limbs.len() == 2 && top[0] == words[2 * DEGREE..] && top != limbs);
        assert!(Limbs::zeros(4).to_vec() == vec![0; 4 * DEGREE]);
    }

    #[test]
    fn a_buffer_from_the_pool_has_lost_its_words_in_tests() {
        for _ in 0..40 {
            let mut limbs = Limbs::new(3);
            assert!(limbs.iter().all(|limb| limb.iter().all(|&x| x == u32::MAX)));
            limbs.iter_mut().for_each(|limb| limb.fill(5));
        }
    }
}
