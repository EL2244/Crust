//! Hash, G, Prf and streams (moulin-core's hash), with the ways of drawing from them.
pub use moulin_core::hash::*;

use crate::error::{Abort, check};
use crate::field::Scalar;
use crate::secret::Secret;

/// The next candidate for a value of the field: the low bits of three or six bytes.
fn candidate<F: Scalar>(stream: &mut Stream) -> u64 {
    let (mut bytes, mut x) = (Secret::new([0u8; 8]), 0);
    stream.fill(&mut bytes[..(F::BITS as usize + 7) / 8]);
    for i in 0..8 {
        x |= (bytes[i] as u64) << (8 * i);
    }
    x & (u64::MAX >> (64 - F::BITS))
}

/// count uniform values by rejection, on at most 2 count + 1,024 candidates. Timing shows which candidates were
/// refused, which says nothing of the values kept.
pub fn uniform<F: Scalar>(stream: &mut Stream, count: usize) -> Result<Secret<Vec<F>>, Abort> {
    let (mut values, mut room) = (Secret::new(Vec::with_capacity(count)), 2 * count + 1_024);
    while values.len() < count && room > 0 {
        let x = candidate::<F>(stream);
        if ct::open(x < F::MODULUS) {
            values.push(F::reduce(x));
        }
        room -= 1;
    }
    check(Abort::Draw, values.len() == count)?;
    Ok(values)
}

/// Uniform draws with no bound, for tests and the plain engine.
#[cfg(any(test, feature = "testing", feature = "insecure-engine"))]
pub trait Uniform {
    /// This many uniform values.
    fn uniform<F: Scalar>(&mut self, count: usize) -> Secret<Vec<F>>;
}

#[cfg(any(test, feature = "testing", feature = "insecure-engine"))]
impl Uniform for Stream {
    fn uniform<F: Scalar>(&mut self, count: usize) -> Secret<Vec<F>> {
        let mut out = Secret::new(Vec::with_capacity(count));
        for _ in 0..count {
            out.push(self.value());
        }
        out
    }
}

/// Four words at a time from four streams side by side.
pub trait Words {
    /// The next word of each stream.
    fn four(&mut self) -> [u64; 4];
}

impl Words for Four {
    fn four(&mut self) -> [u64; 4] {
        let mut out = [0; 4];
        self.words(&mut out);
        out
    }
}
