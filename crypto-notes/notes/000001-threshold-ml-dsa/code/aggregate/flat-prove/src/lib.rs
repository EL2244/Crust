//! The prover of flat aggregates: it builds the objects of moraine-flat.md, sections 3 and 4, and of section 8.
//! Proving is not trusted. The calls that make the verifier's tables are: `boolean::slot_circuit` and
//! `tables::slot_tables`.
//! It shares the statement, the fields and the maps of the crate flat-verify, and it mirrors its modules.
//! Feature gf128 builds the whole forms at category 1 alone, and feature gf192 the registered form alone.
#![allow(unsafe_code, reason = "vector kernels")]

pub mod boolean;
#[cfg(not(feature = "gf192"))]
pub mod held;
#[cfg(not(feature = "gf128"))]
pub mod ledger;
pub mod link;
#[cfg(not(feature = "gf128"))]
pub mod opening;
pub mod primes;
#[cfg(not(feature = "gf128"))]
pub mod registered;
pub mod tables;
pub mod writer;

/// The prover over held keys, for the whole and half forms.
#[cfg(not(feature = "gf192"))]
pub use held::Prover;
/// The votes that a call of `Aggregate` takes.
#[cfg(not(feature = "gf192"))]
pub use held::Votes;

use engine::boolean::circuit::Witness;
use flat_verify::Refused;
use flat_verify::Res;
use flat_verify::object;
use std::panic::AssertUnwindSafe;
use std::panic::catch_unwind;

/// Bytes of an ML-DSA-65 signature.
pub const SIGNATURE_BYTES: usize = 3309;
/// An ML-DSA-65 signature as bytes.
pub type Signature = [u8; SIGNATURE_BYTES];

/// Why no object was made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The verifier would refuse the statement.
    Statement(Refused),
    /// The vote of rank j among the set indices is refused by section 4's check or Verify_internal.
    /// It is also given when the slot circuit cannot hold the signature. Among several such votes, j is any one.
    Signature(usize),
    /// No attempt gave an object that the verifier accepts. It holds the last refusal.
    Attempts(Refused),
    /// The prover panicked, as it may when memory runs out.
    Panic,
}
impl From<Refused> for Error {
    fn from(r: Refused) -> Self {
        Self::Statement(r)
    }
}
/// Runs up to four attempts, numbered 0 to 3. Only a refusal of the object by the verifier leads to the next one.
fn attempts(checked: impl Fn(u64) -> Result<Vec<u8>, Error> + Sync) -> Result<Vec<u8>, Error> {
    let caught =
        |i| catch_unwind(AssertUnwindSafe(|| rayon::scope(|_| checked(i)))).unwrap_or(Err(Error::Panic));
    let again = |r: &Result<Vec<u8>, Error>| matches!(r, Err(Error::Attempts(_)));
    (0..3).map(caught).find(|r| !again(r)).unwrap_or_else(|| caught(3))
}
/// The bitmap of the given indices over a list of `keys` keys: bit i mod 8 of byte i / 8 marks index i.
/// Each index must be below `keys`.
#[doc(hidden)]
pub fn bitmap(keys: usize, indices: &[usize]) -> Vec<u8> {
    let mut b = vec![0; object::bitmap_bytes(keys)];
    for i in indices {
        b[i / 8] |= 1 << (i % 8)
    }
    b
}
/// The words that the slot oracle (C1) commits, with word w of slot j at (w << n) | j.
pub struct SlotOracle {
    /// All words of all slots, in the order above.
    pub words: Witness,
    /// The first word of the plane block within a slot.
    pub block_at: usize,
}
impl SlotOracle {
    /// The plane blocks of all slots, with word w of slot j at (w << n) | j.
    pub fn block(&self) -> &[u64] {
        let n = self.words.n;
        &self.words.data[self.block_at << n..][..1 << (flat_verify::planes::LOG_WORDS + n)]
    }
    /// The plane blocks of all slots, in the same order, for writing.
    pub fn block_mut(&mut self) -> &mut [u64] {
        let n = self.words.n;
        &mut self.words.data[self.block_at << n..][..1 << (flat_verify::planes::LOG_WORDS + n)]
    }
}
/// A runner that spreads jobs over the current thread pool.
pub struct Pool;
impl flat_verify::Runner for Pool {
    fn map<T: Send>(&self, jobs: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
        use rayon::prelude::*;
        (0..jobs).into_par_iter().map(&f).collect()
    }
    fn both<A: Send, B: Send>(
        &self,
        a: impl FnOnce() -> Res<A> + Send,
        b: impl FnOnce() -> Res<B> + Send,
    ) -> Res<(A, B)> {
        let (a, b) = rayon::join(a, b);
        Ok((a?, b?))
    }
    fn threads(&self) -> usize {
        rayon::current_num_threads()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn attempts_stop_at_an_object_an_error_or_a_panic() {
        let refused = || Err(Error::Attempts(Refused::Length));
        let from = |k: u64| move |i: u64| if i < k { refused() } else { Ok(vec![i as u8]) };
        assert_eq!(attempts(from(0)), Ok(vec![0]));
        assert_eq!(attempts(from(3)), Ok(vec![3]));
        assert_eq!(attempts(from(4)), refused());
        assert_eq!(
            attempts(|i| if i == 0 { Err(Error::Signature(2)) } else { Ok(vec![]) }),
            Err(Error::Signature(2))
        );
        assert_eq!(attempts(|i| if i == 0 { panic!("planted") } else { Ok(vec![]) }), Err(Error::Panic))
    }
}
