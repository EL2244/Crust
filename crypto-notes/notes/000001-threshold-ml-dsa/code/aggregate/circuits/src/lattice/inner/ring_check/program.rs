//! The clear items and the program of the ring check's equations (aggregate-inner-proof.md, section 5), which
//! the recorder turns into the rows of the arithmetic table.

use super::*;
use crate::lattice::fq::*;
use crate::lattice::inner::recorder::Rec;
use crate::lattice::inner::terms::*;

mod any_keys;
mod equations;
mod sums;
#[cfg(feature = "module")]
#[path = "program/weights_module.rs"]
mod weights;
#[cfg(not(feature = "module"))]
#[path = "program/weights_ring.rs"]
mod weights;
pub use any_keys::*;
pub use equations::*;
use sums::*;

/// The kind of a clear item.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A ChalF draw, nine words.
    Chal,
    /// A value that the prover sends, five words.
    Read,
    /// An opened row of the key table.
    Opened,
    /// A bit of s, in word 0 of five.
    Stmt,
}
/// The clear items of a half, each with its kind and words, in the transcript's order.
#[derive(Clone, Default)]
pub struct Clear {
    /// The items.
    pub items: Vec<(Kind, Vec<u64>)>,
}
/// The kinds and offsets in CLEAR of the items not yet taken.
struct Cur {
    it: std::vec::IntoIter<(Kind, usize)>,
}
impl Cur {
    /// The items of cl, at the offsets that clear_layout gives them.
    fn new(cl: &Clear) -> Self {
        let at = crate::lattice::inner::recorder::clear_layout(&cl.items).1;
        Self { it: cl.items.iter().map(|x| x.0).zip(at).collect::<Vec<_>>().into_iter() }
    }
    /// The offset of the next item, which must be of kind k.
    fn next(&mut self, k: Kind) -> usize {
        let (kind, at) = self.it.next().expect("clear words end early");
        assert_eq!(kind, k, "a clear item of another kind");
        at
    }
}
/// X^v in F.
pub(crate) fn xpow(v: usize) -> F {
    let mut x = F::ZERO;
    x.0[v] = 1;
    x
}
