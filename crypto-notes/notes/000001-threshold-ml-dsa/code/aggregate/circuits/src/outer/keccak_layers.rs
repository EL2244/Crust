//! Keccak by layers (aggregate-proof-system.md, section 7.1): what one layer hands to the next.
//!
//! A front row is `(u, j, bk)`. Its *kind* is `4 j + class`, with class 1 for calls, 2 for ANDs and 3 for
//! free words. Class 0 holds no bank. It stays so that a circuit weighs the lanes below the capacity and the
//! capacity lanes apart, as the pinned tables do.
use super::layout::Layout;
use crate::outer::field::*;

/// Where a carried word comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Src {
    /// A column of the row's instance.
    Col(u8),
    /// A constant.
    Const(u64),
}
/// A word outside a layer's state, carried down to the linear check.
#[derive(Clone, Debug)]
pub struct Carried<V> {
    /// The kind of the rows that hold it.
    pub kind: u8,
    /// The word.
    pub src: Src,
    /// Its coefficient, before scaling.
    pub cc: V,
    /// The layer that made it. Words of one origin are scaled together.
    pub origin: u8,
}
/// The claim that the last layer hands to the linear check.
#[derive(Clone, Debug)]
pub struct LayerClaim<V> {
    /// `g_l` for the 25 lanes.
    pub gam: Vec<V>,
    /// The point on the bit `z`.
    pub rz: Vec<V>,
    /// The point on the front row, indexed by its bits.
    pub rho: Vec<V>,
    /// The carried words.
    pub carried: Vec<Carried<V>>,
    /// The factor of each origin.
    pub scale: Vec<V>,
    /// The value claimed.
    pub claim: V,
}
/// The claim of a lower layer as its prover takes it.
#[derive(Clone, Debug)]
pub struct Form {
    /// The weight of bit `z` of lane `l`, at `64 l + z`.
    pub w: Vec<E>,
    /// The weight of bit `z` of a carried word.
    pub lam: Vec<E>,
    /// By kind, the carried columns with their coefficients.
    pub cols: Vec<Vec<(u8, E)>>,
    /// By kind, the carried constants with their coefficients.
    pub consts: Vec<Vec<(u64, E)>>,
    /// The point on the front row.
    pub rho: Vec<E>,
    /// The value claimed.
    pub claim: E,
}
/// What the prover of a layer leaves.
#[derive(Clone, Debug)]
pub struct Out {
    /// The point on `z`.
    pub rz: Vec<E>,
    /// The point on `y`.
    pub ry: Vec<E>,
    /// The point on the front row, indexed by its bits.
    pub rt: Vec<E>,
    /// `B_0` to `B_4`.
    pub b: [E; 5],
    /// `w_0` to `w_4`.
    pub wx: [E; 5],
    /// The claim after the last round.
    pub claim: E,
}
/// The kind of the rows of bank `b` in half `j`.
pub fn kind(lay: &Layout, j: usize, b: usize) -> usize {
    let cls = if b < lay.nb {
        1
    } else if b < lay.nb + lay.na {
        2
    } else {
        3
    };
    kind_of(j, cls)
}
/// The number of kinds.
pub const KINDS: usize = 8;
/// The kind of a half and a class.
pub const fn kind_of(j: usize, cls: usize) -> usize {
    4 * j + cls
}
/// The half of a kind.
pub const fn kind_j(kind: usize) -> usize {
    kind >> 2
}
/// The class of a kind.
pub const fn kind_cls(kind: usize) -> usize {
    kind & 3
}

#[cfg(all(feature = "wide", not(feature = "small")))]
pub use weights::verify;
/// The six layers and the linear check together.
pub mod front {
    use super::super::layout::Layout;
    #[cfg(all(feature = "wide", not(feature = "small")))]
    use super::super::ledger::Ledger;
    #[cfg(all(feature = "wide", not(feature = "small")))]
    use super::super::linear_check;
    use crate::outer::field::ED;

    /// Their round errors. `small` says that they run over a smaller field, with nonces.
    #[cfg(all(feature = "wide", not(feature = "small")))]
    pub fn ledger_slices(lay: &Layout, l: &mut Ledger, small: bool) {
        super::weights::ledger_in(lay, l, small);
        linear_check::ledger_slices(lay, l, small)
    }
    /// Words of the proof that they read, without nonces.
    pub fn words(lay: &Layout) -> usize {
        ED * (super::weights::elements(lay) + 2 * (6 + lay.lb_front()) + 64)
    }
}

pub mod weights;
