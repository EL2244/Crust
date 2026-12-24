//! The values and terms from which the ring check's equations are written (aggregate-inner-proof.md, sections
//! 5 and 6). The equations run once, and each becomes a row of the arithmetic table that holds in both
//! halves: a constant carries its value modulo each half's prime.

use crate::lattice::fq::F;
use crate::lattice::fq::G;
use crate::lattice::fq::P2;
use crate::lattice::fq::PRIMES;
use crate::lattice::fq::Q;

/// A constant's value in each half: modulo q in half 0, then modulo q' in half 1.
pub type Two = [F; 2];
/// A constant of F_0 as a constant of both halves. A coordinate above q / 2 stands for a negative integer, so
/// that q - 1 is -1 modulo q' too.
pub fn lift(f: F) -> Two {
    [f, G(f.0.map(|x| if x > Q / 2 { P2 - (Q - x) } else { x }))]
}
/// The scalar constant whose residue modulo each prime m is f(m).
pub fn two(f: impl Fn(u64) -> u64) -> Two {
    PRIMES.map(|m| {
        let mut x = F::ZERO;
        x.0[0] = (f(m as u64) % m as u64) as u32;
        x
    })
}

/// A value of the equations: a constant, given modulo q, or the number under which the recorder keeps the
/// place of a value.
#[derive(Copy, Clone, Debug)]
pub enum Fv {
    /// A constant.
    Konst(F),
    /// The value that the recorder numbered so.
    At(u32),
}

/// A term of a row. A row's value is the sum of its terms.
#[derive(Copy, Clone, Debug)]
pub enum Term {
    /// The product a b of two values.
    Prod(Fv, Fv),
    /// k b for a constant k, given modulo q and lifted to half 1.
    Scal(F, Fv),
    /// k b for a constant k given in each half, for a constant that lift does not give.
    Two(Two, Fv),
    /// a l for a value l that is one limb of the clear items, such as a bit of s or a value of an opened row.
    /// Up to nine such terms share a cell.
    Lane(Fv, Fv),
}

/// The term -b, written as (q - 1) b, so that every exponent stays non-negative.
pub(crate) fn minus(b: Fv) -> Term {
    Term::Scal(F::from(Q - 1), b)
}
