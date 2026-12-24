//! What a run holds: points and values of wires, and public vectors.
use crate::Abort;
use crate::fp;
use crate::fp::P;
use crate::fq::F;
use crate::k::K;
use crate::lam::Lam;
use crate::large;
use crate::prime;
use crate::prime::Six;
use crate::program::Public;
use crate::program::Ring;
use crate::program::Wire;
use crate::wire;
use mldsa::Q;
use zeroize::Zeroize;

/// A vector. Points of bits take m planes of words, and values of bits one plane. Bits past the last lane are zero.
pub enum Data {
    /// Not there.
    None,
    /// Bits.
    Words(Vec<u64>),
    /// Residues modulo q or p, or values of a cut reply.
    Residues(Vec<u32>),
    /// Elements of K.
    K(Vec<K>),
    /// Elements of F.
    F(Vec<F>),
    /// Values modulo 2^n (m planes for points, one for public values), or residues modulo P.
    Wide(Vec<u64>),
    /// Elements of the check ring over 2^n.
    L(Vec<Lam>),
    /// Elements of the check ring over P.
    Six(Vec<Six>),
    /// Elements of the field of p^26 elements.
    P(Vec<P>),
    /// Elements of the check ring of the large prime.
    Large(Vec<large::Six>),
}

impl Drop for Data {
    fn drop(&mut self) {
        match self {
            Data::None => {
                #[cfg(not(lean))]
                self.fill();
            }
            Data::Words(x) => x.zeroize(),
            Data::Residues(x) => x.zeroize(),
            Data::K(x) => x.zeroize(),
            Data::F(x) => x.zeroize(),
            Data::Wide(x) => x.zeroize(),
            Data::L(x) => x.zeroize(),
            Data::Six(x) => x.zeroize(),
            Data::P(x) => x.zeroize(),
            Data::Large(x) => x.zeroize(),
        }
    }
}

impl Zeroize for Data {
    fn zeroize(&mut self) {
        *self = Data::None;
    }
}

/// Drops all entries and then wipes their room, with the unused bytes that a copy fills from the stack.
pub(crate) fn wipe(list: &mut Vec<Data>) {
    list.clear();
    list.zeroize();
}

/// The top bit is set if a value is m or more.
pub(crate) fn over(x: &[u32], m: u32) -> u64 {
    let mut out = 0;
    for i in 0..x.len() {
        out |= !(x[i] as u64).wrapping_sub(m as u64);
    }
    out
}

/// The same for values of 64 bits and m under 2^63.
fn over_wide(x: &[u64], m: u64) -> u64 {
    let mut out = 0;
    for i in 0..x.len() {
        out |= x[i] | !x[i].wrapping_sub(m);
    }
    out
}

/// The same for the coefficients of elements of F.
pub(crate) fn over_f(x: &[F]) -> u64 {
    let mut out = 0;
    for i in 0..x.len() {
        out |= over(&x[i].0, Q);
    }
    out
}

/// The same for elements of the field of p^26 elements.
pub(crate) fn over_p(x: &[P]) -> u64 {
    let mut out = 0;
    for i in 0..x.len() {
        out |= over(&x[i].0, fp::MOD);
    }
    out
}

impl Data {
    /// Writes an empty vector over the unused bytes of None, which a copy fills from the stack.
    #[cfg(not(lean))]
    fn fill(&mut self) {
        core::mem::forget(core::mem::replace(self, Data::Words(Vec::new())));
        core::hint::black_box(self);
    }

    /// The vector, which a caller gives for this ring. It panics on a residue that is not under its modulus, since a
    /// pad does not hide it. The verdict alone is opened.
    pub(crate) fn reduced(self, ring: Ring) -> Data {
        let out = match &self {
            Data::Residues(x) => over(x, if ring == Ring::Short { fp::MOD } else { Q }),
            Data::F(x) => over_f(x),
            Data::P(x) => over_p(x),
            Data::Wide(x) => over_wide(x, if ring == Ring::P { prime::P } else { large::P }),
            _ => 0,
        };
        assert!(ct::open(out >> 63) == 0);
        self
    }

    /// A public vector of count values, from exactly their bytes.
    pub fn decode(ring: Ring, count: usize, b: &[u8]) -> Result<Data, Abort> {
        if b.len() != ring.bytes(count) {
            return Err(Abort::Malformed);
        }
        match ring {
            Ring::Bit => Ok(Data::Words(wire::take_bits(b, count)?)),
            Ring::Residue => Ok(Data::Residues(wire::take_residues(b, count)?)),
            Ring::K => {
                let mut out = Vec::with_capacity(count);
                for i in 0..count {
                    out.push(K::decode(&b[32 * i..32 * (i + 1)]));
                }
                Ok(Data::K(out))
            }
            Ring::F => {
                let mut out = Vec::with_capacity(count);
                for i in 0..count {
                    out.push(wire::take_f(&b[32 * i..32 * (i + 1)])?);
                }
                Ok(Data::F(out))
            }
            Ring::Z(n) => Ok(Data::Wide(wire::take_wide(b, count, n)?)),
            Ring::L(n) => {
                let (all, mut out) = (wire::take_wide(b, 256 * count, n)?, vec![Lam::ZERO; count]);
                for i in 0..count {
                    out[i].0.copy_from_slice(&all[256 * i..256 * (i + 1)]);
                }
                Ok(Data::L(out))
            }
            Ring::P => Ok(Data::Wide(prime::take(b, count)?)),
            Ring::Six => Ok(Data::Six(prime::elements(&prime::take_ring(b, true, count)?))),
            Ring::Short => Ok(Data::Residues(fp::take(b, count)?)),
            Ring::P26 => Ok(Data::P(fp::elements(&fp::take(b, fp::DEGREE * count)?))),
            Ring::Large => Ok(Data::Wide(large::take(b, count)?)),
            Ring::Large6 => Ok(Data::Large(large::elements(&large::take(b, 6 * count)?))),
        }
    }

    /// Whether the vector is there.
    pub fn is_some(&self) -> bool {
        !matches!(self, Data::None)
    }

    /// The words, or none.
    pub fn words(&self) -> &[u64] {
        if let Data::Words(x) = self { x } else { Default::default() }
    }

    /// The residues, or none.
    pub fn residues(&self) -> &[u32] {
        if let Data::Residues(x) = self { x } else { Default::default() }
    }

    /// The elements of K, or none.
    pub fn k(&self) -> &[K] {
        if let Data::K(x) = self { x } else { Default::default() }
    }

    /// The values modulo 2^n or P, or none.
    pub fn wide(&self) -> &[u64] {
        if let Data::Wide(x) = self { x } else { Default::default() }
    }

    /// The elements of the check ring, or none.
    pub fn l(&self) -> &[Lam] {
        if let Data::L(x) = self { x } else { Default::default() }
    }

    /// The elements of the field of p^26 elements, or none.
    pub fn p(&self) -> &[P] {
        if let Data::P(x) = self { x } else { Default::default() }
    }

    /// The elements of the check ring of the large prime, or none.
    pub fn large(&self) -> &[large::Six] {
        if let Data::Large(x) = self { x } else { Default::default() }
    }

    /// The elements of the check ring over P, or none.
    pub fn six(&self) -> &[Six] {
        if let Data::Six(x) = self { x } else { Default::default() }
    }

    /// The elements of F, or none.
    pub fn f(&self) -> &[F] {
        if let Data::F(x) = self { x } else { Default::default() }
    }
}

/// The vectors of one party, by the numbers of the plan.
pub struct Store {
    /// Points of wires.
    pub points: Vec<Data>,
    /// Values of the wires that this party knows.
    pub values: Vec<Data>,
    /// Public vectors.
    pub publics: Vec<Data>,
    /// What was handed in for a place (notes, terms, points of a form), and later its private reply.
    pub handed: Vec<Data>,
    /// The points of the stars that were sent, by both of their wires.
    pub stars: Vec<((Wire, Wire), Data)>,
}

impl Drop for Store {
    fn drop(&mut self) {
        wipe(&mut self.points);
        wipe(&mut self.values);
        wipe(&mut self.publics);
        wipe(&mut self.handed);
    }
}

impl Store {
    /// The points of a wire.
    pub fn point(&self, w: Wire) -> &Data {
        &self.points[w.0]
    }

    /// The values of a wire.
    pub fn value(&self, w: Wire) -> &Data {
        &self.values[w.0]
    }

    /// The points of the star on these wires, or none.
    pub fn star(&self, wires: (Wire, Wire)) -> &[u64] {
        let mut out: &[u64] = Default::default();
        for i in 0..self.stars.len() {
            if self.stars[i].0 == wires {
                out = self.stars[i].1.wide();
            }
        }
        out
    }

    /// A public vector.
    pub fn public(&self, p: Public) -> &Data {
        &self.publics[p.0]
    }
}
