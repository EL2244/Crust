//! The check rings with their small fields, on opened values.
use crate::Set;
use crate::check::Big;
use crate::firm::pads::Class;
use crate::fp;
use crate::fp::P;
use crate::fq;
use crate::fq::F;
use crate::gr;
use crate::k::K;
use crate::keys::Terms;
use crate::lam;
use crate::lam::Lam;
use crate::program::Ring;
use crate::program::members;
use crate::small::Small;
use crate::store::Data;
use crate::wire;
use mldsa::Q;
use mldsa::keccak::Stream;
use mldsa::ring;

/// A small value: an element of the Galois ring, or else its first entry alone.
pub type Pt = gr::Element;

/// The bits of the check ring over 2^n of a batch.
pub const BITS: usize = 22;

/// A number as a small value.
pub fn pt(a: u32) -> Pt {
    [a as u64, 0, 0, 0, 0, 0, 0, 0]
}

/// The n of values modulo 2^n.
pub fn width(ring: Ring) -> Option<usize> {
    if let Ring::Z(n) = ring { Some(n) } else { None }
}

fn slots(terms: &Terms) -> usize {
    terms.slots
}

/// The ring of the points of small values: E, residues modulo q or p, or the Galois ring.
#[derive(Clone, Copy)]
pub struct Base {
    pub class: Class,
    pub e: Small,
}

impl Base {
    pub fn of(terms: &Terms, ring: Ring) -> Base {
        Base { class: crate::program::firm::class(ring), e: terms.small() }
    }

    /// The low n bits of each coordinate in the Galois ring. Other values stay.
    pub fn cut(self, mut a: Pt, n: usize) -> Pt {
        for c in 0..if self.class == Class::Wide { 8 } else { 0 } {
            a[c] &= gr::mask(n);
        }
        a
    }

    pub fn add(self, a: Pt, b: Pt) -> Pt {
        self.sub(a, self.sub([0; 8], b))
    }

    pub fn sub(self, a: Pt, b: Pt) -> Pt {
        let (x, y) = (a[0] as u32, b[0] as u32);
        match self.class {
            Class::Bits => pt(x ^ y),
            Class::Long => pt(ring::sub(x, y)),
            Class::Wide => self.cut(gr::sub(&a, &b), BITS),
            _ => pt(fp::sub(x, y)),
        }
    }

    pub fn mul(self, a: Pt, b: Pt) -> Pt {
        let (x, y) = (a[0] as u32, b[0] as u32);
        match self.class {
            Class::Bits => pt(self.e.mul(x as u8, y as u8) as u32),
            Class::Long => pt(ring::mul(x, y)),
            Class::Wide => self.cut(gr::mul(self.e, &a, &b), BITS),
            _ => pt(fp::mul(x, y)),
        }
    }

    pub fn inverse(self, a: Pt) -> Pt {
        let x = a[0] as u32;
        match self.class {
            Class::Bits => pt(self.e.inverse(x as u8) as u32),
            Class::Long => pt(fq::inverse(x)),
            Class::Wide => self.cut(gr::inverse(self.e, &a), BITS),
            _ => pt(fp::inverse(x)),
        }
    }

    /// The point of a holder.
    pub fn holder(self, j: usize) -> Pt {
        if self.class == Class::Wide { gr::lift(j as u8 + 1) } else { pt(j as u32 + 1) }
    }

    /// The point of a slot.
    pub fn slot(self, terms: &Terms, s: usize) -> Pt {
        match self.class {
            Class::Bits => pt(terms.slot(s) as u32),
            Class::Wide => gr::lift(terms.slot(s)),
            _ => self.sub([0; 8], pt(s as u32)),
        }
    }

    /// z^b.
    pub fn power(self, b: usize) -> Pt {
        if self.class == Class::Wide { gr::lift(1 << b) } else { pt(1 << b) }
    }

    /// Coordinate b of a point of bits or modulo 2^n, or a residue.
    pub fn coordinate(self, a: Pt, b: usize, n: usize) -> u64 {
        match self.class {
            Class::Bits => (a[0] >> b) & 1,
            Class::Wide => a[b] & gr::mask(n),
            _ => a[0],
        }
    }

    /// The weight of holder j among a panel at a point.
    pub fn weight(self, panel: Set, j: usize, at: Pt) -> Pt {
        let (all, mut above, mut below) = (members(panel), pt(1), pt(1));
        for i in 0..all.len() {
            if all[i] != j {
                above = self.mul(above, self.sub(at, self.holder(all[i])));
                below = self.mul(below, self.sub(self.holder(j), self.holder(all[i])));
            }
        }
        self.mul(above, self.inverse(below))
    }

    /// Bytes of a value in a claim.
    pub fn bytes(self) -> usize {
        match self.class {
            Class::Bits => 1,
            Class::Long => 3,
            Class::Wide => 3 * self.e.m,
            _ => 2,
        }
    }

    pub fn put(self, a: Pt, out: &mut Vec<u8>) {
        let (parts, a) = (if self.class == Class::Wide { self.e.m } else { 1 }, self.cut(a, BITS));
        for c in 0..parts {
            out.extend_from_slice(&a[c].to_le_bytes()[..self.bytes() / parts]);
        }
    }

    /// From its bytes, if it lies in the ring.
    pub fn take(self, b: &[u8]) -> Option<Pt> {
        let (mut out, end) = ([0; 8], [1 << self.e.m, Q, fp::MOD, 1 << BITS][self.class as usize]);
        let mut good = true;
        for i in 0..b.len() {
            out[i / 3] |= (b[i] as u64) << (8 * (i % 3));
        }
        for c in 0..8 {
            good &= out[c] < end as u64;
        }
        if good { Some(out) } else { None }
    }

    /// Lane i of a vector of points or of public values.
    pub fn lane(self, data: &Data, count: usize, i: usize) -> Pt {
        let mut out = [0; 8];
        if self.class == Class::Wide {
            for c in 0..data.wide().len() / count {
                out[c] = data.wide()[c * count + i];
            }
            return self.cut(out, BITS);
        }
        if self.class != Class::Bits {
            return pt(data.residues()[i]);
        }
        let (words, each) = (data.words(), count.div_ceil(64));
        for c in 0..words.len() / each {
            out[0] |= ((words[c * each + i / 64] >> (i % 64)) & 1) << c;
        }
        out
    }
}

/// A check ring.
pub trait Whole: Big {
    const RING: Ring;
    const SMALL: Ring;
    /// The image of a small value.
    fn small(base: Base, a: Pt) -> Self;
    fn same(&self, b: &Self) -> bool;
    fn is_zero(&self) -> bool {
        self.same(&Self::default())
    }
    /// The element of the basis along which lane i of a group lies.
    fn power(i: usize) -> Self;
    /// The element whose coefficients are these residues.
    fn along(values: &[u32]) -> Self;
    fn coin(s: &mut Stream) -> Self;
    fn put(&self, out: &mut Vec<u8>);
    fn take(b: &[u8]) -> Option<Self>;
    /// The sum of the factors times the lanes of small values from first on.
    fn lanes(base: Base, data: &Data, count: usize, first: usize, factors: &[Self]) -> Self;
    /// The lanes from..to, which lie in one group, along the basis.
    fn group(base: Base, data: &Data, count: usize, from: usize, to: usize) -> Self;
}

/// The sum of the factors at the bits that are set, from bit first of a plane on.
fn chosen(plane: &[u64], first: usize, factors: &[K]) -> K {
    let (mut sum, mut done) = (K::ZERO, 0);
    while done < factors.len() {
        let len = if factors.len() - done < 64 { factors.len() - done } else { 64 };
        let mut bits = crate::terms::dot::take(plane, first + done, len);
        while bits != 0 {
            sum = sum.plus(&factors[done + bits.trailing_zeros() as usize]);
            bits &= bits - 1;
        }
        done += len;
    }
    sum
}

impl Whole for K {
    const RING: Ring = Ring::K;
    const SMALL: Ring = Ring::Bit;

    fn small(base: Base, a: Pt) -> K {
        K::embed(base.e, a[0] as u8)
    }

    fn same(&self, b: &K) -> bool {
        self == b
    }

    fn power(i: usize) -> K {
        let mut out = K::ZERO;
        out.0[i / 64] = 1 << (i % 64);
        out
    }

    fn along(_: &[u32]) -> K {
        K::ZERO
    }

    fn coin(s: &mut Stream) -> K {
        K::draw(s)
    }

    fn put(&self, out: &mut Vec<u8>) {
        self.encode(out);
    }

    fn take(b: &[u8]) -> Option<K> {
        Some(K::decode(b))
    }

    fn lanes(base: Base, data: &Data, count: usize, first: usize, factors: &[K]) -> K {
        let (words, each, mut sums) = (data.words(), count.div_ceil(64), [K::ZERO; 8]);
        for c in 0..words.len() / each {
            sums[c] = chosen(&words[c * each..(c + 1) * each], first, factors);
        }
        K::dot(&K::powers(base.e), &sums)
    }

    fn group(base: Base, data: &Data, count: usize, from: usize, to: usize) -> K {
        let (words, each, mut parts) = (data.words(), count.div_ceil(64), [K::ZERO; 8]);
        for c in 0..words.len() / each {
            wire::copy_bits(&mut parts[c].0, from % 256, &words[c * each..(c + 1) * each], from, to - from);
        }
        K::dot(&K::powers(base.e), &parts)
    }
}

impl Whole for F {
    const RING: Ring = Ring::F;
    const SMALL: Ring = Ring::Residue;

    fn small(_: Base, a: Pt) -> F {
        F::embed(a[0] as u32)
    }

    fn same(&self, b: &F) -> bool {
        self == b
    }

    fn power(i: usize) -> F {
        let mut out = F::ZERO;
        out.0[i] = 1;
        out
    }

    fn along(values: &[u32]) -> F {
        let mut out = F::ZERO;
        out.0[..values.len()].copy_from_slice(values);
        out
    }

    fn coin(s: &mut Stream) -> F {
        F::draw(s)
    }

    fn put(&self, out: &mut Vec<u8>) {
        wire::put_f(out, self);
    }

    fn take(b: &[u8]) -> Option<F> {
        wire::take_f(b).ok()
    }

    fn lanes(_: Base, data: &Data, _: usize, first: usize, factors: &[F]) -> F {
        let (values, mut out) = (data.residues(), F::ZERO);
        for i in 0..factors.len() {
            out = out.plus(&factors[i].scale(values[first + i]));
        }
        out
    }

    fn group(_: Base, data: &Data, _: usize, from: usize, to: usize) -> F {
        let (mut out, at) = (F::ZERO, from % fq::DEGREE);
        out.0[at..at + to - from].copy_from_slice(&data.residues()[from..to]);
        out
    }
}

impl Whole for P {
    const RING: Ring = Ring::P26;
    const SMALL: Ring = Ring::Short;

    fn small(_: Base, a: Pt) -> P {
        P::embed(a[0] as u32)
    }

    fn same(&self, b: &P) -> bool {
        self == b
    }

    fn power(i: usize) -> P {
        let mut out = P::ZERO;
        out.0[i] = 1;
        out
    }

    fn along(values: &[u32]) -> P {
        let mut out = P::ZERO;
        out.0[..values.len()].copy_from_slice(values);
        out
    }

    fn coin(s: &mut Stream) -> P {
        P::draw(s)
    }

    fn put(&self, out: &mut Vec<u8>) {
        wire::put_values(out, &self.0, 10);
    }

    fn take(b: &[u8]) -> Option<P> {
        match fp::take(b, fp::DEGREE) {
            Ok(values) => Some(P::along(&values)),
            Err(_) => None,
        }
    }

    fn lanes(_: Base, data: &Data, _: usize, first: usize, factors: &[P]) -> P {
        let (values, mut out) = (data.residues(), P::ZERO);
        for i in 0..factors.len() {
            out = out.plus(&factors[i].scale(values[first + i]));
        }
        out
    }

    fn group(_: Base, data: &Data, _: usize, from: usize, to: usize) -> P {
        let (mut out, at) = (P::ZERO, from % fp::DEGREE);
        out.0[at..at + to - from].copy_from_slice(&data.residues()[from..to]);
        out
    }
}

impl Whole for Lam {
    const RING: Ring = Ring::L(BITS);
    const SMALL: Ring = Ring::Z(BITS);

    fn small(base: Base, a: Pt) -> Lam {
        let mut out = Lam::ZERO;
        out.0[0] = a[0];
        if a[1..] == [0; 7] { out } else { Lam::embed(&Lam::basis(base.e), &a, 32) }
    }

    fn same(&self, b: &Lam) -> bool {
        Lam::minus(self, b, BITS).0 == [0; 256]
    }

    fn power(i: usize) -> Lam {
        let mut out = Lam::ZERO;
        out.0[i] = 1;
        out
    }

    fn along(values: &[u32]) -> Lam {
        let mut out = [0; 256];
        for i in 0..values.len() {
            out[i] = values[i] as u64;
        }
        Lam(out)
    }

    fn coin(s: &mut Stream) -> Lam {
        Lam::draw(s, BITS)
    }

    fn put(&self, out: &mut Vec<u8>) {
        wire::put_wide(out, &self.0, BITS);
    }

    fn take(b: &[u8]) -> Option<Lam> {
        let mut out = Lam::ZERO;
        out.0.copy_from_slice(&wire::take_wide(b, 256, BITS).ok()?);
        Some(out)
    }

    fn lanes(base: Base, data: &Data, count: usize, first: usize, factors: &[Lam]) -> Lam {
        let (x, mut sums) = (data.wide(), vec![Lam::ZERO; base.e.m]);
        for c in 0..x.len() / count {
            for i in 0..factors.len() {
                lam::add_scaled(&mut sums[c].0, &factors[i].0, x[c * count + first + i]);
            }
        }
        <Lam as crate::check::Whole>::dot(&Lam::basis(base.e), &sums)
    }

    fn group(base: Base, data: &Data, count: usize, from: usize, to: usize) -> Lam {
        let (x, mut parts) = (data.wide(), vec![Lam::ZERO; base.e.m]);
        for c in 0..x.len() / count {
            parts[c].0[from % 256..][..to - from].copy_from_slice(&x[c * count + from..c * count + to]);
        }
        <Lam as crate::check::Whole>::dot(&Lam::basis(base.e), &parts)
    }
}

/// The tests on points of one polynomial of degree f among the preparers.
pub struct Curve<T> {
    f: usize,
    /// For each holder after the first f + 1, the weights of these at its point.
    rest: Vec<Vec<T>>,
    /// The same for each slot.
    slots: Vec<Vec<T>>,
}

/// The weights of holder j over a panel at all slots.
pub fn at_slots<T: Whole>(terms: &Terms, panel: Set, j: usize) -> Vec<T> {
    let (base, mut row) = (Base::of(terms, T::RING), Vec::new());
    for s in 0..slots(terms) {
        row.push(T::small(base, base.weight(panel, j, base.slot(terms, s))));
    }
    row
}

/// The weights of the members of a panel at a point.
fn weights<T: Whole>(base: Base, panel: Set, list: &[usize], at: Pt) -> Vec<T> {
    let mut row = Vec::with_capacity(list.len());
    for i in 0..list.len() {
        row.push(T::small(base, base.weight(panel, list[i], at)));
    }
    row
}

/// The same at each slot.
fn to_slots<T: Whole>(terms: &Terms, base: Base, panel: Set, list: &[usize]) -> Vec<Vec<T>> {
    let mut out = Vec::new();
    for s in 0..slots(terms) {
        out.push(weights(base, panel, list, base.slot(terms, s)));
    }
    out
}

/// The set of these holders.
pub fn set_of(list: &[usize]) -> Set {
    let mut out = 0;
    for i in 0..list.len() {
        out |= 1 << list[i];
    }
    out
}

impl<T: Whole> Curve<T> {
    pub fn new(terms: &Terms, holders: Set) -> Curve<T> {
        let (base, all, f) = (Base::of(terms, T::RING), members(holders), terms.f);
        let (first, mut rest) = (set_of(&all[..f + 1]), Vec::new());
        for k in f + 1..all.len() {
            rest.push(weights(base, first, &all[..f + 1], base.holder(all[k])));
        }
        Curve { f, rest, slots: to_slots(terms, base, first, &all[..f + 1]) }
    }

    /// Tests the first count points alone.
    pub fn among(&mut self, count: usize) {
        self.rest.truncate(count.saturating_sub(self.f + 1));
    }

    /// Whether the points, by rank, fit.
    pub fn fits(&self, points: &[T]) -> bool {
        let mut good = true;
        for k in 0..self.rest.len() {
            good &= T::dot(&self.rest[k], &points[..self.f + 1]).same(&points[self.f + 1 + k]);
        }
        good
    }

    /// The value in a slot of points that fit.
    pub fn value(&self, points: &[T], slot: usize) -> T {
        T::dot(&self.slots[slot], &points[..self.f + 1])
    }
}

/// Reads numbers and values from a message, and notes a fault. The caller must give the same message to each call: the
/// reader keeps only its place, and a shorter message panics.
pub struct Reader {
    at: usize,
    pub good: bool,
}

impl Reader {
    pub fn new() -> Reader {
        Reader { at: 0, good: true }
    }

    /// The next bytes, or none if the message has ended.
    pub fn take<'a>(&mut self, bytes: &'a [u8], len: usize) -> &'a [u8] {
        if bytes.len() - self.at < len {
            self.good = false;
            return Default::default();
        }
        self.at += len;
        &bytes[self.at - len..self.at]
    }

    pub fn number(&mut self, bytes: &[u8]) -> usize {
        let (b, mut x) = (self.take(bytes, 4), [0u8; 4]);
        x[..b.len()].copy_from_slice(b);
        u32::from_le_bytes(x) as usize
    }

    pub fn small(&mut self, bytes: &[u8], base: Base) -> Pt {
        let x = base.take(self.take(bytes, base.bytes()));
        self.good &= x.is_some();
        x.unwrap_or([0; 8])
    }

    pub fn whole<T: Whole>(&mut self, bytes: &[u8]) -> T {
        let b = self.take(bytes, T::RING.bytes(1));
        let x = if self.good { T::take(b) } else { None };
        self.good &= x.is_some();
        x.unwrap_or_default()
    }

    /// Whether all was read with no fault.
    pub fn ends(&self, bytes: &[u8]) -> bool {
        self.good && self.at == bytes.len()
    }
}
