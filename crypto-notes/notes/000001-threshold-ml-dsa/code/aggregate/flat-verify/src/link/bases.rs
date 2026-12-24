//! Raises the generators `eta` over E to exponents read from elements of `F` or `F'` as integers.
//! These give the leaves `G_m(x)` and `G'_g(x)` of moraine-flat.md, section 5, step 7, and the bases of a place
//! in moraine-flat-registered.md, section 3. All work here runs on eight entries at a time.
use crate::e::E;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::lanes::Lanes;
use crate::lanes::Table;
use crate::lanes::WINDOW;
use crate::run::Runner;
use crate::words::Words;
use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use core::array::from_fn;
use core::marker::PhantomData;
use core::ops::Add;
use core::ops::Mul;

/// Eight elements as integers: coordinate t of element k lies at `[t][k]`.
pub type Ints<const D: usize> = [[u64; 8]; D];

/// A field of degree D over a prime 2^BITS - GAP, such as `F` or `F'`.
pub trait Prime<const D: usize>:
    Copy + Send + Sync + PartialEq + Add<Output = Self> + Mul<Output = Self>
{
    /// The prime.
    const MODULUS: u64;
    /// The count of bits of the prime.
    const BITS: usize = Self::MODULUS.ilog2() as usize + 1;
    /// The prime's distance below 2^BITS.
    const GAP: u64 = (1 << Self::BITS) - Self::MODULUS;
    /// The element whose coordinates are these integers, reduced.
    fn of(words: [u64; D]) -> Self;
    /// The coordinates as least residues.
    fn coordinates(self) -> [u64; D];
    /// The table of `eq(point, x)` over all x below 2^(count of coordinates).
    fn eq_table(point: &[Self]) -> Vec<Self>;
}
impl Prime<{ fq::DEGREE }> for F {
    const MODULUS: u64 = fq::Q as u64;
    fn of(words: [u64; fq::DEGREE]) -> Self {
        Self(words.map(|w| (w % Self::MODULUS) as u32))
    }
    fn coordinates(self) -> [u64; fq::DEGREE] {
        self.0.map(u64::from)
    }
    fn eq_table(point: &[Self]) -> Vec<Self> {
        fq::eq_table(point)
    }
}
impl Prime<{ fp::DEGREE }> for Fp {
    const MODULUS: u64 = fp::P;
    fn of(words: [u64; fp::DEGREE]) -> Self {
        Self::from_words(&words)
    }
    fn coordinates(self) -> [u64; fp::DEGREE] {
        self.0
    }
    fn eq_table(point: &[Self]) -> Vec<Self> {
        fp::eq_table(point)
    }
}
/// x mod m, for x below 2 m.
#[inline(always)]
fn below<W: Words>(x: W, m: u64) -> W {
    x.min(x.sub(W::splat(m)))
}
/// Multiplication by one element, as a matrix over the prime field.
pub struct Times<T, const D: usize>([[u64; D]; D], PhantomData<T>);
impl<T: Prime<D>, const D: usize> Times<T, D> {
    /// Over a small prime a sum of D products fits 52 bits. Over a larger one the entries are shifted up, so that the
    /// high part of a product is its quotient by 2^BITS.
    const SMALL: bool = 2 * T::BITS + 4 <= 52;
    /// The shift of the entries, zero over a small prime.
    const SHIFT: usize = if Self::SMALL { 0 } else { 52 - T::BITS };
    /// The matrix of multiplication by a.
    pub fn new(a: T) -> Self {
        // The bounds that apply rests on.
        const {
            let (bits, gap) = (T::BITS, T::GAP.ilog2() as usize + 1);
            let above = (2 * gap).saturating_sub(bits) + 5;
            assert!(D < 16 && gap + 2 <= bits);
            assert!(!Self::SMALL || 3 * gap + 7 <= 2 * bits);
            assert!(Self::SMALL || (bits + 4 <= 52 && 2 * gap + 4 <= 52 && above + gap < bits))
        }
        let power_of_x = |s: usize| T::of(from_fn(|t| (t == s).into()));
        let columns: [[u64; D]; D] = from_fn(|s| (a * power_of_x(s)).coordinates());
        Self(from_fn(|t| from_fn(|s| columns[s][t] << Self::SHIFT)), PhantomData)
    }
    /// The products with eight elements whose coordinates lie below the modulus, reduced.
    #[inline(always)]
    pub fn apply<W: Words>(&self, x: &Ints<D>) -> [W; D] {
        let (zero, gap) = (W::splat(0), W::splat(T::GAP));
        // This keeps the value modulo the prime, since 2^BITS equals GAP there.
        let fold = |v: W| v.and(W::splat((1 << T::BITS) - 1)).mac_low(v.shr(T::BITS), gap);
        let mut out = [zero; D];
        for (o, row) in out.iter_mut().zip(&self.0) {
            let (mut low, mut high) = (zero, zero);
            for (c, x) in row.iter().zip(x) {
                low = low.mac_low(W::splat(*c), W::load(x));
                if !Self::SMALL {
                    high = high.mac_high(W::splat(*c), W::load(x))
                }
            }
            let sum = if Self::SMALL {
                // The part above BITS starts with BITS + 4 bits, and three folds in all bring the sum below twice the prime.
                fold(fold(low))
            } else {
                // The sum is low / 2^SHIFT + 2^BITS high. The product of high and GAP splits in the same way.
                let shifted = W::splat(T::GAP << Self::SHIFT);
                let low = low.mac_low(high, shifted).shr(Self::SHIFT);
                low.mac_low(zero.mac_high(high, shifted), gap)
            };
            *o = below(fold(sum), T::MODULUS)
        }
        out
    }
}
/// `eq(point, x)` for x below 8 vectors, with x = k + 8 v in lane k of entry v. The point has at least three coordinates.
pub fn eq_lanes<W: Words, T: Prime<D>, const D: usize>(point: &[T], vectors: usize) -> Vec<Ints<D>> {
    let first = T::eq_table(&point[..3]);
    let mut table = vec![from_fn(|t| from_fn(|k| first[k].coordinates()[t])); vectors];
    for (bit, p) in point[3..].iter().enumerate() {
        let times = Times::new(*p);
        for v in 0..vectors.min(1 << bit) {
            // The entry with the bit set takes the factor p, and the entry without it takes 1 - p.
            let high = times.apply::<W>(&table[v]);
            for (a, b) in table[v].iter_mut().zip(high) {
                *a = below(W::load(a).add(W::splat(T::MODULUS)).sub(b), T::MODULUS).words()
            }
            if let Some(t) = table.get_mut(v + (1 << bit)) {
                for (a, b) in t.iter_mut().zip(high) {
                    *a = b.words()
                }
            }
        }
    }
    table
}

/// The most windows of joined exponents.
const MOST_WINDOWS: usize = 23;
/// A place in a table for each window and lane.
type Places = [[u64; 8]; MOST_WINDOWS];
/// Tables that raise D generators over E to exponents of BITS bits each. The exponents, joined, are cut into windows,
/// and table k holds the product for each value of window k.
#[derive(Clone, Debug)]
pub struct Powers<T, const D: usize>(Vec<Box<Table>>, PhantomData<T>);
impl<T: Prime<D>, const D: usize> Powers<T, D> {
    /// The tables for these generators, built in parallel by the runner.
    pub fn new<L: Lanes>(generators: &[E; D], run: &impl Runner) -> Self {
        // A window meets at most two exponents, and an exponent moved up by five bits fits a word.
        const { assert!(Self::WINDOWS <= MOST_WINDOWS && WINDOW <= T::BITS && T::BITS + 5 <= 64) }
        let squares = |g: &E| core::iter::successors(Some(*g), |x| Some(x.sq())).take(T::BITS);
        let squares: Vec<E> = generators.iter().flat_map(squares).collect();
        let table = |k: usize| {
            let mut table = Box::new([E::ONE; 1 << WINDOW]);
            for (bit, g) in squares[WINDOW * k..].iter().take(WINDOW).enumerate() {
                let (low, high) = table.split_at_mut(1 << bit);
                let ((low8, low), (high8, high)) = (low.as_chunks(), high[..1 << bit].as_chunks_mut());
                for (a, b) in low8.iter().zip(high8) {
                    L::load(a).mul(L::splat(*g)).store(b)
                }
                for (a, b) in low.iter().zip(high) {
                    *b = *a * *g
                }
            }
            table
        };
        Self(run.map(Self::WINDOWS, table), PhantomData)
    }
    /// No tables, for a field that a class does not have. Nothing may be raised with them.
    pub fn none() -> Self {
        Self(Vec::new(), PhantomData)
    }
    /// Whether these are the empty tables of `none`.
    pub fn is_none(&self) -> bool {
        self.0.is_empty()
    }
    /// The count of windows over the D joined exponents.
    const WINDOWS: usize = (D * T::BITS).div_ceil(WINDOW);
    /// The place in table k of each lane's entry, for exponents x below 2^BITS.
    #[inline(always)]
    fn places<W: Words>(x: &[W; D]) -> Places {
        // Each exponent moves up five bits first, so that a window comes to lie where gather reads it.
        let x: [W; D] = from_fn(|t| x[t].shl(5));
        let window = |k: usize| {
            let (t, s) = (WINDOW * k / T::BITS, WINDOW * k % T::BITS);
            let low = x.get(t).map_or(W::splat(0), |x| x.shr(s));
            let both = x.get(t + 1).map_or(low, |next| low.or(next.shl(T::BITS - s)));
            both.and(W::splat(((1 << WINDOW) - 1) << 5)).words()
        };
        // The list is written out so that every shift has a constant count.
        macro_rules! windows {
            ($($k:literal)*) => { [$(window($k)),*] };
        }
        windows!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22)
    }
    /// The product of the entries at these places. It fetches entries AHEAD windows early, and the first ones of next.
    #[inline(always)]
    fn product<L: Lanes>(&self, places: &Places, next: &Places) -> L {
        const AHEAD: usize = 3;
        let window = |k: usize| {
            let (later, at) = if k + AHEAD < Self::WINDOWS {
                (places, k + AHEAD)
            } else {
                (next, k + AHEAD - Self::WINDOWS)
            };
            L::fetch(&self.0[at], &later[at]);
            L::gather(&self.0[k], &places[k])
        };
        // Two running products hide the latency of a product.
        let (mut a, mut b) = (window(0), window(1));
        for k in 2..Self::WINDOWS {
            (a, b) = (b, a.mul(window(k)))
        }
        a.mul(b)
    }
    /// In each lane, the product of the generators to the powers x. The entries of x lie below 2^BITS.
    #[inline(always)]
    pub fn of<L: Lanes>(&self, x: &[L::Words; D]) -> L {
        let places = Self::places(x);
        self.product(&places, &places)
    }
    /// The same for each of a list of exponents.
    pub fn of_each<L: Lanes>(&self, x: impl ExactSizeIterator<Item = [L::Words; D]>) -> Vec<L> {
        let (mut out, mut places) = (Vec::with_capacity(x.len()), x.map(|x| Self::places(&x)));
        let mut this = places.next();
        while let Some(now) = this {
            this = places.next();
            out.push(self.product(&now, this.as_ref().unwrap_or(&now)))
        }
        out
    }
    /// The same for exponents of 64 bits, taken a limb of BITS bits at a time.
    pub fn of_words<L: Lanes>(&self, x: &Ints<D>) -> L {
        self.of_long(x, &[[0; 8]; D])
    }
    /// The count of bits from 64 on that the top limb of an exponent holds.
    pub const HIGH_BITS: usize = T::BITS * (63 / T::BITS + 1) - 64;
    /// The same for the exponents x + 2^64 above, where above has at most HIGH_BITS bits. They join the top limb.
    pub fn of_long<L: Lanes>(&self, x: &Ints<D>, above: &Ints<D>) -> L {
        let (mask, top) = (L::Words::splat((1 << T::BITS) - 1), 63 / T::BITS);
        let limb = |i: usize| x.map(|t| L::Words::load(&t).shr(T::BITS * i).and(mask));
        let high = limb(top);
        let high = from_fn(|t| high[t].or(L::Words::load(&above[t]).shl(64 - T::BITS * top)));
        // Horner's rule over the limbs, from the top: raising to 2^BITS is a Frobenius power.
        (0..top).rev().fold(self.of::<L>(&high), |a, i| a.frob(T::BITS as u32).mul(self.of(&limb(i))))
    }
}
/// x^e for e above zero. Runs of ones take the powers 2^k - 1 for k = 9, 3, 2 and 1, which suits the weights `Wt`
/// of the top planes.
#[inline(always)]
pub fn raise<L: Lanes>(x: L, e: u32) -> L {
    let x3 = x.sq().mul(x);
    let x7 = x3.sq().mul(x);
    let x511 = x7.frob(3).mul(x7).frob(3).mul(x7);
    // The length of the next run from the top of the left bits, and its power; a zero bit gives no factor.
    let run = |left: u32| match (e << (32 - left)).leading_ones() {
        0 => (1, None),
        1 => (1, Some(x)),
        2 => (2, Some(x3)),
        3..9 => (3, Some(x7)),
        _ => (9, Some(x511)),
    };
    let mut left = 32 - e.leading_zeros();
    let (k, first) = run(left);
    let mut power = first.unwrap_or(x);
    left -= k;
    while left > 0 {
        let (k, factor) = run(left);
        power = power.frob(k);
        if let Some(f) = factor {
            power = power.mul(f)
        }
        left -= k
    }
    power
}
