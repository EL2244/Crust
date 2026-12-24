//! Eight elements of E side by side, for arithmetic in E lane by lane (moraine-flat.md, sections 2 and 7).
//! Plain works on one lane after another with the build's form of e::Acc. Wide uses AVX-512, GFNI and VPCLMULQDQ.
//! Both forms give the same values. Best names the form that the build's target features allow.
use crate::e::Acc;
use crate::e::E;
use crate::words;
use crate::words::Words;

/// The words of eight elements: word l of element k lies at `[l][k]`.
pub type Limbs = [[u64; 8]; E::WORDS];
/// The count of bytes in one element of E.
pub const BYTES: usize = 8 * E::WORDS;
/// A table that gather reads has 2^WINDOW entries.
pub const WINDOW: usize = 9;
/// A table of 2^WINDOW elements, for gather and fetch.
pub type Table = [E; 1 << WINDOW];

/// Eight elements of E, one a lane, with sums and products lane by lane.
pub trait Lanes: Copy + Send + Sync {
    /// The form of words for integer arithmetic that goes with this form of lanes.
    type Words: Words;
    /// A sum of products that is not yet reduced.
    type Sum: Copy;
    /// Puts one element in all eight lanes.
    fn splat(e: E) -> Self;
    /// Takes eight elements, element k in lane k.
    fn load(e: &[E; 8]) -> Self;
    /// Writes lane k to element k.
    fn store(self, to: &mut [E; 8]);
    /// Returns the words of the eight lanes, arranged as `Limbs`.
    fn limbs(self) -> Limbs;
    /// Lane k takes the entry that bits 5 to WINDOW + 4 of `index[k]` name.
    /// With four words an element, `index[k]` is then the entry's offset in bytes.
    fn gather(table: &Table, index: &[u64; 8]) -> Self;
    /// Takes eight elements from any places, element k in lane k.
    fn pick(e: [&E; 8]) -> Self;
    /// Asks the processor to fetch the entries of the table that gather would take at these indices.
    /// It reads no value, and any index is safe.
    fn fetch(table: &Table, index: &[u64; 8]);
    /// Adds lane by lane.
    fn add(self, o: Self) -> Self;
    /// Squares each lane.
    fn sq(self) -> Self;
    /// Returns a sum of products that holds zero.
    fn empty() -> Self::Sum;
    /// Adds the product of a and b, lane by lane, to the sum.
    fn add_prod(sum: &mut Self::Sum, a: Self, b: Self);
    /// Reduces a sum of products to eight elements.
    fn reduce(sum: Self::Sum) -> Self;
    /// A sum of products with elements of K, one a lane, that is not yet reduced.
    type SumK: Copy;
    /// Returns a sum of products with elements of K that holds zero.
    fn empty_k() -> Self::SumK;
    /// Adds lane i of a times `k[i]` to lane i of the sum.
    fn add_prod_k(sum: &mut Self::SumK, a: Self, k: &[u64; 8]);
    /// Reduces a sum of products with elements of K to eight elements.
    fn reduce_k(sum: Self::SumK) -> Self;
    /// Returns the squares of eight elements of K.
    fn sq_k(k: &[u64; 8]) -> [u64; 8];
    /// Lane k of entry i is the sum of the weights of all values whose bit 8 i + k is set.
    /// Values and weights pair up lane by lane.
    fn bit_sums(values: &[Self], weights: &[Self]) -> [Self; BYTES];
    /// The count of dot products with the same values from which bit_sums is the faster way.
    const BIT_SUMS_FROM: usize;
    /// The count of vectors, of eight values each, up to which squaring each of them again and again is faster than
    /// preparing dot products.
    const SQUARES_UP_TO: usize = 0;
    /// Multiplies lane i by `k[i]`, an element of K.
    #[inline(always)]
    fn mul_k(self, k: &[u64; 8]) -> Self {
        let mut s = Self::empty_k();
        Self::add_prod_k(&mut s, self, k);
        Self::reduce_k(s)
    }
    /// Multiplies lane by lane.
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        let mut s = Self::empty();
        Self::add_prod(&mut s, self, o);
        Self::reduce(s)
    }
    /// Returns self^(2^k) in each lane.
    #[inline(always)]
    fn frob(self, k: u32) -> Self {
        (0..k).fold(self, |x, _| x.sq())
    }
    /// Returns the sum of the eight elements.
    fn total(self) -> E {
        E(self.limbs().map(|l| l.into_iter().fold(0, |a, b| a ^ b)))
    }
}

/// Eight lanes that are worked on one after another, with the build's form of e::Acc.
#[derive(Clone, Copy)]
pub struct Plain([E; 8]);
impl Lanes for Plain {
    type Words = words::Plain;
    type Sum = [Acc; 8];
    fn splat(e: E) -> Self {
        Self([e; 8])
    }
    fn load(e: &[E; 8]) -> Self {
        Self(*e)
    }
    fn store(self, to: &mut [E; 8]) {
        *to = self.0
    }
    fn limbs(self) -> Limbs {
        core::array::from_fn(|l| self.0.map(|e| e.0[l]))
    }
    fn gather(table: &Table, index: &[u64; 8]) -> Self {
        Self(index.map(|i| table[(i >> 5) as usize % table.len()]))
    }
    fn pick(e: [&E; 8]) -> Self {
        Self(e.map(|x| *x))
    }
    fn fetch(_: &Table, _: &[u64; 8]) {}
    fn add(self, o: Self) -> Self {
        Self(core::array::from_fn(|k| self.0[k] + o.0[k]))
    }
    fn sq(self) -> Self {
        Self(self.0.map(E::sq))
    }
    fn empty() -> Self::Sum {
        [Acc::default(); 8]
    }
    fn add_prod(sum: &mut Self::Sum, a: Self, b: Self) {
        for (k, s) in sum.iter_mut().enumerate() {
            s.add_prod(a.0[k], b.0[k])
        }
    }
    fn reduce(sum: Self::Sum) -> Self {
        Self(sum.map(Acc::reduce))
    }
    type SumK = [Acc; 8];
    fn empty_k() -> Self::SumK {
        Self::empty()
    }
    fn add_prod_k(sum: &mut Self::SumK, a: Self, k: &[u64; 8]) {
        for (i, s) in sum.iter_mut().enumerate() {
            s.add_prod_k(a.0[i], k[i])
        }
    }
    fn reduce_k(sum: Self::SumK) -> Self {
        Self::reduce(sum)
    }
    fn sq_k(k: &[u64; 8]) -> [u64; 8] {
        k.map(|x| crate::e::mul_k(x, x))
    }
    // Plain gains nothing from bit_sums, so dot products always take the other way.
    const BIT_SUMS_FROM: usize = usize::MAX;
    fn bit_sums(values: &[Self], weights: &[Self]) -> [Self; BYTES] {
        let mut out = [Self::splat(E::ZERO); BYTES];
        for (v, w) in values.iter().flat_map(|x| x.0).zip(weights.iter().flat_map(|x| x.0)) {
            for b in (0..E::BITS).filter(|b| v.0[b / 64] >> (b % 64) & 1 == 1) {
                out[b / 8].0[b % 8] += w
            }
        }
        out
    }
}

/// The lanes on AVX-512, GFNI and VPCLMULQDQ.
#[cfg(all(
    feature = "vector",
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi",
    target_feature = "avx512vbmi2",
    target_feature = "gfni",
    target_feature = "vpclmulqdq"
))]
mod wide;
/// The form of lanes for this build: Wide, since the vector feature and the target features allow it.
#[cfg(all(
    feature = "vector",
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi",
    target_feature = "avx512vbmi2",
    target_feature = "gfni",
    target_feature = "vpclmulqdq"
))]
pub type Best = wide::Wide;
/// The form of lanes for this build: Plain, since the vector feature or a target feature is missing.
#[cfg(not(all(
    feature = "vector",
    target_arch = "x86_64",
    target_feature = "avx512f",
    target_feature = "avx512bw",
    target_feature = "avx512vbmi",
    target_feature = "avx512vbmi2",
    target_feature = "gfni",
    target_feature = "vpclmulqdq"
)))]
pub type Best = Plain;
