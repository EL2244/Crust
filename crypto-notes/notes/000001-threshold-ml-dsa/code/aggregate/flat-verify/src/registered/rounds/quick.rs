//! The sums on tree 0's leaves and points and the table of Om, eight at a time.
use super::DIGEST_COLUMN_BITS;
use super::Leaf;
use crate::fields8::F8;
use crate::fields8::Fp8;
use crate::fields8::SumFp8;
use crate::fields8::times_f;
use crate::fields8::times_fp;
use crate::fp;
use crate::fp::Fp;
use crate::fq;
use crate::fq::F;
use crate::weights::transform_weights;
use crate::words::Best;
use crate::words::Words;
use alloc::vec::Vec;
use core::array::from_fn;

/// The table of Om. Lane l of entry s holds Om(32 l + s).
pub struct Transform(Vec<F8<Best>>);
impl Transform {
    /// The table for the points rho and xu.
    pub fn new(rho: &[F; 8], xu: &[F; 8]) -> Self {
        Self(transform_weights::<Best>(rho, xu))
    }
    /// Om*, the sum of the table.
    pub fn total(&self) -> F {
        self.0.iter().fold(F8::zero(), |a, x| a.plus(*x)).total()
    }
    /// The extension of the table at a point of eight coordinates.
    pub fn at(&self, point: &[F]) -> F {
        transform_at(&self.0, point)
    }
}
/// The plain form's sums, on the best words of the build.
pub fn ring_leaves(leaves: &[Leaf], weights: &[F]) -> Vec<F> {
    ring_leaves_in::<Best>(leaves, weights)
}
/// The plain form's sums, on the best words of the build.
pub fn digest_leaves(leaves: &[Leaf], weights: &[Fp]) -> Vec<Fp> {
    digest_leaves_in::<Best>(leaves, weights)
}
/// The plain form's products, on the best words of the build.
pub fn ring_powers(at: &[u32], point: &[F]) -> Vec<F> {
    ring_powers_in::<Best>(at, point)
}
/// The plain form's products, on the best words of the build.
pub fn digest_powers(at: &[u64], point: &[Fp]) -> Vec<Fp> {
    digest_powers_in::<Best>(at, point)
}
/// The sum over c of fw[c] leaf[c] for each opened leaf, eight leaves at a time. `weights` is fw.
pub(super) fn ring_leaves_in<W: Words>(leaves: &[Leaf], weights: &[F]) -> Vec<F> {
    let eight = |leaves: &[Leaf]| {
        // A coordinate sums 148 products below 2^46, so its sum stays below 2^54.
        let mut fold = F8::<W>::zero();
        for (c, w) in weights.iter().enumerate() {
            let x = W::load(&from_fn(|k| leaves.get(k).map_or(0, |f| f.ring[c].into())));
            fold = F8(from_fn(|t| fold.0[t].mac(x, W::splat(w.0[t].into()))))
        }
        fold.loose().reduced().elements()
    };
    let all = leaves.chunks(8).flat_map(eight);
    all.take(leaves.len()).collect()
}
/// The same over F', with fw' on the columns from 148 on.
///
/// `weights` is the table of eq(ph', .), which weighs the columns of `a` and, times X, those of `b`.
pub(super) fn digest_leaves_in<W: Words>(leaves: &[Leaf], weights: &[Fp]) -> Vec<Fp> {
    let weights: Vec<_> = weights.iter().map(|w| times_fp(*w)).collect();
    let eight = |leaves: &[Leaf]| {
        let mut fold = SumFp8::<W>::zero();
        for (c, w) in weights.iter().chain(&weights).enumerate() {
            let x = W::load(&from_fn(|k| leaves.get(k).map_or(0, |f| f.digest[c])));
            fold.add_term(c >> DIGEST_COLUMN_BITS, x, w)
        }
        fold.loose().reduced().elements()
    };
    let all = leaves.chunks(8).flat_map(eight);
    all.take(leaves.len()).collect()
}
/// For each query, the product over b of 1 - xz_b + xz_b x_i^(2^b), with x_i its point modulo q.
pub(super) fn ring_powers_in<W: Words>(at: &[u32], point: &[F]) -> Vec<F> {
    let eight = |at: &[u32]| {
        let mut square: [u32; 8] = from_fn(|k| at.get(k).copied().unwrap_or(0));
        let mut powers = F8::<W>::new(|_| F::ONE);
        for z in point {
            let (x, low) = (W::load(&square.map(u64::from)), F::ONE - *z);
            let factor = |t: usize| W::splat(low.0[t].into()).mac(x, W::splat(z.0[t].into()));
            powers = powers.mul(&F8(from_fn(factor)).loose());
            square = square.map(|x| fq::mulq(x, x))
        }
        powers.reduced().elements()
    };
    at.chunks(8).flat_map(eight).take(at.len()).collect()
}
/// The same at yz, with x'_i the query's point modulo p.
pub(super) fn digest_powers_in<W: Words>(at: &[u64], point: &[Fp]) -> Vec<Fp> {
    let eight = |at: &[u64]| {
        let mut square: [u64; 8] = from_fn(|k| at.get(k).copied().unwrap_or(0));
        let mut powers = Fp8::<W>::new(|_| Fp::ONE);
        for z in point {
            let mut factor = Fp8::new(|_| Fp::ONE - *z).sum();
            factor.add_term(0, W::load(&square), &times_fp(*z));
            powers = powers.mul(&factor.loose());
            square = square.map(|x| fp::mulp(x, x))
        }
        powers.reduced().elements()
    };
    at.chunks(8).flat_map(eight).take(at.len()).collect()
}
/// The extension of Om at a point of eight coordinates. Lane l of entry s of the table holds Om(32 l + s).
pub(super) fn transform_at<W: Words>(table: &[F8<W>], point: &[F]) -> F {
    let (entry, lane) = point.split_at(5);
    let add = |sum: F8<W>, (x, w): (&F8<W>, F)| sum.add_scaled(x, &times_f(w));
    let sums = table.iter().zip(fq::eq_table(entry)).fold(F8::zero(), add);
    let lanes = sums.loose().reduced().elements().into_iter();
    lanes.zip(fq::eq_table(lane)).map(|(a, b)| a * b).sum()
}
