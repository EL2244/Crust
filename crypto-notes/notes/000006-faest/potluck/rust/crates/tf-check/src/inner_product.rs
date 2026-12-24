//! Verification of one shared inner product over GF(2^128).
//!
//! A step cuts both vectors into parts `u_i` and `v_i`. The parties share the quadratic form
//! `Q(α) = <sum α_i u_i, sum α_i v_i>`, whose diagonal must add up to the claim, and toss α. In the
//! last step one more part is random, so that what remains can simply be opened.

use crate::vector::Vector;
use crate::{Committee, add_planes};
use std::arch::x86_64::{_mm_clmulepi64_si128, _mm_slli_si128};
use tf_core::{Gf128, tally};
use tf_net::{Result, cheat, ensure};

/// The number of terms in a block.
const BLOCK: usize = Vector::LANES;
/// The most parts in a step. More parts cost more arithmetic per term and save rounds.
const WIDEST: usize = 32;

/// One entry of each vector.
type Pair = [Gf128; 2];

/// One plane of the shares of the claim that `sum` is the sum of `scale * u * v` over all blocks and pairs.
pub struct Claim {
    pub sum: Gf128,
    blocks: Vec<(Gf128, Vec<Pair>)>,
    /// The length of each part of a block.
    length: usize,
    /// Whether this is the last step, in which each block starts with a random part.
    last: bool,
    /// Additive shares of `Q` at `e_i + e_j` for `j < i`, and at `e_i` for `j = i`.
    form: Vec<Vec<Gf128>>,
}

impl Claim {
    /// An empty claim that will get this many blocks.
    pub fn new(blocks: usize) -> Self {
        Self::with_parts(blocks, 4)
    }

    fn with_parts(blocks: usize, parts: usize) -> Self {
        let last = blocks <= 2 * WIDEST;
        let parts = if last { WIDEST } else { parts.min(WIDEST) };
        let form = (0..parts + usize::from(last)).map(|i| vec![Gf128::ZERO; i + 1]).collect();
        Self { sum: Gf128::ZERO, blocks: Vec::new(), length: BLOCK / parts, last, form }
    }

    /// The number of steps for a claim with this many blocks.
    pub fn folds(mut blocks: usize) -> usize {
        let (mut claim, mut folds) = (Self::new(blocks), 1);
        while !claim.last {
            let parts = claim.form.len();
            blocks = blocks.div_ceil(parts);
            (claim, folds) = (Self::with_parts(blocks, 2 * parts), folds + 1);
        }
        folds
    }

    /// Adds up to 512 terms.
    pub fn add_block(&mut self, scale: Gf128, mut pairs: Vec<Pair>) {
        assert!(pairs.len() <= BLOCK);
        pairs.resize(BLOCK, Pair::default());
        // This is done now, while the block is in the cache, unless it still lacks its random part.
        if !self.last {
            add_to_form(&mut self.form, scale, &pairs);
        }
        self.blocks.push((scale, pairs));
    }

    /// The claim that remains once α is known.
    fn shrink(self, alpha: &[Gf128]) -> Self {
        let parts = alpha.len();
        let mut next =
            Self { sum: self.sum, ..Self::with_parts(self.blocks.len().div_ceil(parts), 2 * parts) };
        let mut blocks = self.blocks.into_iter();
        while blocks.len() > 0 {
            next.add_block(Gf128::ONE, combine(blocks.by_ref().take(parts), alpha));
        }
        next
    }
}

/// Succeeds only if the claim whose shares are in `planes` is true, up to the error of the check.
pub fn verify(committee: &mut dyn Committee, mut planes: Vec<Claim>) -> Result<()> {
    let mut folds = 1;
    while !planes[0].last {
        folds += 1;
        let alpha = challenge(committee, &mut planes)?;
        planes = planes.into_iter().map(|claim| claim.shrink(&alpha)).collect();
    }
    tally::note("check folds", folds);
    let random = committee.random(2 * planes[0].length * planes[0].blocks.len())?;
    for (claim, mut random) in planes.iter_mut().zip(random) {
        cheat::pad_elements(&mut random, "the random parts of the last step");
        let (u, v) = random.split_at(random.len() / 2);
        let random: Vec<Pair> = u.iter().zip(v).map(|(&u, &v)| [u, v]).collect();
        for ((scale, pairs), random) in claim.blocks.iter_mut().zip(random.chunks(claim.length)) {
            *pairs = [random, pairs].concat();
            add_to_form(&mut claim.form, *scale, pairs);
        }
    }
    let alpha = challenge(committee, &mut planes)?;
    let last = |claim: Claim| {
        let pairs = combine(claim.blocks.into_iter(), &alpha);
        pairs.iter().map(|pair| pair[0]).chain(pairs.iter().map(|pair| pair[1])).chain([claim.sum]).collect()
    };
    let opened = committee.open(planes.into_iter().map(last).collect())?;
    let (u, v) = opened.split_at(opened.len() / 2);
    ensure(v[u.len()] == dot(u, &v[..u.len()]), "products")
}

/// Shares `Q`, tosses α, whose first entry is 1, and replaces the claimed sum by `Q(α)`.
fn challenge(committee: &mut dyn Committee, planes: &mut [Claim]) -> Result<Vec<Gf128>> {
    let parts = planes[0].form.len();
    let monomials = (0..parts).flat_map(|j| (j..parts).map(move |i| (i, j)));
    let coefficient = |(i, j): (usize, usize)| {
        add_planes(planes, |Claim { form, .. }| form[i][j] ^ form[i][i] ^ form[j][j])
    };
    let mut additive: Vec<_> = monomials.clone().map(coefficient).collect();
    // The last entry of the diagonal comes from the claim instead, so an error carries over.
    additive.pop();
    let shares = committee.reshare(additive)?;

    let alpha = [vec![Gf128::ONE], committee.toss(parts - 1)?].concat();
    let weights: Vec<_> = monomials.clone().map(|(i, j)| alpha[i] * alpha[j]).collect();
    for (claim, mut shares) in planes.iter_mut().zip(shares) {
        let diagonal = monomials.clone().zip(&shares).filter(|((i, j), _)| i == j);
        shares.push(diagonal.skip(claim.last.into()).fold(claim.sum, |rest, (_, &share)| rest ^ share));
        claim.sum = dot(&weights, &shares);
    }
    Ok(alpha)
}

#[inline(never)]
fn add_to_form(form: &mut [Vec<Gf128>], scale: Gf128, pairs: &[Pair]) {
    let (parts, scale) = (pairs.chunks(pairs.len() / form.len()), Multiplier::new(scale));
    for (row, part) in form.iter_mut().zip(parts.clone()) {
        let (diagonal, earlier) = row.split_last_mut().expect("rows are not empty");
        *diagonal ^= scale.times(sum_of_products(part.iter().copied()));
        for (entry, other) in earlier.iter_mut().zip(parts.clone()) {
            *entry ^=
                scale.times(sum_of_products(part.iter().zip(other).map(|(a, b)| [a[0] ^ b[0], a[1] ^ b[1]])));
        }
    }
}

/// Sums the parts of each block with the weights `alpha`, and moves its scale into `u`.
#[inline(never)]
fn combine(blocks: impl Iterator<Item = (Gf128, Vec<Pair>)>, alpha: &[Gf128]) -> Vec<Pair> {
    let weights: Vec<_> = alpha[1..].iter().map(|&weight| Multiplier::new(weight)).collect();
    let mut combined = Vec::with_capacity(BLOCK);
    for (scale, pairs) in blocks {
        let (length, scale) = (pairs.len() / alpha.len(), Multiplier::new(scale));
        combined.extend((0..length).map(|at| {
            let (mut u, mut v) = ([pairs[at][0], Gf128::ZERO], [pairs[at][1], Gf128::ZERO]);
            for (part, weight) in weights.iter().enumerate() {
                let pair = pairs[(part + 1) * length + at];
                (u, v) = (weight.add_product(u, pair[0]), weight.add_product(v, pair[1]));
            }
            [scale.times(Multiplier::reduce(u)), Multiplier::reduce(v)]
        }));
    }
    combined
}

#[inline(always)]
fn sum_of_products(pairs: impl Iterator<Item = Pair>) -> Gf128 {
    Gf128::reduce(pairs.fold([Gf128::ZERO; 3], |sums, [u, v]| {
        let parts = u.partial_products(v);
        [sums[0] ^ parts[0], sums[1] ^ parts[1], sums[2] ^ parts[2]]
    }))
}

/// The inner product of two vectors of equal length.
pub fn dot(a: &[Gf128], b: &[Gf128]) -> Gf128 {
    assert_eq!(a.len(), b.len());
    sum_of_products(a.iter().zip(b).map(|(&a, &b)| [a, b]))
}

/// A factor and `x^64` times it. Products with it have 192 bits and need half a reduction.
#[derive(Clone, Copy)]
pub struct Multiplier([Gf128; 2]);

impl Multiplier {
    pub fn new(factor: Gf128) -> Self {
        Self([factor, Self::reduce([Gf128::ZERO, factor])])
    }

    #[inline(always)]
    pub fn times(&self, other: Gf128) -> Gf128 {
        Self::reduce(self.add_product([Gf128::ZERO; 2], other))
    }

    /// Adds a product to `low + x^64 * high`.
    #[inline(always)]
    fn add_product(&self, [low, high]: [Gf128; 2], Gf128(other): Gf128) -> [Gf128; 2] {
        let [Gf128(plain), Gf128(shifted)] = self.0;
        // SAFETY: `tf_core` only compiles with PCLMULQDQ enabled.
        unsafe {
            [
                low ^ Gf128(_mm_clmulepi64_si128::<0x00>(other, plain))
                    ^ Gf128(_mm_clmulepi64_si128::<0x01>(other, shifted)),
                high ^ Gf128(_mm_clmulepi64_si128::<0x10>(other, plain))
                    ^ Gf128(_mm_clmulepi64_si128::<0x11>(other, shifted)),
            ]
        }
    }

    #[inline(always)]
    fn reduce([low, Gf128(high)]: [Gf128; 2]) -> Gf128 {
        // SAFETY: `tf_core` only compiles with PCLMULQDQ enabled.
        unsafe {
            low ^ Gf128(_mm_slli_si128::<8>(high))
                ^ Gf128(_mm_clmulepi64_si128::<0x01>(high, Gf128::new(0x87).0))
        }
    }
}
