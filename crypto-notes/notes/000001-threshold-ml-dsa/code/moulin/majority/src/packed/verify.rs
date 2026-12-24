//! The check of a packed batch. Relations on plain values hold slot by slot, so a second coin weighs the slots. The
//! claim has two parts under one sum: one on packed points at all parties, and one on kept points at the holders.
use moulin_core::field::Fp;
use moulin_core::ntt::N;
use moulin_core::secret::Secret;
use moulin_core::shamir::numbers;

use super::layout::{Layout, over_256, slots, sylvester, weights};
use crate::extension::K;
use crate::fold;
use crate::relations::Claim;

/// The sum over slots s of sigma^(s + 1) times value s.
pub fn over_slots(sigma: K, values: &[K]) -> K {
    let (mut sum, mut power) = (K::ZERO, sigma);
    for s in 0..values.len() {
        sum = sum + power * values[s];
        power = power * sigma;
    }
    sum
}

/// The weight of the party at this place in a sum over all slots.
pub fn slot_weight(points: &[u8], place: usize, k: usize, sigma: K) -> K {
    let (weights, mut own) = (weights(&numbers::<Fp>(points), points.len(), &slots(0, k)), Vec::new());
    for s in 0..k {
        own.push(K::of(weights[s][place]));
    }
    over_slots(sigma, &own)
}

/// The points at x of c public polynomials. Against them, the mixed values weigh as the values before mixing should.
pub fn unmixers(l: &Layout, r: K, sigma: K, x: u8) -> Vec<K> {
    let (mut unit, mut out, over) = (Vec::with_capacity(l.c * l.k), vec![K::ZERO; l.c], over_256());
    for p in 0..l.c * l.k {
        unit.push(r.pow((p % l.c) as u64) * sigma.pow((p / l.c + 1) as u64));
    }
    sylvester(&mut unit);
    let (at, back) = (weights(&slots(0, l.k), l.k, &numbers::<Fp>(&[x])), sigma.inv());
    let mut over_sigma = back;
    for s in 0..l.k {
        for e in 0..l.c {
            let p = l.c * s + e;
            out[e] = out[e] + (unit[p] * over_sigma).scale(if p < N { at[0][s] * over } else { at[0][s] });
        }
        over_sigma = over_sigma * back;
    }
    out
}

/// One part of the claim. In the first part the c right factors from place at on lie in K, and stand apart in wide.
pub struct Part {
    /// The claim, with zeros in the place of these factors.
    pub claim: Claim,
    /// The place of the first such factor.
    pub at: usize,
    /// The factors.
    pub wide: Vec<K>,
}

impl Part {
    /// The count columns from column first on, one row after another.
    fn columns(&self, [k1, k2]: [usize; 2], first: usize, count: usize) -> Secret<Vec<K>> {
        let (step, mut readers) = (self.claim.step(), self.claim.readers(first, k2, &vec![K::ONE; k1]));
        let mut out = Secret::new(Vec::with_capacity(k1 * count));
        for n in 0..k1 * count {
            let (weight, x, _) = self.claim.read(&mut readers[n / count], &step);
            out.push(weight.scale(x));
        }
        out
    }

    /// H of the first fold. A factor in K multiplies its whole column, which then meets a unit vector. The factors
    /// fill the end of one piece and the start of the next.
    pub fn products(&self, [k1, k2]: [usize; 2]) -> Secret<Vec<K>> {
        let (mut h, count, column) =
            (fold::first_products([k1, k2], &self.claim), self.wide.len(), self.at % k2);
        if count == 0 {
            return h;
        }
        let near = if k2 - column < count { k2 - column } else { count };
        let (first, second) = (self.columns([k1, k2], column, near), self.columns([k1, k2], 0, count - near));
        let mut more = Claim::empty();
        for n in 0..k1 * count {
            let (j, e) = (n / count, n % count);
            let x = if e < near { first[near * j + e] } else { second[(count - near) * j + e - near] };
            more.push(x * self.wide[e], if j == (self.at + e) / k2 { Fp::ONE } else { Fp::ZERO });
        }
        let more = fold::first_products([k1, count], &more);
        for e in 0..h.len() {
            h[e] = h[e] + more[e];
        }
        h
    }

    /// X(r) and Y(r) of the first fold, after the pair that starts this row of values.
    pub fn fold(&self, [k1, k2]: [usize; 2], r: K, pair: &[Fp]) -> [Secret<Vec<K>>; 2] {
        let mut both = fold::first_fold([k1, k2], r, &self.claim, [K::at(pair, 0), K::at(pair, 1)]);
        self.add_wide(k2, &fold::first_weights(k1, r), &mut both[1]);
        both
    }

    /// Adds the factors in K to Y(r).
    fn add_wide(&self, k2: usize, weights: &[K], ys: &mut [K]) {
        for e in 0..self.wide.len() {
            let place = self.at + e;
            ys[place % k2 + 1] = ys[place % k2 + 1] + weights[place / k2] * self.wide[e];
        }
    }
}
