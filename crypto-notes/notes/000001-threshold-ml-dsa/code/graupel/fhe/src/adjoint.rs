//! The errors of a table's rows as public linear functions of the secrets, read against a vector of weights.
//!
//! The whole error of a row is its phase less its payload, times π on a seed row. Modulo a prime it is an affine
//! function of the secrets. Key generation tests inner products of such errors with a public vector η, and needs each
//! as weights on the secrets' coefficients and a constant. The trace gives them: the inner product of η with the
//! coefficients of y is the sum over all slots of g y, for g the conjugate of η over the trace form's matrix. That
//! matrix is 256 times the product of r I - J over r = 5, 7 and 11, with J all ones, and (I + J)/r inverts each factor.
//! All inputs are public.
use crate::bgv::{Context, LEVELS, PRIMES, SwitchingKey};
use crate::dealer::{conjugate_factors, wipe_list};
use crate::generator::POLYS;
use crate::kernel::{Kernel, ROW, invm, mulm, product};
use crate::keys::empty_keys;
use crate::lock::LOCK_KEYS;
use crate::opening::{self, LIMBS, LOCK_KEY_LEN, STRIDE, lock_runs, scaled};
use crate::plaintext::{DEGREE, FULL, P4};
use crate::table::{Row, RowKind, place};

/// The modulus q of ML-DSA, and the coefficients of s1.
const Q: u64 = 8_380_417;
const FIRST_PART: usize = 5 * ROW;

/// One row in a sum of inner products.
pub struct Term<'a> {
    /// The row.
    pub row: &'a Row,
    /// Its weight modulo the prime.
    pub weight: u64,
    /// For a row of the small ring, the quarter of η that it meets.
    pub quarter: usize,
    /// The limbs of c0 and c1 at the prime, in the form of the table.
    pub halves: [&'a [u32]; 2],
}

/// Weights modulo a prime on the coefficients of each secret, and a constant.
pub struct Weights {
    /// On the main key sk.
    pub main: Vec<u64>,
    /// On its square.
    pub square: Vec<u64>,
    /// On the opening key ok.
    pub opening: Vec<u64>,
    /// On the 960 values of each lock key.
    pub lock_keys: Vec<u64>,
    /// On the product of each lock key with ok.
    pub lock_products: Vec<u64>,
    /// On s = (s1, s2).
    pub signing: Vec<u64>,
    /// On Gamma.
    pub gamma: Vec<u64>,
    /// The term that reads no secret.
    pub constant: u64,
}

/// The axes of the components as a root's order r, with r - 1 places, and the step between two places.
const MAIN_AXES: [(usize, usize); 3] = [(5, 60 * ROW), (7, 10 * ROW), (11, ROW)];

fn axes(len: usize) -> &'static [(usize, usize)] {
    if len == DEGREE { &MAIN_AXES } else { &MAIN_AXES[1..] }
}

/// The coefficients of x(1/X, 1/ζ5, 1/ζ7, 1/ζ11). Half a turn of each axis inverts its root.
fn conjugate(x: &[u64], p: u64) -> Vec<u64> {
    let mut out = vec![0; x.len()];
    for at in 0..x.len() {
        let mut to = (ROW - at % ROW) % ROW;
        for &(r, step) in axes(x.len()) {
            to += (at / step % (r - 1) + (r - 1) / 2) % (r - 1) * step;
        }
        out[to] = if at % ROW == 0 { x[at] } else { (p - x[at]) % p };
    }
    out
}

/// x to own x + all (the sum of x along the axis), along one axis.
fn along(x: &mut [u64], (r, step): (usize, usize), own: u64, all: u64, p: u64) {
    for block in x.chunks_mut((r - 1) * step) {
        for i in 0..step {
            let sum = mulm((0..r - 1).map(|k| block[k * step + i]).sum::<u64>() % p, all, p);
            (0..r - 1).for_each(|k| block[k * step + i] = (mulm(block[k * step + i], own, p) + sum) % p);
        }
    }
}

/// The slots g, times the kernel's factor, with the sum of g y over the slots equal to the inner product of η with
/// the coefficients of y.
fn to_slots(kernel: &Kernel, eta: &[u64], p: u64) -> Vec<u32> {
    let mut x = eta.to_vec();
    for &axis in axes(x.len()) {
        let over = invm(axis.0 as u64, p);
        along(&mut x, axis, over, over, p);
    }
    let mut slots = Vec::from_iter(conjugate(&x, p).iter().map(|&x| x as u32));
    kernel.ntt(&mut slots);
    kernel.smul(&mut slots, mulm(invm(ROW as u64, p), kernel.r(), p));
    slots
}

/// The weights on the coefficients of y whose inner product with them is the sum of w y over the slots.
fn from_slots(kernel: &Kernel, mut w: Vec<u32>, p: u64) -> Vec<u64> {
    kernel.intt(&mut w, ROW as u64);
    let mut x = conjugate(&Vec::from_iter(w.iter().map(|&w| w as u64)), p);
    for &axis in axes(x.len()) {
        along(&mut x, axis, axis.0 as u64, p - 1, p);
    }
    x
}

/// out -= k x.
fn take(out: &mut [u64], x: &[u64], k: u64, p: u64) {
    out.iter_mut().zip(x).for_each(|(o, &x)| *o = (*o + p - mulm(x, k, p)) % p);
}

/// The sum of half h of the terms that pass a test, each times its weight.
fn weighted(kernel: &Kernel, len: usize, terms: &[Term], h: usize, keep: impl Fn(&Term) -> bool) -> Vec<u32> {
    let (mut sum, mut one) = (vec![0; len], vec![0; len]);
    for term in terms.iter().filter(|term| term.row.count == len && keep(term)) {
        one.copy_from_slice(term.halves[h]);
        kernel.smul(&mut one, term.weight);
        kernel.add(&mut sum, &one);
    }
    sum
}

/// What the weights need of the rings and the keys' shapes.
pub struct Adjoint {
    cx: Context,
    keys: Vec<SwitchingKey>,
    factors: Vec<Vec<Vec<i64>>>,
}

impl Adjoint {
    /// Forms the tables.
    pub fn new() -> Self {
        let cx = Context::new();
        Self { factors: conjugate_factors(&cx), keys: empty_keys(), cx }
    }

    /// The sum over the terms of the weight times the inner product of η with the row's whole error, modulo the
    /// prime, as weights on the secrets and a constant. η has 61,440 values below the prime, and a row of the small
    /// ring meets one quarter of it.
    pub fn pull_back(&self, prime: u64, eta: &[u64], terms: &[Term]) -> Weights {
        assert_eq!(eta.len(), DEGREE);
        let mut out = Weights {
            main: vec![0; DEGREE],
            square: vec![0; DEGREE],
            opening: vec![0; opening::DEGREE],
            lock_keys: vec![0; LOCK_KEYS * LOCK_KEY_LEN],
            lock_products: vec![0; LOCK_KEYS * opening::DEGREE],
            signing: vec![0; POLYS * ROW],
            gamma: vec![0; ROW / 2],
            constant: 0,
        };
        self.main_rows(&mut out, prime, eta, terms);
        if terms.iter().any(|term| term.row.count == opening::DEGREE) {
            small_rows(&mut out, prime, eta, terms);
        }
        out
    }

    /// The sum of half h over the rows of the main ring under one key, with the seed rows times π.
    fn halves(&self, i: usize, terms: &[Term], h: usize, keep: impl Fn(&Term) -> bool) -> Vec<u32> {
        let kernel = &self.cx.kernels[i];
        let mut sum = weighted(kernel, DEGREE, terms, h, |t| keep(t) && t.row.kind == RowKind::Seed);
        self.cx.scale_parts(&mut sum, i, self.cx.pi(1, i));
        kernel.add(&mut sum, &weighted(kernel, DEGREE, terms, h, |t| keep(t) && t.row.kind != RowKind::Seed));
        sum
    }

    fn main_rows(&self, out: &mut Weights, p: u64, eta: &[u64], terms: &[Term]) {
        let i = place(p);
        let (kernel, mut slots) = (&self.cx.kernels[i], vec![0; DEGREE]);
        let g = to_slots(kernel, eta, p);
        kernel.mul(&mut slots, &g, &self.halves(i, terms, 0, |_| true));
        out.constant = slots.iter().map(|&x| x as u64).sum::<u64>() % p;
        // The opening key stands in the main ring as four parts, each its negative.
        kernel.mul(&mut slots, &g, &self.halves(i, terms, 1, |t| t.row.kind == RowKind::ToOpening));
        for part in from_slots(kernel, slots.clone(), p).chunks(opening::DEGREE) {
            take(&mut out.opening, part, 1, p);
        }
        kernel.mul(&mut slots, &g, &self.halves(i, terms, 1, |t| t.row.kind != RowKind::ToOpening));
        let mut plain = g;
        kernel.smul(&mut plain, invm(kernel.r(), p));
        let mut factors = vec![vec![0; DEGREE / ROW]; POLYS];
        for term in terms.iter().filter(|term| term.row.count == DEGREE) {
            let row = term.row;
            if let Some(key) = row.kind.key().map(|key| &self.keys[key]) {
                if !key.digits(key.level)[row.number].contains(&i) {
                    continue;
                }
                let special = product(PRIMES[LEVELS..LEVELS + key.special].iter().copied(), p);
                let k = mulm(term.weight, special, p);
                match &key.map {
                    // The payload reads slot to of sk at slot at, so the weight of slot at goes to slot to.
                    Some(map) => {
                        let map = map.map();
                        for at in 0..DEGREE {
                            let to = map.rows[at / ROW] as usize * ROW + map.in_row[at % ROW] as usize;
                            slots[to] = ((slots[to] as u64 + p - mulm(plain[at] as u64, k, p)) % p) as u32;
                        }
                    }
                    None if key.to_opening => take(&mut out.main, eta, k, p),
                    None => take(&mut out.square, eta, k, p),
                }
            } else if row.kind == RowKind::ConjugateKey {
                for (sum, factor) in factors.iter_mut().zip(&self.factors[row.number]) {
                    for (x, f) in sum.iter_mut().zip(factor) {
                        *x = (*x + mulm(f.rem_euclid(p as i64) as u64, term.weight, p)) % p;
                    }
                }
            } else if row.kind == RowKind::Gamma {
                take(&mut out.gamma, eta, mulm(term.weight, scaled(1, P4)[i], p), p);
            }
        }
        take(&mut out.main, &from_slots(kernel, slots, p), p - 1, p);
        if terms.iter().any(|term| term.row.kind == RowKind::ConjugateKey) {
            self.cx.scale_parts(&mut plain, i, self.cx.pi_inverse(FULL, i));
            conjugate_rows(&mut out.signing, &from_slots(kernel, plain, p), &factors, p);
        }
    }
}

impl Drop for Adjoint {
    fn drop(&mut self) {
        wipe_list(&mut self.keys);
    }
}

/// Takes the weights of the conjugate rows' payloads, whose component r is the sum over j of a factor times s_j(1/X).
fn conjugate_rows(signing: &mut [u64], u: &[u64], factors: &[Vec<u64>], p: u64) {
    for (s, factor) in signing.chunks_mut(ROW).zip(factors) {
        for (u, &f) in u.chunks(ROW).zip(factor) {
            s[0] = (s[0] + p - mulm(u[0], f, p)) % p;
            (1..ROW).for_each(|i| s[ROW - i] = (s[ROW - i] + mulm(u[i], f, p)) % p);
        }
    }
}

fn small_rows(out: &mut Weights, p: u64, eta: &[u64], terms: &[Term]) {
    let (kernel, n) = (Kernel::new(&[7, 11], p), opening::DEGREE);
    let mut slots = vec![0; n];
    for (quarter, eta) in eta.chunks(n).enumerate() {
        let c0 = weighted(&kernel, n, terms, 0, |t| t.quarter == quarter);
        let inner = c0.iter().zip(eta).map(|(&c, &e)| mulm(c as u64, e, p)).sum::<u64>();
        out.constant = (out.constant + inner) % p;
        let mut c1 = weighted(&kernel, n, terms, 1, |t| t.quarter == quarter);
        kernel.ntt(&mut c1);
        kernel.mac(&mut slots, &to_slots(&kernel, eta, p), &c1);
    }
    take(&mut out.opening, &from_slots(&kernel, slots, p), p - 1, p);
    for term in terms.iter().filter(|term| term.row.count == n) {
        let (row, eta) = (term.row, &eta[term.quarter * n..][..n]);
        let limb = row.primes.iter().position(|&x| x == p).expect("a prime of the row");
        if row.kind == RowKind::SigningKey {
            take(&mut out.signing[..FIRST_PART], eta, mulm(term.weight, scaled(1, Q)[limb], p), p);
        } else if row.kind == RowKind::Lock && limb < LIMBS && limb / 3 == row.number % 2 {
            let k = mulm(term.weight, product(row.primes[LIMBS..].iter().copied(), p), p);
            let j = row.number / 4;
            if row.number / 2 % 2 == 1 {
                take(&mut out.lock_products[j * n..][..n], eta, k, p);
            } else {
                for [at, from] in lock_runs() {
                    take(&mut out.lock_keys[j * LOCK_KEY_LEN + at..][..STRIDE], &eta[from..], k, p);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests;
