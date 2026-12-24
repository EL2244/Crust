//! The linear forms of the steps. A signer reads them on its shares, and the coordinator on its sums of rows.
use crate::four;
use crate::profile::Profile;
use frazil::profile::GAMMA;
use mldsa::ring;
use moulin_core::pick::Pick;
use seed_engine::k::K;
use seed_engine::large;
use zeroize::Zeroize;

/// Values modulo P and in K.
#[derive(Clone, Default)]
pub struct Both {
    /// Modulo P.
    pub p: Vec<u64>,
    /// In K.
    pub k: Vec<K>,
}

impl Drop for Both {
    fn drop(&mut self) {
        self.p.zeroize();
        for i in 0..self.k.len() {
            self.k[i].0.zeroize();
        }
    }
}

impl Both {
    /// Zeros.
    pub fn zeros(lens: [usize; 2]) -> Both {
        Both { p: vec![0; lens[0]], k: vec![K::ZERO; lens[1]] }
    }

    /// Adds weight times x.
    pub fn add(&mut self, x: &Both, weight: &(u64, K)) {
        for i in 0..x.p.len() {
            self.p[i] = large::add(self.p[i], large::mul(x.p[i], weight.0));
        }
        for i in 0..x.k.len() {
            self.k[i] = self.k[i].plus(&x.k[i].times(&weight.1));
        }
    }
}

/// The values of an enrolment.
#[derive(Default)]
pub struct Enrolled {
    /// s_1.
    pub s1: Vec<u32>,
    /// g_0 Gamma and lambda, and lambda'.
    pub wires: Both,
    /// lambda g_0 Gamma.
    pub products: Both,
}

impl Drop for Enrolled {
    fn drop(&mut self) {
        self.s1.zeroize();
    }
}

/// The lengths of the wires of an enrolment.
pub const KEY_WIRES: [usize; 2] = [GAMMA + 4, 1];
/// The lengths of its products.
pub const KEY_PRODUCTS: [usize; 2] = [4 * GAMMA, 0];

/// T(c) on coordinate at of values with this many coordinates.
fn number(pick: &Pick, u: &[u64], gamma: &[u64], (at, width): (usize, usize)) -> u64 {
    let mut sum = 0u64;
    for i in 0..256 + GAMMA {
        let (x, by) = if i < 256 {
            (u[width * i + at], pick.c[i])
        } else {
            (gamma[width * (i - 256) + at], pick.cc[i - 256] * if i == 256 { 1 } else { 2 })
        };
        let x = if by < 0 { large::P.wrapping_sub(x) } else { x };
        sum = sum.wrapping_add(x.wrapping_mul(by.unsigned_abs()));
    }
    large::reduce(sum as u128)
}

/// T(c) + r.
pub fn mask(pick: &Pick, u: &[u64], key: &Enrolled, wires: &Both) -> u64 {
    large::add(number(pick, u, &key.wires.p, (0, 1)), wires.p[0])
}

/// Both values of Open for a told D.
pub fn open(p: &Profile, pick: &Pick, d: u64, lu: &[u64], key: &Enrolled, kit: &[Both; 2]) -> Both {
    let mut out = Both::zeros([4, 1]);
    for c in 0..4 {
        let sum = large::add(number(pick, lu, &key.products.p, (c, 4)), kit[1].p[c]);
        out.p[c] = large::sub(sum, large::add(large::mul(d, key.wires.p[GAMMA + c]), kit[0].p[1 + c]));
    }
    out.k[0] = key.wires.k[0].plus(&kit[1].k[2 * p.keepers() + p.inner.first_cell(d)]).plus(&kit[0].k[0]);
    out
}

/// The factors times the check values, for told values e.
pub fn answer(p: &Profile, e: &Both, kit: &[Both; 2]) -> Both {
    let mut out = Both::zeros([6 * p.keepers(), 2 * p.keepers()]);
    for i in 0..p.keepers() {
        let product = four::circ(&kit[0].p[5 + 8 * i..], &e.p);
        for c in 0..6 {
            out.p[6 * i + c] = large::add(product[c], kit[1].p[4 + 6 * i + c]);
        }
    }
    for i in 0..out.k.len() {
        out.k[i] = kit[0].k[1 + i].times(&e.k[0]).plus(&kit[1].k[i]);
    }
    out
}

/// Adds c s_1.
pub fn respond(pick: &Pick, s1: &[u32], to: &mut [u32]) {
    for k in 0..256 {
        for i in 0..if pick.c[k] == 0 { 0 } else { to.len() } {
            let (from, plus) = ((i + 256 - k) % 256 + i / 256 * 256, (i % 256 >= k) == (pick.c[k] > 0));
            to[i] = if plus { ring::add(to[i], s1[from]) } else { ring::sub(to[i], s1[from]) };
        }
    }
}
