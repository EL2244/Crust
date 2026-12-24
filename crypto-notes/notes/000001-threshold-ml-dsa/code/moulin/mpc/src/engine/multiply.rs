//! The multiply step: each party's share of the product of each pair of ciphertexts, and the coordinator's
//! decoding.
use super::Setting;
use super::params::{NOISE, PRODUCT_MASK, product_bits};
use super::recent::Recent;
use super::sample::{Draws, residues_of, uniform};
use crate::crs::Crs;
use crate::field::{Fp, P};
use crate::ring::{AUX, Evals, FIELD, I192, Modulus, N, PRIMES, Residues, Sums, from_slots, slots, wide};
use crate::secret::Secret;
use crate::wire::Vector;

/// -Q1 mod P.
const MINUS_Q: u64 = 13_444_305_554_346;

/// The inverse of P mod Q1.
const OVER_P: I192 = I192([0x1896_fe2a_2f89_83b3, 0xf93f_0b42_955f_1808, 0xf_c6ae_4059]);

/// The wire form of a party's share of one pair.
pub fn form(parties: usize) -> Vector {
    let bits = product_bits(parties);
    Vector { count: N, bits, modulus: 1 << bits }
}

/// A phase is the noise less a residue of prime 0, and a product of two phases sums N terms.
const PHASE_BITS: u32 = 52;
pub const OWN_BITS: u32 = 2 * PHASE_BITS + 14;
const _: () =
    assert!(NOISE.top().add(I192::pow2(49)).less(I192::pow2(PHASE_BITS)) != 0, "a phase fits its bits");

/// A coefficient of A A' w sums N^2 products of three residues below 2^49, and the other terms are far
/// smaller.
const PAIR_BITS: u32 = 3 * 49 + 2 * 14 + 1;

/// The product ow of a party's own two phases, over the integers.
pub fn own_product(phase: &Evals, other: &Evals) -> Secret<Vec<i128>> {
    let mut own = Sums::zero(N, OWN_BITS, N);
    own.add_product(phase, other);
    own.integers()
}

/// The transforms of one ciphertext: A, ct and A sk for each prime of Q1, and the party's phase.
struct Side {
    a: Vec<Evals>,
    ct: Vec<Evals>,
    keyed: Vec<Evals>,
    phase: Evals,
}

/// What a party multiplies the pairs by.
pub struct Pairs {
    /// All ones at place 0, which adds the public terms, and else 0.
    first: u64,
    /// sk, and w for each prime, both raised: w is ms - lk at place 0 and -lk at the others.
    sk: Evals,
    w: Vec<Evals>,
    recent: Recent,
    sides: Vec<Side>,
}

impl Pairs {
    pub fn new(place: usize, sk: &[i64], w: &[i64]) -> Self {
        let (residues, mut raised) = (Residues::of(Modulus::Q1, w), Vec::new());
        for g in 0..4 {
            raised.push(Evals::of(N, PAIR_BITS, &residues.centred_row(g, 0, N)).raised());
        }
        let (first, sk) = (if place == 0 { u64::MAX } else { 0 }, Evals::of(N, PAIR_BITS, sk).raised());
        Self { first, sk, w: raised, recent: Recent::new(), sides: Vec::new() }
    }

    /// The position of ciphertext k among the kept sides.
    fn side(&mut self, crs: &Crs, ct: &[Residues], phases: &[i64], k: usize) -> usize {
        let (at, fresh) = self.recent.position(k);
        if fresh {
            let phase = Evals::of(N, OWN_BITS, &phases[N * k..N * (k + 1)]);
            let mut side = Side { a: Vec::new(), ct: Vec::new(), keyed: Vec::new(), phase };
            for g in 0..4 {
                side.a.push(Evals::of(N, PAIR_BITS, &crs.a(k).centred_row(g, 0, N)));
                side.ct.push(Evals::of(N, PAIR_BITS, &ct[k].centred_row(g, 0, N)));
                side.keyed.push(side.a[g].times(&self.sk));
            }
            if at == self.sides.len() { self.sides.push(side) } else { self.sides[at] = side }
        }
        at
    }

    /// ds(sk, lk) mod Q1, plus dp at place 0, and ow.
    pub fn product(
        &mut self,
        crs: &Crs,
        ct: &[Residues],
        phases: &[i64],
        pair: [usize; 2],
    ) -> (Residues, Secret<Vec<i128>>) {
        let x = self.side(crs, ct, phases, pair[0]);
        let y = self.side(crs, ct, phases, pair[1]);
        let mut out = Residues::zero(Modulus::Q1, N);
        for g in 0..4 {
            self.terms(g, x, y).residues(PRIMES[g], out.row_mut(g));
        }
        (out, own_product(&self.sides[x].phase, &self.sides[y].phase))
    }

    /// A A' w - ct A' sk - ct' A sk, plus ct ct' at place 0, on the residues of prime number g.
    fn terms(&self, g: usize, x: usize, y: usize) -> Sums {
        let (x, y, mut sum) = (&self.sides[x], &self.sides[y], Sums::zero(N, PAIR_BITS, N));
        for c in 0..sum.primes {
            let (a, ct, keyed) = (&x.a[g].row(c)[..N], &x.ct[g].row(c)[..N], &x.keyed[g].row(c)[..N]);
            let (a2, ct2, keyed2) = (&y.a[g].row(c)[..N], &y.ct[g].row(c)[..N], &y.keyed[g].row(c)[..N]);
            let (aux, w, out) = (&AUX[c], &self.w[g].row(c)[..N], &mut sum.row_mut(c)[..N]);
            for i in 0..N {
                let mut open = wide(aux.reduce(wide(a[i], a2[i])), w[i]);
                open = open.wrapping_add(wide(aux.prime.wrapping_sub(ct[i]), keyed2[i]));
                open = open.wrapping_add(wide(aux.prime.wrapping_sub(ct2[i]), keyed[i]));
                out[i] = aux.reduce(open.wrapping_add(wide(ct[i] & self.first, ct2[i])));
            }
        }
        sum
    }
}

/// round(2^b x/Q1) mod 2^b, for x in [0, Q1) and b up to 56, with no division of x and no branch on it.
pub fn top_bits(x: I192, b: u32) -> u64 {
    const MODULUS: I192 = Modulus::Q1.value();
    const LOW: u32 = MODULUS.bits() - 62;
    const FACTOR: u64 = ((1 << 125) / (MODULUS.shr(LOW).low_i128() + 1)) as u64;
    // The top 62 bits of x times the factor lie just under 2^125 x/Q1, so the estimate is the result or one
    // less.
    let estimate = (wide(x.shr(LOW).0[0], FACTOR).wrapping_add(1 << (124 - b)) >> (125 - b)) as u64;
    // The result is the quotient of 2^(b + 1) x + Q1 by 2 Q1. The rest is below 4 Q1 in size, so it is exact
    // mod 2^192.
    let rest = x.shl(b + 1).sub(MODULUS.mul_u64((estimate << 1) | 1));
    estimate.wrapping_add(1).wrapping_add(core::hint::black_box(rest.sign())) & ((1 << b) - 1)
}

/// The values hw of pair p, which are 0 at the opened slots.
fn hiding(setting: &Setting, draws: &Draws, p: usize) -> Secret<Vec<Fp>> {
    let (mut hw, start) = (uniform(draws, "hm", p, N), setting.layout.products().start + N * p);
    let opened = setting.layout.opened_in(p);
    for r in 0..opened.len() {
        for place in opened[r].start..opened[r].end {
            hw[place - start] = Fp::ZERO;
        }
    }
    hw
}

/// Turns ds (plus dp) into pf = ds - ow + near(pm, ow + hm), where near adds the centred residue of ow + hm -
/// pm mod P.
fn mask(x: &mut Residues, own: &[i128], hm: &[i64], draws: &Draws, p: usize) {
    let (pm, pm_mod_p) = residues_of(draws, "pm", p, PRODUCT_MASK, N);
    let mut rest = Secret::new(vec![0i128; N]);
    for i in 0..N {
        let target = FIELD.add(FIELD.of_wide(own[i]), FIELD.raise(hm[i]));
        rest[i] = (FIELD.centre(FIELD.sub(target, pm_mod_p[i])) as i128).wrapping_sub(own[i]);
    }
    x.add(&pm);
    x.add(&Residues::of_wide(Modulus::Q1, &rest));
}

/// A party's field of products, and its shares, the slots of -hm, pair by pair.
pub fn send(
    setting: &Setting,
    crs: &Crs,
    draws: &Draws,
    ct: &[Residues],
    phases: &[i64],
    mut pairs: Pairs,
) -> (Vec<u8>, Secret<Vec<Fp>>) {
    let (count, form) = (setting.layout.pairs(), form(setting.parties.len()));
    let (mut field, mut shares) =
        (Vec::with_capacity(form.len() * count), Secret::new(Vec::with_capacity(N * count)));
    let (minus_n, mut sent) = (Fp::reduce(P - N as u64), vec![0; N]);
    for p in 0..count {
        let hw = hiding(setting, draws, p);
        for i in 0..N {
            shares.push(hw[i] * minus_n);
        }
        let (mut x, own) = pairs.product(crs, ct, phases, setting.layout.pair(p));
        mask(&mut x, &own, &from_slots(&hw), draws, p);
        x.scale(OVER_P);
        for i in 0..N {
            sent[i] = top_bits(x.lift(i), form.bits);
        }
        ct::open_slice(&sent);
        form.write_words(&mut field, &sent);
    }
    (field, shares)
}

/// The coordinator's decoding: the slots of -Q1 round(P sum/2^b), pair by pair.
pub fn decode(parties: usize, sums: &[u64]) -> Vec<Fp> {
    let (b, mut element, mut out) = (product_bits(parties), vec![0; N], Vec::with_capacity(sums.len()));
    for p in 0..sums.len() / N {
        for i in 0..N {
            let rounded = ((wide(P, sums[N * p + i]) + (1 << (b - 1))) >> b) as u64;
            element[i] = FIELD.mul(rounded, MINUS_Q) as i64;
        }
        out.extend_from_slice(&slots(&element));
    }
    out
}

#[cfg(test)]
mod tests;
