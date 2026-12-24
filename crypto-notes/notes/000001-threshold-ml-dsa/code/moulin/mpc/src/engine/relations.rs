//! The fields of the upload and the joint key as maps of a party's secrets, and the challenge of the final
//! check.
use super::Setting;
use super::params::{LOW, THETA, UPSILON};
use super::sample::Short;
use crate::crs::Crs;
use crate::ring::{BASE, ESCROW, Factor, I192, Modulus, N, PRIMES, Residues, TRIES};
use crate::secret::Secret;
use crate::toss::Coin;
use crate::wire::{Vector, read_long, write_long};

/// What the maps act on: a party's secrets, its masks, or the responses.
#[derive(Default)]
pub struct Values {
    pub sk: Short,
    pub uk: Short,
    /// rk by place. A party's own values are empty at the places of others.
    pub rk: Vec<Short>,
    pub ck: Short,
    pub cn: Short,
    pub lk: Short,
    /// Each value but those of lk is at most 2^bits in size.
    pub bits: u32,
}

/// The fields of the upload but the ciphertexts: their sums, their maps, or what they hold beyond the maps.
pub struct Fields {
    /// Ua by place, empty where rk is.
    pub ua: Vec<Residues>,
    pub ka: Residues,
    pub kb: Residues,
    pub ub: Residues,
    pub ca: Residues,
    pub cb: Residues,
    pub cm: Residues,
}

/// The place in (sk, uk) of coefficient i of pack(sk, uk).
fn packed(i: usize) -> usize {
    i / N * N + i % ESCROW * (N / ESCROW) + i % N / ESCROW
}

/// sk and uk from pack(sk, uk).
pub fn unpack(pack: &[i64]) -> (Short, Short) {
    let (mut sk, mut uk) = (Secret::new(vec![0; N]), Secret::new(vec![0; N]));
    for i in 0..N {
        sk[packed(i)] = pack[i];
        uk[packed(i)] = pack[N + i];
    }
    (sk, uk)
}

/// The parts 0 to 41 of an element.
fn low(x: &Residues) -> Residues {
    let mut out = Residues::zero(x.modulus, LOW * BASE);
    for g in x.modulus.first()..x.modulus.end() {
        let (from, to) = (x.row(g), out.row_mut(g));
        for i in 0..LOW * BASE {
            to[i] = from[i % BASE * (N / BASE) + i / BASE];
        }
    }
    out
}

/// Values times a gap.
fn gapped(modulus: Modulus, gap: I192, values: &[i64]) -> Residues {
    let mut out = Residues::of(modulus, values);
    out.scale(gap);
    out
}

/// Values mod Q3 that lie far below 2^63 in size, as integers.
fn integers(x: &Residues) -> Short {
    let mut out = Secret::new(vec![0; x.len]);
    for i in 0..x.len {
        out[i] = x.centred(i).low_i64();
    }
    out
}

/// os = sk^2 and on = e_1 sk + e_0 uk on a party's own values.
pub fn own_terms(x: &Values, e0: &[i64], e1: &[i64]) -> (Short, Short) {
    let (sk, uk) = (Factor::new(N, &x.sk, x.bits), Factor::new(N, &x.uk, x.bits));
    let mut on = Residues::of(Modulus::Q3, e1).times(&sk);
    on.add(&Residues::of(Modulus::Q3, e0).times(&uk));
    (integers(&Residues::of(Modulus::Q3, &x.sk).times(&sk)), integers(&on))
}

/// Kb sk + Ka uk on the summed fields, the map of Ko without its term under the gap.
pub fn key_terms(ka: &Residues, kb: &Residues, x: &Values) -> Residues {
    let mut terms = kb.times(&Factor::new(N, &x.sk, x.bits));
    terms.add(&ka.times(&Factor::new(N, &x.uk, x.bits)));
    terms
}

/// The map of Ko plus its error.
pub fn key_step(sums: &Fields, x: &Values, fk: &[i64]) -> Residues {
    let mut step = key_terms(&sums.ka, &sums.kb, x);
    step.add(&gapped(Modulus::Q2, UPSILON, &x.lk));
    step.add_integers(fk);
    step
}

impl Fields {
    pub fn empty() -> Self {
        let none = Residues::empty();
        let (ka, kb, ub, ca, cb) = (none.clone(), none.clone(), none.clone(), none.clone(), none.clone());
        Self { ua: Vec::new(), ka, kb, ub, ca, cb, cm: none }
    }

    /// Fields of zeros, with Ua at the places where x has rk.
    pub fn zero(x: &Values) -> Self {
        let mut ua = Vec::new();
        for j in 0..x.rk.len() {
            ua.push(Residues::zero(Modulus::Q3, x.rk[j].len()));
        }
        Self {
            ua,
            ka: Residues::zero(Modulus::Q2, N),
            kb: Residues::zero(Modulus::Q2, N),
            ub: Residues::zero(Modulus::Q3, 2 * N),
            ca: Residues::zero(Modulus::Q3, N),
            cb: Residues::zero(Modulus::Q3, LOW * BASE),
            cm: Residues::zero(Modulus::Q1, LOW * BASE),
        }
    }

    /// Takes away the terms of the maps in rk and ck.
    pub fn sub_open_terms(&mut self, setting: &Setting, crs: &Crs, x: &Values) {
        for j in 0..x.rk.len() {
            if !x.rk[j].is_empty() {
                let rk = Factor::new(ESCROW, &x.rk[j], x.bits);
                self.ua[j].sub(&crs.ae.times(&rk));
                self.ub.sub(&crs.escrow(setting.seed, setting.parties[j]).times(&rk));
            }
        }
        let ck = Factor::new(N, &x.ck, x.bits);
        self.ca.sub(&crs.ca.times(&ck));
        self.cb.sub(&low(&crs.cb.times(&ck)));
        self.cm.sub(&low(&crs.cm.times(&ck)));
    }

    /// Takes away the terms of the maps in sk, uk and cn.
    pub fn sub_gap_terms(&mut self, crs: &Crs, x: &Values) {
        let mut pack = Secret::new(vec![0; 2 * N]);
        for i in 0..N {
            pack[i] = x.sk[packed(i)];
            pack[N + i] = x.uk[packed(i)];
        }
        self.ka.sub(&crs.ka.times(&Factor::new(N, &x.sk, x.bits)));
        self.kb.sub(&gapped(Modulus::Q2, UPSILON, &x.sk));
        self.kb.add(&crs.ka.times(&Factor::new(N, &x.uk, x.bits)));
        self.ub.sub(&gapped(Modulus::Q3, THETA, &pack));
        self.cb.sub(&gapped(Modulus::Q3, THETA, &x.cn));
        self.cm.sub(&Residues::of(Modulus::Q1, &x.cn));
    }

    /// Minus the maps on x.
    pub fn negated_maps(setting: &Setting, crs: &Crs, x: &Values) -> Self {
        let mut out = Self::zero(x);
        out.sub_open_terms(setting, crs, x);
        out.sub_gap_terms(crs, x);
        out
    }

    /// The challenge times each field.
    pub fn times(&self, ch: &Challenge) -> Self {
        let mut ua = Vec::new();
        for j in 0..self.ua.len() {
            ua.push(ch.times_residues(&self.ua[j], ESCROW));
        }
        Self {
            ua,
            ka: ch.times_residues(&self.ka, N),
            kb: ch.times_residues(&self.kb, N),
            ub: ch.times_residues(&self.ub, ESCROW),
            ca: ch.times_residues(&self.ca, N),
            cb: ch.times_residues(&self.cb, BASE),
            cm: ch.times_residues(&self.cm, BASE),
        }
    }
}

/// The wire form of an element mod Q2, of 118 bits, without its k low bits.
pub fn cut_form(k: u32) -> Vector {
    Vector::integers(N, 118 - k)
}

/// The bytes of an element mod Q2, in [0, Q2), over 2^k and rounded.
pub fn cut(x: &Residues, k: u32) -> Vec<u8> {
    let (mut values, mut out) = (vec![0; N], Vec::new());
    for i in 0..N {
        values[i] = x.lift(i).rounded(k).low_i128() as u128;
    }
    ct::open_slice(&values);
    write_long(cut_form(k), &mut out, &values);
    out
}

/// 2^k times a sum of such fields, mod Q2.
pub fn uncut(k: u32, summed: Vector, bytes: &[u8]) -> Residues {
    let (sums, mut values) = (read_long(summed, bytes), vec![0; N]);
    for i in 0..N {
        values[i] = sums[i] as i128;
    }
    let mut x = Residues::of_wide(Modulus::Q2, &values);
    x.scale(I192::pow2(k));
    x
}

/// Centres public values and rounds them by a gap. It gives the quotients, and whether each quotient and each
/// rest keeps its bound.
pub fn split(x: &Residues, gap: I192, bound: I192, rest: I192) -> (Vec<i64>, bool) {
    // A gap is a factor below 32 times a power of two. Adding 2^62 gaps makes each value positive.
    let (shift, mut out, mut outside) = (gap.bits() - 5, vec![0; x.len], 0);
    let (factor, offset) = (gap.shr(shift).0[0] as u128, gap.shl(62).add(gap.shr(1)));
    for i in 0..x.len {
        let value = x.centred(i);
        let quotient = (value.add(offset).shr(shift).low_i128() as u128 / factor) as i64 - (1 << 62);
        out[i] = quotient;
        outside |= I192::from_i64(quotient).above(bound) | value.sub(gap.mul_i64(quotient)).above(rest);
    }
    (out, outside == 0)
}

/// The challenge ch in the base subring, with 32 coefficients 1 or -1 and 96 zeros.
pub struct Challenge([i64; BASE]);

impl Challenge {
    pub fn new(toss: &Coin) -> Self {
        let (mut stream, mut ch) = (toss.stream(0, 0), [0; BASE]);
        let signs = u32::from_le_bytes(stream.bytes());
        for i in 96..BASE {
            let (mut k, mut room) = (BASE, TRIES);
            while k > i && room > 0 {
                k = stream.bytes::<1>()[0] as usize % BASE;
                room -= 1;
            }
            if k > i {
                k = i;
            }
            ch[i] = ch[k];
            ch[k] = 1 - 2 * (signs >> (i - 96) & 1) as i64;
        }
        Self(ch)
    }

    /// ch times each element of this degree in x, whose values lie below 2^58 in size.
    pub fn times(&self, x: &[i64], degree: usize) -> Short {
        let mut out = Secret::new(vec![0; x.len()]);
        for e in 0..x.len() / degree {
            let (from, to) = (&x[degree * e..degree * (e + 1)], &mut out[degree * e..degree * (e + 1)]);
            for k in 0..BASE {
                let shift = k * (degree / BASE);
                if self.0[k] != 0 {
                    add_signed(&mut to[shift..], &from[..degree - shift], self.0[k] >> 1);
                    add_signed(&mut to[..shift], &from[degree - shift..], !(self.0[k] >> 1));
                }
            }
        }
        out
    }

    pub fn times_residues(&self, x: &Residues, degree: usize) -> Residues {
        let mut out = Residues::zero(x.modulus, x.len);
        for g in x.modulus.first()..x.modulus.end() {
            let (product, row) = (self.times(&x.centred_row(g, 0, x.len), degree), out.row_mut(g));
            for i in 0..row.len() {
                row[i] = PRIMES[g].of(product[i]);
            }
        }
        out
    }
}

/// Adds x if the mask is 0, and -x if it is all ones.
fn add_signed(sum: &mut [i64], x: &[i64], mask: i64) {
    for i in 0..x.len() {
        sum[i] = sum[i].wrapping_add((x[i] ^ mask).wrapping_sub(mask));
    }
}
