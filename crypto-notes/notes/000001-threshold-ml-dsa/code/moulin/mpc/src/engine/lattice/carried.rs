//! The lattice engine with products by carries (specs/moulin-unaided-engine.md, section 4.4): a party keeps its term of a
//! product as its share, and sends the top digit of the term. All other steps are those of Lattice.
use super::super::multiply::Pairs;
use super::super::params::{PRODUCT_MASK, UPSILON};
use super::super::sample::{Draws, Long, residues_of};
use super::super::{Data, Engine, KeyPad, Setting, Step, project};
use super::{Lattice, key_bound, less, split, uncut};
use crate::carries;
use crate::channel::Landed;
use crate::crs::Crs;
use crate::engine::params::KEY_CUT;
use crate::error::{Abort, check};
use crate::field::Fp;
use crate::layout::Layout;
use crate::program::Program;
use crate::ring::{FIELD, I192, Modulus, N, PRIMES, Residues, slots, wide};
use crate::secret::Secret;
use crate::toss::Coin;
use crate::wire::Field;

const MODULUS: I192 = Modulus::Q1.value();

/// The engine with carries, at one party.
pub struct Carried(Lattice);

/// floor(Q1/2T), by long division of public numbers.
fn offset(parties: usize) -> I192 {
    let (mut out, mut rest) = ([0; 3], 0u128);
    for k in 0..3 {
        let part = rest << 64 | MODULUS.0[2 - k] as u128;
        out[2 - k] = (part / (2 * parties as u128)) as u64;
        rest = part % (2 * parties as u128);
    }
    I192(out)
}

/// floor(T y/Q1), for y in [0, Q1) and T up to 128, with no division of y and no branch on it.
fn digit(y: I192, parties: u64) -> u8 {
    const LOW: u32 = MODULUS.bits() - 62;
    const FACTOR: u64 = ((1 << 125) / (MODULUS.shr(LOW).low_i128() + 1)) as u64;
    // The fraction lies less than 4 under 2^61 y/Q1, so the estimate is the digit or one less.
    let fraction = (wide(y.shr(LOW).0[0], FACTOR) >> 64) as u64;
    let estimate = (wide(fraction, parties) >> 61) as u64;
    let rest = y.mul_u64(parties).sub(MODULUS.mul_u64(estimate.wrapping_add(1)));
    estimate.wrapping_add(1).wrapping_add(core::hint::black_box(rest.sign())) as u8
}

/// From ds (plus dp), ow and pm: the digits cy of one pair, and the coefficients of Y - of - pm + ow mod P.
fn keep(
    mut x: Residues,
    own: &[i128],
    pm: &(Residues, Secret<Vec<u64>>),
    of: I192,
    parties: usize,
    digits: &mut Vec<u8>,
) -> Secret<Vec<i64>> {
    x.add(&pm.0);
    x.sub(&Residues::of_wide(Modulus::Q1, own));
    for g in 0..4 {
        let (prime, row) = (PRIMES[g], x.row_mut(g));
        let shift = prime.of_big(of);
        for i in 0..N {
            row[i] = prime.add(row[i], shift);
        }
    }
    let (mut kept, shift) = (Secret::new(vec![0; N]), FIELD.of_big(of));
    for i in 0..N {
        // The lift is Y, in [0, Q1).
        let y = x.lift(i);
        digits.push(digit(y, parties as u64));
        let term = FIELD.sub(FIELD.of_big(y), shift);
        kept[i] = FIELD.add(FIELD.sub(term, pm.1[i]), FIELD.of_wide(own[i])) as i64;
    }
    kept
}

/// A party's digits, and the slots ps that it keeps, pair by pair.
fn send(
    setting: &Setting,
    crs: &Crs,
    draws: &Draws,
    ct: &[Residues],
    phases: &[i64],
    mut pairs: Pairs,
) -> (Vec<u8>, Secret<Vec<Fp>>) {
    let (count, parties) = (setting.layout.pairs(), setting.parties.len());
    let of = if setting.place == 0 { offset(parties) } else { I192::ZERO };
    let (mut digits, mut shares) =
        (Secret::new(Vec::with_capacity(N * count)), Secret::new(Vec::with_capacity(N * count)));
    for p in 0..count {
        let (x, own) = pairs.product(crs, ct, phases, setting.layout.pair(p));
        let pm = residues_of(draws, "pm", p, PRODUCT_MASK, N);
        shares.extend_from_slice(&slots(&keep(x, &own, &pm, of, parties, &mut digits)));
    }
    let mut field = Vec::new();
    carries::write(&mut field, &digits, parties);
    (field, shares)
}

impl Engine for Carried {
    const CARRIES: bool = true;

    fn fields(step: Step, layout: &Layout, parties: usize) -> Vec<Field> {
        let mut fields = Lattice::fields(step, layout, parties);
        if step == Step::Multiply {
            fields[0] = carries::field(layout, parties);
        }
        fields
    }

    fn upload(crs: &Crs, setting: Setting, draws: Draws) -> (Self, Data, Secret<Vec<Fp>>) {
        let (engine, data, shares) = Lattice::upload(crs, setting, draws);
        (Self(engine), data, shares)
    }

    fn joint_key(&mut self, landed: &Landed, at: usize, draws: Draws, pad: &KeyPad) -> Data {
        self.0.joint_key(landed, at, draws, pad)
    }

    /// The first entry holds the digits alone. The session appends the padded shares of the opened slots.
    fn multiply(
        &mut self,
        crs: &Crs,
        landed: &Landed,
        at: usize,
        toss: &Coin,
        draws: Draws,
    ) -> Result<(Data, Secret<Vec<Fp>>), Abort> {
        let engine = &mut self.0;
        engine.ko = uncut(KEY_CUT, landed.forms(at)[0], landed.common(at));
        let bound = key_bound(engine.setting.parties.len());
        let (ms, holds) = split(&engine.ko, UPSILON, bound, bound);
        check(Abort::JointKey, holds)?;
        let projections = project::write(&engine.projections(toss))?;
        let added = if engine.setting.place == 0 { ms.clone() } else { vec![0; N] };
        let w = less(Secret::new(added), &engine.own.lk);
        let pairs = Pairs::new(engine.setting.place, &engine.own.sk, &w);
        let (digits, shares) = send(&engine.setting, crs, &draws, &engine.ct, &engine.phases, pairs);
        let mut data = vec![digits];
        for i in 0..3 {
            data.push(projections[i].clone());
        }
        (engine.ms, engine.toss, engine.ym) = (ms, Some(Box::new(toss.clone())), Long::default());
        Ok((data, shares))
    }

    /// The slots of Q1 times the carries, pair by pair. The carries are public, and lie below the number of parties.
    fn slots(parties: usize, carries: &[u64]) -> Vec<Fp> {
        let (mut table, mut element, mut out) = (Vec::new(), vec![0; N], Vec::with_capacity(carries.len()));
        for carry in 0..parties as u64 {
            table.push(FIELD.of_big(MODULUS.mul_u64(carry)));
        }
        for p in 0..carries.len() / N {
            for i in 0..N {
                element[i] = table[carries[N * p + i] as usize] as i64;
            }
            out.extend_from_slice(&slots(&element));
        }
        out
    }

    fn projected(&mut self, landed: &Landed, at: usize) -> Result<(), Abort> {
        self.0.projected(landed, at)
    }

    fn commit(&mut self, crs: &Crs, toss: &Coin, program: &Program, draws: Draws) -> Result<Data, Abort> {
        self.0.commit(crs, toss, program, draws)
    }

    fn respond(&mut self, landed: &Landed, at: usize, toss: &Coin) -> Result<Data, Abort> {
        self.0.respond(landed, at, toss)
    }

    fn check(self, crs: &Crs, landed: &Landed, at: usize) -> Result<(), Abort> {
        self.0.check(crs, landed, at)
    }
}

#[cfg(test)]
mod tests;
