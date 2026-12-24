//! The first part of the packed check (step 2 of section 5 of the packed form), built from the relations that
//! the parties of S logged by PackedReveal. A square's relation becomes two, (a - ϱ)(a + ϱ) + v = 0 and ϱ̄ϱ +
//! v - 1 = 0, so that with v = 0 they state a·a = ϱ·ϱ and ϱ̄ϱ = 1. A masked relation's linear term v becomes
//! v less its output: v has the mask taken off, and the output is the returned value. x then ends with the
//! weighted sum of the linear terms and with one element for each polynomial i of a unit, which carries the
//! mixed outputs. y ends with 1 and with zeros in those c places. The public factors Ω_0 to Ω_(c - 1), called
//! Υ_i in the specification, lie in Kp = F_P\[Z\]/(Z^8 - 7), so they are returned apart as the tail.
use crate::field::{Fp, Kp};
use crate::hadamard::SYLVESTER;
use crate::secret::Secret;

use super::reveal::Kind;
use super::weights::{by_slots, omega, power};

/// What the first part reads of the relations that the parties of S revealed, in order of Reveal.
///
/// A square's outputs are the root ϱ for each of its values and then its inverse ϱ̄ for each. A relation
/// whose `Kind::side` is 1 or 2 has k outputs for each value, with value j's output for slot s at k j + s.
/// Every other relation has one output for each value.
pub trait Reveals {
    /// The number of revealed relations.
    fn reveals(&self) -> usize;
    fn kind(&self, reveal: usize) -> Kind;
    /// The number of values of a relation, which is the length of its linear term v.
    fn values(&self, reveal: usize) -> usize;
    /// The number of product pairs of each value, which is 0 for ties and for the bits `r < P`.
    fn pairs(&self, reveal: usize) -> usize;
    /// The party's share of factor `side` (0 or 1) of pair `p` of value `i`.
    fn pair(&self, reveal: usize, p: usize, side: usize, i: usize) -> Fp;
    /// The party's share of the linear term v at value `i`.
    fn v(&self, reveal: usize, i: usize) -> Fp;
    /// The party's share of output `i`.
    fn out(&self, reveal: usize, i: usize) -> Fp;
}

/// The vectors x and y and the share of z of the first part, on the party's shares, with the weight from
/// which the second part's weights continue.
pub struct FirstPart {
    /// Relation j weighs r^(j + 1) on its first factors, and a square takes two numbers. Then come the
    /// weighted sum of the linear terms and the c sums of mixed outputs.
    pub x: Secret<Vec<Kp>>,
    /// The second factors, with 1 at `at - 1` and 0 in the tail's places.
    pub y: Secret<Vec<Fp>>,
    /// The place of Ω_0 in y, where the tail starts.
    pub at: usize,
    /// The public values Ω_0 to Ω_(c - 1) at the party's index.
    pub tail: Vec<Kp>,
    /// The weighted sum over slots of the outputs of relations on side 1 or 2, which is the first part's
    /// share of z. Only a signer holds all of it.
    pub z: Secret<Vec<Kp>>,
    /// r to the power of the number of the first part's relations, the weight at which the second part
    /// starts.
    pub top: Kp,
}

/// Adds one relation with a single pair: its two factors under its weight go to x and y, and its weighted
/// linear term goes to the running sum.
fn add_claim(x: &mut Vec<Kp>, y: &mut Vec<Fp>, rest: &mut Kp, weight: Kp, pair: [Fp; 2], v: Fp) {
    x.push(weight.scale(pair[0]));
    y.push(pair[1]);
    *rest = *rest + weight.scale(v);
}

/// Weighs the revealed relations into x, y and z, and computes the tail. `factors` holds ς^(s + 1) for each
/// slot s, `slots` holds the slot points and `at` is the party's index. x and y are padded with zeros to
/// `length` entries.
pub fn first_part<S: Reveals>(
    reveals: &S,
    r: Kp,
    factors: &[Kp],
    slots: &[Fp],
    at: Fp,
    length: usize,
) -> FirstPart {
    let k = factors.len();
    let c = SYLVESTER.div_ceil(k);
    let (mut x, mut y) = (Secret::new(Vec::with_capacity(length)), Secret::new(Vec::with_capacity(length)));
    let (mut rest, mut z, mut weight, mut claims) = (Kp::zero(), Kp::zero(), r, 0u64);
    // The sums of the mixed outputs come from dealt masks, so they are wiped as they are freed.
    let (mut mixes, mut mixed) = (Secret::new(vec![Kp::zero(); c]), 0usize);
    let (mut unit, matrix) = (Kp::zero(), r.matrix());
    for reveal in 0..reveals.reveals() {
        let (kind, count, pairs) = (reveals.kind(reveal), reveals.values(reveal), reveals.pairs(reveal));
        if kind.side() > 0 {
            let mut outs = Secret::new(Vec::with_capacity(k * count));
            for i in 0..k * count {
                outs.push(reveals.out(reveal, i));
            }
            z = z + by_slots(r, claims + 1, factors, &outs);
        }
        for i in 0..count {
            let v = reveals.v(reveal, i);
            match kind {
                Kind::Square => {
                    let (a, root, over) = (
                        reveals.pair(reveal, 0, 0, i),
                        reveals.out(reveal, i),
                        reveals.out(reveal, count + i),
                    );
                    add_claim(&mut x, &mut y, &mut rest, weight, [a - root, a + root], v);
                    weight = weight.under(&matrix);
                    add_claim(&mut x, &mut y, &mut rest, weight, [over, root], v - Fp::ONE);
                    claims += 1;
                }
                _ => {
                    for p in 0..pairs {
                        x.push(weight.scale(reveals.pair(reveal, p, 0, i)));
                        y.push(reveals.pair(reveal, p, 1, i));
                    }
                    let lessened = if let Kind::Masked = kind { v - reveals.out(reveal, i) } else { v };
                    rest = rest + weight.scale(lessened);
                }
            }
            if let Kind::Mixed = kind {
                if mixed % c == 0 {
                    unit = weight;
                }
                mixes[mixed % c] = mixes[mixed % c] - unit.scale(reveals.out(reveal, i));
                mixed += 1;
            }
            weight = weight.under(&matrix);
            claims += 1;
        }
    }
    x.push(rest);
    y.push(Fp::ONE);
    let place = y.len();
    for i in 0..c {
        x.push(mixes[i]);
        y.push(Fp::ZERO);
    }
    assert!(x.len() <= length, "x and y hold all products of the first part");
    x.resize(length, Kp::zero());
    y.resize(length, Fp::ZERO);
    FirstPart {
        x,
        y,
        at: place,
        tail: omega(r, factors, slots, at),
        z: Secret::new(vec![z]),
        top: power(r, claims),
    }
}
