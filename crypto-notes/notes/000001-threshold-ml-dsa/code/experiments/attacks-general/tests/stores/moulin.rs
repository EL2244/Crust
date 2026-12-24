//! What the plays on majority Moulin and on its form for changing committees share.
#![allow(dead_code)]
use crate::stores::{forges, s1_from};
use harness::{Hop, Meter};
use mldsa::ring::reduce_signed;
use moulin_core::field::{Fp, Scalar};
use moulin_core::fips::PublicKey;
use moulin_core::shamir::{lagrange, numbers};
use std::cell::RefCell;
use std::rc::Rc;

/// The values modulo P of s1 and s2, which stand first in a share.
pub const KEY: usize = 2_816;

/// The values at x of the polynomials of least degree through these points.
pub fn through<F: Scalar>(points: &[(u8, Vec<F>)], x: u8) -> Vec<F> {
    let at = Vec::from_iter(points.iter().map(|p| p.0));
    let weights = lagrange(&numbers::<F>(&at), F::small(x as i64));
    let value = |k: usize| points.iter().zip(&weights).fold(F::ZERO, |sum, (p, &w)| sum + w * p.1[k]);
    (0..points[0].1.len()).map(value).collect()
}

/// A run opens the key less a mask, and each party sends its share less its point of the mask. The adversary has the
/// shares of f corrupt parties and a share that it takes for the victim's. This gives f + 1 points of the mask, so the
/// point of another honest party, its share, and the key.
pub fn key_from_opening(
    corrupt: &[(u8, Vec<Fp>)],
    victim: (u8, Vec<Fp>),
    other: u8,
    sent: impl Fn(u8) -> Option<Vec<Fp>>,
) -> Option<Vec<Fp>> {
    let mask = |(i, share): &(u8, Vec<Fp>)| {
        Some((*i, Vec::from_iter(share.iter().zip(sent(*i)?).map(|(&x, y)| x - y))))
    };
    let masks = corrupt.iter().chain([&victim]).map(mask).collect::<Option<Vec<_>>>()?;
    let share = Vec::from_iter(through(&masks, other).iter().zip(sent(other)?).map(|(&x, y)| x + y));
    Some(through(&[corrupt, &[(other, share)]].concat(), 0))
}

/// Whether the values at these places, taken as coefficients of s1 and s2, give a key that forges.
pub fn forges_from(key: &PublicKey, values: &[Fp], known: impl Fn(usize) -> bool) -> bool {
    let known = Vec::from_iter((0..KEY).map(|k| known(k).then(|| reduce_signed(values[k].centred()))));
    let a = mldsa::sample::expand_a(mldsa::Set::MlDsa65, key.matrix().rho());
    let t = Vec::from_iter(key.t().iter().map(|x| x.value()));
    s1_from(&a, &t, &known).is_some_and(|s1| forges(key.bytes(), &s1))
}

/// All messages that pass the coordinator.
pub type Seen = Rc<RefCell<Vec<(Hop, Vec<u8>)>>>;

/// A meter that keeps a copy of each message.
pub fn listening(parties: usize) -> (Meter, Seen) {
    let (mut meter, seen) = (Meter::new(parties), Seen::default());
    let copy = seen.clone();
    meter.tamper(move |hop, message| {
        copy.borrow_mut().push((hop, message.clone()));
        Some(message)
    });
    (meter, seen)
}
