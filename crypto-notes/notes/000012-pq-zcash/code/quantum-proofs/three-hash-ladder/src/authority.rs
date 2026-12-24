//! AK: the flat authority relation on H_g with r checks of ML-DSA-87, and the fact b as public input.
use crate::format::*;
use crate::hash::SHAKE;
use base::{val, with_hash, Dg};
use flat::sample::{quorum, Payment};
use flat::{fact, Form, Signed};
use mldsa::MlDsa;
pub use mldsa::Ring;
use prover::circuit::*;

pub const ID: u64 = 9;
pub type Witness = flat::Witness<mldsa::Witness>;

/// Ring::Product checks keys of class F, and Ring::Shared keys of class S.
pub struct Authority {
    pub form: Form,
    pub check: MlDsa,
}

impl Authority {
    pub fn new(ring: Ring, r: usize, shape: &str) -> (Format, Authority) {
        let a = Authority { form: Form::variant(r), check: MlDsa::new(ring, r, shape) };
        let f = Format::new(&keccak_shape(shape), ID, |c| {
            a.circuit(c, &Witness::empty(r));
        });
        (f, a)
    }
    pub fn circuit(&self, c: &mut Cx, w: &Witness) -> Dg {
        if c.mode != Mode::Native {
            c.reserve(&self.check.region);
        }
        let b = with_hash(&SHAKE, || fact(c, &self.form, &self.check, w));
        publish(c, &b);
        val(&b)
    }
    /// Evaluates every constraint without proving. Err names the checks that fail.
    pub fn holds(&self, w: &Witness) -> Result<Dg, Vec<&'static str>> {
        base::failed();
        let mut c = Cx::native();
        let b = self.circuit(&mut c, w);
        let bad = base::failed();
        if c.ok { Ok(b) } else { Err(bad) }
    }
    /// A payment of some cells from a t-of-n account, and the signatures of its first t seats.
    pub fn payment(&self, seed: u64, t: u64, n: usize, cells: usize) -> (Payment, Vec<Signed<mldsa::Witness>>) {
        with_hash(&SHAKE, || quorum(&self.form, &self.check, seed, t, n, cells))
    }
    pub fn assemble(&self, p: &Payment, given: &[Signed<mldsa::Witness>]) -> Result<Witness, flat::Refusal> {
        with_hash(&SHAKE, || p.assemble(&self.form, &self.check, given))
    }
    pub fn sample(&self, seed: u64, t: u64, n: usize, cells: usize) -> (Payment, Witness) {
        let (p, given) = self.payment(seed, t, n, cells);
        let w = self.assemble(&p, &given).unwrap();
        (p, w)
    }
}

/// The digest b that a validator computes.
pub fn digest(p: &Payment) -> Dg {
    with_hash(&SHAKE, || values::part(p.all(), &values::classes(&p.m), &values::rk_list(&p.rk)))
}
