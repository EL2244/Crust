//! The preimage-proof signature in the slot, and an ideal signature for tests that run no prover.
use crate::SignatureCheck;
use base::{bytes, h2, val, Dg, Z};
use prover::circuit::*;
use std::collections::HashSet;
use std::sync::Mutex;
use values::signature::{Scheme, Session, QUERIES};
use values::{Suite, ALG_AP};

/// AP with 24 queries: 330 hash calls a check.
pub struct Ap;
impl SignatureCheck for Ap {
    type Witness = Vec<u64>;
    fn alg(&self) -> u64 {
        ALG_AP
    }
    fn copies(&self) -> bool {
        true
    }
    fn check(&self, c: &mut Cx, _: usize, w: &Vec<u64>, kd: &Dv, msg: &Dv) {
        sigrows::one_call::verify_in(c, QUERIES, kd, msg, w)
    }
}

/// What tests and benchmarks need of a scheme beside its check.
pub trait Signer: SignatureCheck {
    fn key_digest(&self, seed: &Dg) -> Dg;
    fn sign(&self, seed: &Dg, msg: &Dg, fresh: &Dg) -> Self::Witness;
}
impl Signer for Ap {
    fn key_digest(&self, seed: &Dg) -> Dg {
        Scheme::Ap.key(Suite::Sealed, seed, b"sample", &Z).kd
    }
    fn sign(&self, seed: &Dg, msg: &Dg, fresh: &Dg) -> Vec<u64> {
        let key = Scheme::Ap.key(Suite::Sealed, seed, b"sample", &Z);
        Scheme::Ap.run(Suite::Sealed, &key, msg, &Session { draw: *fresh, ..Default::default() }, Default::default())
    }
}

/// A log of what was signed. It has no circuit.
#[derive(Default)]
pub struct Ideal(Mutex<HashSet<(Dg, Dg)>>);
impl SignatureCheck for Ideal {
    type Witness = ();
    fn alg(&self) -> u64 {
        ALG_AP
    }
    fn copies(&self) -> bool {
        false
    }
    fn check(&self, c: &mut Cx, _: usize, _: &(), kd: &Dv, msg: &Dv) {
        assert!(c.mode == Mode::Native);
        c.ok &= self.0.lock().unwrap().contains(&(val(kd), val(msg)));
    }
}
impl Signer for Ideal {
    fn key_digest(&self, seed: &Dg) -> Dg {
        h2("flat.ideal", &bytes(seed))
    }
    fn sign(&self, seed: &Dg, msg: &Dg, _: &Dg) {
        self.0.lock().unwrap().insert((self.key_digest(seed), *msg));
    }
}
