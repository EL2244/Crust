//! The two signature schemes: 0 is the preimage-proof signature with 24 queries, 1 the line signature.
use crate::{line, line_gadget};
use auth::one_call;
use base::*;
use prover::circuit::*;
use std::sync::OnceLock;

/// The words that name the schemes in a policy: 1 and X.
pub const ALG: [u64; 2] = [1, 2];
const QUERIES: usize = 24;
pub type Sig = Vec<u64>;

pub struct Key {
    pub scheme: usize,
    pub ak: Dg,
    secret: (Dg, Dg),
    line: Option<line::Key>,
}

pub fn gen(scheme: usize, seed: &Dg) -> Key {
    if scheme == 0 {
        let secret = one_call::derive(seed, &[1, 0, 0, 0]);
        return Key { scheme, ak: one_call::akey(&secret.0), secret, line: None };
    }
    let k = line::gen(line::Set::Four, &bytes(seed));
    Key { scheme, ak: line::Set::Four.akof(&k.kap), secret: (Z, Z), line: Some(k) }
}

pub fn sign(k: &Key, m: &Dg, fresh: &Dg) -> Sig {
    match &k.line {
        None => one_call::prove(QUERIES, &k.secret.0, &k.ak, m, &k.secret.1, one_call::Ch { strict: true, rnd: *fresh, ..Default::default() }).0,
        Some(l) => line::sign_r(line::Set::Four, l, m, fresh, &|_, _, _| ()),
    }
}

/// The checks "vf0" and "vf1" are the two verifiers. Deleting one models a verifier with a flaw.
pub fn verify_in(c: &mut Cx, scheme: usize, ak: &Dv, m: &Dv, s: &[u64]) {
    chk(c, ["vf0", "vf1"][scheme], |c| match scheme {
        0 => one_call::verify_in(c, QUERIES, ak, m, s),
        _ => line_gadget::verify_in(c, line::Set::Four, line_gadget::Fr::Fold, ak, m, s),
    })
}

pub fn verify(scheme: usize, ak: &Dg, m: &Dg, s: &[u64]) -> bool {
    let mut c = Cx::native();
    let (a, m) = (c.cd(ak), c.cd(m));
    verify_in(&mut c, scheme, &a, &m, s);
    failed();
    c.ok
}

/// The public filler of a scheme: a key and its signature on the zero message.
pub fn filler(scheme: usize) -> &'static (Dg, Sig) {
    static F: [OnceLock<(Dg, Sig)>; 2] = [OnceLock::new(), OnceLock::new()];
    F[scheme].get_or_init(|| {
        let k = gen(scheme, &Z);
        (k.ak, sign(&k, &Z, &Z))
    })
}
