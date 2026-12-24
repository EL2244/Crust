//! The signature slot: the preimage-proof signature (AP) with the keys and the randomness rule of A.1,
//! and two stand-ins for tests.
use crate::suite::*;
use base::{bytes, chk, hk_in, val, words, Dg, A, Z};
use prover::circuit::*;
use sigrows::one_call as ap;
use std::collections::HashSet;
use std::sync::{Mutex, OnceLock};

/// Queries of the parameter set.
pub const QUERIES: usize = 24;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scheme {
    Ap,
    /// A log of what was signed; native checks only.
    Ideal,
    /// One hash call that shows the key: no signature, but small enough for toy shapes.
    Preimage,
}

/// A member's secrets and its leaf.
#[derive(Clone, Debug)]
pub struct Key {
    pub ask: Dg,
    pub ck: Dg,
    pub kd: Dg,
    pub uw: Dg,
}

/// What the signing randomness hashes beside the key digest, the set and the message.
#[derive(Clone, Copy, Debug, Default)]
pub struct Session {
    /// digest of the measured firmware, its table and the hardware model
    pub firmware: Dg,
    pub request: Dg,
    /// 256 bits drawn after the approval
    pub draw: Dg,
}

pub type Signature = Vec<u64>;

fn log() -> &'static Mutex<HashSet<(Dg, Dg)>> {
    static L: OnceLock<Mutex<HashSet<(Dg, Dg)>>> = OnceLock::new();
    L.get_or_init(Default::default)
}

/// The masks and the tag that compares two runs: one call of F under ck.
pub fn coins(su: Suite, ck: &Dg, kd: &Dg, msg: &Dg, s: &Session) -> Vec<u64> {
    let fields = [*kd, ap::set_id(QUERIES), s.firmware, *msg, s.request, s.draw].concat();
    words(&su.seeded(ck, "coin", &[&bytes(&fields)], 8 * ap::mask_len(QUERIES) + 32))
}

impl Scheme {
    pub fn key_digest(self, ask: &Dg) -> Dg {
        match self {
            Scheme::Ap => ap::akey(ask),
            _ => kh("pre", ask),
        }
    }
    /// ask, ck and uw hash the seed, the path and tv, and never the firmware.
    pub fn key(self, su: Suite, seed: &Dg, path: &[u8], tv: &Dg) -> Key {
        let [ask, ck, uw] = ["ask", "ck", "uw"].map(|t| digest(&su.seeded(seed, t, &[path, &bytes(tv)], 32)));
        Key { kd: self.key_digest(&ask), ask, ck, uw }
    }
    /// One run of the signer. fault is a test hook.
    pub fn run(self, su: Suite, k: &Key, msg: &Dg, s: &Session, fault: ap::Ch) -> Signature {
        match self {
            Scheme::Ap => {
                let kd = ap::akey(&k.ask);
                let c = coins(su, &k.ck, &kd, msg, s);
                let ch = ap::Ch { strict: true, ..fault };
                ap::prove_masked(QUERIES, &k.ask, &kd, msg, &c[..ap::mask_len(QUERIES)], ch).0
            }
            Scheme::Ideal => {
                log().lock().unwrap().insert((k.kd, *msg));
                vec![1]
            }
            Scheme::Preimage => k.ask.to_vec(),
        }
    }
    /// Two runs; nothing leaves unless they agree.
    pub fn sign(self, su: Suite, k: &Key, msg: &Dg, s: &Session) -> Option<Signature> {
        let [a, b] = [0, 1].map(|_| self.run(su, std::hint::black_box(k), msg, s, Default::default()));
        (a == b && !a.is_empty()).then_some(a)
    }
    /// The public filler of an idle check: key digest and signature on the message Z.
    pub fn filler(self) -> &'static (Dg, Signature) {
        static F: [OnceLock<(Dg, Signature)>; 3] = [const { OnceLock::new() }; 3];
        F[self as usize].get_or_init(|| {
            let k = self.key(Suite::Sealed, &Z, b"filler", &Z);
            (k.kd, self.sign(Suite::Sealed, &k, &Z, &Session::default()).unwrap())
        })
    }
    /// The signature check.
    pub fn check_in(self, c: &mut Cx, kd: &Dv, msg: &Dv, sig: &[u64]) {
        chk(c, "sig.check", |c| match self {
            Scheme::Ap => ap::verify_in(c, QUERIES, kd, msg, sig),
            Scheme::Ideal => {
                assert!(c.mode == Mode::Native);
                c.ok &= sig == [1] && log().lock().unwrap().contains(&(val(kd), val(msg)));
            }
            Scheme::Preimage => {
                let mut s = sig.to_vec();
                s.resize(4, 0);
                let d = hk_in(c, "pre", &[A::N(&s)]).1;
                c.eqd(&d, kd);
            }
        })
    }
    pub fn verify(self, kd: &Dg, msg: &Dg, sig: &[u64]) -> bool {
        let mut c = Cx::native();
        let (k, m) = (c.cd(kd), c.cd(msg));
        self.check_in(&mut c, &k, &m, sig);
        base::failed();
        c.ok
    }
}
