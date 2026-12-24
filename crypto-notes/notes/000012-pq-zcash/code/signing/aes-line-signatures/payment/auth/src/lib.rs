//! The crate `auth` of the BLAKE3 proof system, with two more rules for the authorization part of a payment's circuit.
pub use auth::*;
use base::*;
pub use line::{line::Set, line_gadget::Fr};
use prover::circuit::*;
use std::sync::Mutex;

#[derive(Clone, Copy)]
pub enum Rule {
    /// Check a line signature for each signer.
    Line(Set, Fr),
    /// Stand in for a verifier of a given size: hash calls, then gates for products, gates for sums of products, and words.
    Pad([usize; 4]),
}
static RULE: Mutex<Option<(Rule, usize)>> = Mutex::new(None);
/// Selects the rule and the number of signers, one or two, for the whole process.
pub fn select(rule: Rule, signers: usize) {
    *RULE.lock().unwrap() = Some((rule, signers))
}

/// A chain of hash calls on fresh words, and the given numbers of gates and words, each tied to the one before.
fn pad_in(c: &mut Cx, [calls, products, dots, words]: [usize; 4], m: &Dv) {
    let mut s = m.clone();
    for i in 0..calls {
        let (t, k) = (c.ck(13 << 54 | i as u64), s.clone());
        s = c.h(&t, &std::array::from_fn(|j| if j < 4 { In::Wire(&k[j]) } else { In::New(j as u64) })).1;
    }
    let start = c.n.aux;
    let mut x = Fv::pack(&s[..3]);
    for i in 0..products + dots {
        let n = if i < products { 1 } else { 8 };
        let v = if n == 1 { x.v * x.v } else { Default::default() };
        let y = Fv::pack(&if c.n.aux + 3 <= start + words { v.0.map(|w| c.word(w)) } else { v.0.map(|w| c.ck(w)) });
        if n == 1 { c.enforce(&x, &x, &y) } else { c.dot_eq(&[(&x, &x); 8], &y) }
        x = y.add(&x);
    }
    while c.n.aux < start + words {
        c.word(0);
    }
}

/// Opens the policy to a pair of keys, computes the message and checks the signatures. Returns the policy's root.
pub fn auth_in(c: &mut Cx, w: &AuthWit, sighash: &Dv, lo: &Kv, hi: &Kv, h: &Kv, expiry: &Kv) -> Dv {
    let Some((rule, n)) = *RULE.lock().unwrap() else { return auth::auth_in(c, w, sighash, lo, hi, h, expiry) };
    let (ak, pol) = leaf_in(c, w, h, expiry);
    let m = hk_in(c, "msg", &[A::W(sighash), A::W(&[lo.clone(), hi.clone()])]).1;
    if n == 1 {
        chk(c, "auth.one_same", |c| for i in 0..4 { c.eqk(&ak[i], &ak[4 + i]) });
    }
    for i in 0..n {
        match rule {
            Rule::Line(z, f) => line::line_gadget::verify_in(c, z, f, &ak[4 * i..4 * i + 4], &m, &one_call::unpack(&w.sig[i])),
            Rule::Pad(p) => pad_in(c, p, &m),
        }
    }
    pol
}

/// One or two line keys, from fixed seeds, under a policy with a single leaf.
pub struct LineSigner {
    set: Set,
    keys: [line::line::Key; 2],
    policy: Policy,
}
impl LineSigner {
    pub fn new(set: Set, signers: usize) -> LineSigner {
        let keys = [0, signers as u8 - 1].map(|i| line::line::gen(set, &[i]));
        let policy = Policy::new(vec![Leaf::pair(set.akof(&keys[0].kap), set.akof(&keys[1].kap))], [5; 4]);
        LineSigner { set, keys, policy }
    }
}
impl Signer for LineSigner {
    fn pol(&self) -> Dg {
        self.policy.root()
    }
    fn hashes(&self) -> Hashes {
        Hashes::default()
    }
    fn sign(&self, m: &Dg) -> AuthWit {
        AuthWit::direct(&self.policy, 0, [0, 1].map(|i| one_call::pack(&line::line::sign(self.set, &self.keys[i], m))))
    }
}
