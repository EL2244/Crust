//! Accounts and their keys (A.6).
use crate::{req, rules::*, wire::*};
use base::Dg;
use values::*;

/// The first four fields of an account's description. kind is 0 if single, and 1 + kmax if shared.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct KeyPath { pub net: u8, pub ver: u8, pub kind: u8, pub idx: Dg }
pub const SLOW_INDEX: u64 = 7;
impl KeyPath {
    pub fn single(ver: u8, idx: u64) -> KeyPath { KeyPath { net: NET, ver, kind: 0, idx: [idx, 0, 0, 0] } }
    pub fn encode(&self) -> Vec<u8> { [&[self.net, self.ver, self.kind][..], &by(&self.idx)].concat() }
    pub fn shared(&self) -> bool { self.kind > 0 }
    /// The index, if it is below 64.
    pub fn small(&self) -> Option<u64> { (self.idx[0] < 64 && self.idx[1..] == [0; 3]).then_some(self.idx[0]) }
    pub fn kmax(&self) -> usize { if self.shared() { self.kind as usize - 1 } else { (self.small() == Some(SLOW_INDEX)) as usize } }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Member { pub kd: Dg, pub uw: Dg, pub vb: Dg }

/// t and the members' keys, as vb hashes them.
pub fn roster(t: u64, keys: &[(Dg, Dg)]) -> Vec<u8> {
    let mut o = vec![t as u8];
    for (kd, uw) in keys { o.extend(by(kd)); o.extend(by(uw)); }
    o
}
fn distinct(v: &[Dg]) -> bool { v.iter().enumerate().all(|(i, x)| !v[..i].contains(x)) }

/// The tests of A.2 and A.6 on the numbers of an account.
pub fn check_shape(rules: &Rules, p: &KeyPath, t: u64, n: usize) -> Result<(), E> {
    req!("za.net", p.net == NET);
    let v = rules.version(p.ver);
    req!("za.version", v.is_some());
    req!("za.t.least", t >= 1);
    req!("za.t.most", t <= n as u64);
    req!("za.n", n <= 15);
    req!("za.rv", v.is_none_or(|v| t <= v.rv as u64));
    if p.shared() {
        req!("za.shared.n", n >= 2);
        req!("za.kmax", p.kind <= 3);
        req!("za.majority", p.kmax() == 0 || 2 * t > n as u64);
    } else {
        req!("za.single", t == 1 && n == 1);
    }
    Ok(())
}
/// The tests on a list of members' keys.
pub fn check_keys(keys: &[(Dg, Dg)]) -> Result<(), E> {
    req!("za.order", keys.windows(2).all(|w| by(&w[0].0) <= by(&w[1].0)));
    req!("za.distinct", distinct(&keys.iter().flat_map(|k| [k.0, k.1]).collect::<Vec<_>>()));
    Ok(())
}

/// ZA, which is also the account key sak.
#[derive(Clone, PartialEq, Debug)]
pub struct Za { pub path: KeyPath, pub t: u64, pub members: Vec<Member> }
impl Za {
    pub fn keys(&self) -> Vec<(Dg, Dg)> { self.members.iter().map(|m| (m.kd, m.uw)).collect() }
    pub fn encode(&self, design: Design) -> Vec<u8> {
        let mut o = self.path.encode();
        o.extend([design.alg() as u8, self.t as u8, self.members.len() as u8, self.path.kmax() as u8]);
        for m in &self.members { o.extend(bytes(&[m.kd, m.uw, m.vb].concat())); }
        o
    }
    pub fn check(&self, rules: &Rules) -> Result<(), E> {
        check_shape(rules, &self.path, self.t, self.members.len())?;
        req!("za.index", self.path.shared() != self.path.small().is_some());
        check_keys(&self.keys())?;
        req!("za.distinct.vb", distinct(&self.members.iter().flat_map(|m| [m.vb]).collect::<Vec<_>>())
            && self.members.iter().all(|m| self.members.iter().all(|o| m.vb != o.kd && m.vb != o.uw)));
        Ok(())
    }
}

/// The full viewing key, with what it gives.
#[derive(Clone, PartialEq, Debug)]
pub struct Fvk { pub ver: u8, pub pol: Dg, pub nk: Dg, pub vr: Dg, pub ow: Dg, pub iv: Dg, pub chg: Dg, pub ovk: Dg }
impl Fvk {
    pub fn new(su: Suite, ver: u8, pol: Dg, nk: Dg, vr: Dg) -> Fvk {
        Fvk { ver, pol, nk, vr, ow: owner(su, &nk, &pol), iv: su.f(&vr, "iv", &[]), chg: su.f(&vr, "chg", &[]), ovk: su.f(&vr, "ovk", &[]) }
    }
}

/// All that follows from ZA.
#[derive(Clone, Debug)]
pub struct Account { pub za: Za, pub acc: Dg, pub vs: Dg, pub policy: Policy, pub fvk: Fvk }
impl Account {
    pub fn new(design: Design, za: &Za) -> Account {
        let (su, b) = (design.suite(), za.encode(design));
        let vs = su.h2("view", &[&b]);
        let policy = Policy::new(su, design.alg(), za.t, &za.keys()[..za.members.len().min(15)], &vs);
        let nk = su.h2("nk", &[&by(&su.f(&vs, "nk", &[])), &by(&policy.pol)]);
        let fvk = Fvk::new(su, za.path.ver, policy.pol, nk, su.f(&vs, "vr", &[]));
        Account { za: za.clone(), acc: su.h2("acc", &[&b]), vs, policy, fvk }
    }
    /// The hedge key of a host that has none from the device.
    pub fn hedge(&self, design: Design) -> Dg { design.suite().f(&self.vs, "vs.hedge", &[]) }
}

/// The enrollment parameters pe.
#[derive(Clone, PartialEq, Debug)]
pub struct Enrolment { pub ver: u8, pub kmax: u8, pub t: u64, pub n: usize, pub text: String }
impl Enrolment {
    fn kind(&self) -> u8 { self.kmax.saturating_add(1) }
    pub fn encode(&self) -> Vec<u8> {
        [&[NET, self.ver, self.kind(), self.t as u8, self.n as u8][..], &(self.text.len() as u32).to_le_bytes(), self.text.as_bytes()].concat()
    }
    pub fn path(&self, idx: Dg) -> KeyPath { KeyPath { net: NET, ver: self.ver, kind: self.kind(), idx } }
    pub fn index(&self, su: Suite, nonces: &[Dg]) -> Dg {
        let mut n: Vec<Vec<u8>> = nonces.iter().map(by).collect();
        n.sort();
        su.h2("enrol", &[&self.encode(), &n.concat()])
    }
}
