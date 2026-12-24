//! Firmware rules of a single device: listed parameter sets, addresses, chain keys and batches.
use crate::{hash::*, host::*, policy::*, walk::*};
const fn q(l: usize, h: usize, w: usize, g: usize, ty: u64) -> Params { Params { l, h, w, g, ty } }
pub const LIST: [Params; 3] = [q(96, 4, 4, 12, TY_DIRECT), q(96, 4, 4, 12, TY_CHAIN), q(96, 2, 4, 12, TY_BATCH)];
pub struct Fw<'a> { pub sk: Dg, pub list: &'a [Params], pub sub: Params, pub nsub: u64 }
impl Fw<'_> {
    pub fn gen(&self, index: u64, p: &Params, full: bool) -> Option<Wallet> { self.list.contains(p).then(|| Wallet::new(&self.sk, index, p, full)) }
    pub fn nk_root(&self) -> Dg { kdf(&self.sk, 42, &Z, &Z) }
    /// Issued after the user confirmed the leaves.
    pub fn enrol_pol(&self, pol: &Dg) -> Dg { kdf(&self.sk, 43, pol, &Z) }
    pub fn show(&self, i: u64, pol: &Dg, tau: &Dg) -> Option<Dg> { (self.enrol_pol(pol) == *tau).then(|| pk(&nk(&self.nk_root(), i), pol, &UW0)) }
    /// Sub-keys hang off their own seed, so Gen and Sign cannot name them; until is a constant.
    pub fn chain_sign(&self, ch: &Wallet, m: &Dg) -> (Sig, Mode, u64) { let s = kdf(&self.sk, 44, &ch.ak, &Z); let i = kdf(&s, 45, m, &Z)[0] % self.nsub; let w = Wallet::new(&s, i, &self.sub, false);
        (ch.sign(&cert_msg(TY_CHAIN, &w.ak, !0)), Mode::Chain { sub: w.ak, until: !0, sig: w.sign(m) }, i) }
    /// The root is built inside the call.
    pub fn issue(&self, c: &Cfg, ba: &Wallet, fresh: Dg, p: &Params, until: u64) -> (Batch, Vec<Desc>, Tree, Sig) { let (b, k, t) = Batch::issue(c, fresh, p); let s = ba.sign(&cert_msg(TY_BATCH, &t.root(), until)); (b, k, t, s) } }
