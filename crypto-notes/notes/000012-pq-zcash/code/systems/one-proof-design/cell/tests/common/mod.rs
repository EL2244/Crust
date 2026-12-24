#![allow(dead_code)]
pub use base::*;
pub use onecell::{keys::*, relation::*, tx::*, values::*, wallet::*};
pub const K: u64 = 1_000_000; pub const FD: Dg = [9; 4]; pub const H: u64 = FIRST + 8; pub const FEE: u64 = 5 * FEE_UNIT;
pub struct Party { pub devs: Vec<Device>, pub acct: Account }
impl Party { /// t of n, the devices in the order of their seats
    pub fn new(s: u64, t: u64, n: u64) -> Party { let path = KeyPath { kind: (n > 1) as u8, idx: [s, 0, 0, 0] }; let mut devs: Vec<Device> = (0..n).map(|i| Device::new([s, i, 7, 7])).collect(); devs.sort_by_key(|d| bytes(&d.member(&path).kd));
        let acct = Account::new(path, t, 2 * (n == 1) as u8, devs.iter().map(|d| d.member(&path)).collect()).unwrap(); Party { devs, acct } }
    /// raw signatures of the listed seats, with no review: for keys that the attacker holds
    pub fn sign(&self, seats: &[usize], msg: &Dg) -> Signed { Signed { acct: self.acct.clone(), sigs: seats.iter().map(|&i| (self.acct.members[i].kd, self.devs[i].sign(&self.acct.path, msg, &Z, &Z).unwrap())).collect() } }
    pub fn check(&self, seat: usize, msg: &Dg, cont: u64) -> Check { let (a, m) = (&self.acct, self.acct.members[seat]); Check { t: a.t, mask: a.mask, kd: m.kd, salt: m.salt, path: a.tree.path(seat), cont, sig: self.sign(&[seat], msg).sigs.remove(0).1 } }
    pub fn all(&self) -> Vec<&Device> { self.devs.iter().take(self.acct.t as usize).collect() } }
/// One block of mints, ripe at height H. extra: further commitments, minted with value K.
pub fn start(r: &mut Rng, to: &[&Account], extra: &[Dg]) -> (Chain, Vec<Held>) { let mut ch = Chain::new();
    let n: Vec<Held> = to.iter().enumerate().map(|(i, a)| Held { bl: a.blind(i as u64), note: mint(r, a, i as u64), meta: [1, K, FIRST, i as u64], at: (FIRST, i) }).collect();
    let m: Vec<(u64, Dg)> = n.iter().map(|h| h.note.cm()).chain(extra.iter().cloned()).map(|c| (K, c)).collect(); ch.apply(&FD, &[], &m, |_| true).unwrap(); ch.idle(18); (ch, n) }
pub fn act<'a>(from: &'a Account, note: Option<Held>, to: &'a Account, v: u64) -> Plan<'a> { Plan { from, note, to: to.address(99), v, mine: (from.pol == to.pol).then_some(to) } }
pub fn msg(w: &Wit) -> Dg { message(&w.fact.m[(w.class[0] + 2 * w.class[1]) as usize], w.span) }
pub type Hints = Vec<(&'static str, Vec<u64>)>;
/// ideal evidence: every item has a witness that passes
pub fn proved(r: usize, w: &[Wit], h: &[Hints], items: &[Dg]) -> Result<(), Vec<&'static str>> { for (i, w) in w.iter().enumerate() { set_hints(h.get(i).cloned().unwrap_or_default()); let x = check(&Params::new(r), w); set_hints(vec![]); if x? != items[i] { return Err(vec!["other item"]); } } Ok(()) }
pub fn mine(ch: &mut Chain, r: usize, d: &Draft, h: &[Hints]) -> Result<(), Vec<&'static str>> { let mut e = Ok(()); let x = ch.apply(&FD, &[d.tx.clone()], &[], |i| { e = proved(r, &d.wits, h, i); e.is_ok() }); e?; x.map_err(|n| vec![n]) }
