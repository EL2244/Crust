//! Each attack fails as specified and succeeds once the named checks or hash inputs are deleted.
use base::*; use delivery::{hash::*, *};
struct W<K: Dk> { r: Rng, a: Keys, b: Keys, ib: Inc<K>, ie: Inc<K>, a1: Address, a2: Address, e1: Address, nf: [Dg; 2], n: Nn, t: Text }
fn nonce(r: &mut Rng) -> Nn { by(&r.dg())[..24].try_into().unwrap() }
impl<K: Dk> W<K> { fn new(s: u64) -> Self { let mut r = Rng::new(s); let mut k = || Fvk::single(1, &r.dg(), 0, r.dg(), r.dg()).keys(); let (a, b, e) = (k(), k(), k()); let (ib, ie) = (b.ivk.expand::<K>(), e.ivk.expand::<K>());
    W { a1: ib.address(&ib.d_at(1)), a2: ib.address(&ib.d_at(2)), e1: ie.address(&ie.dflt()), nf: [r.dg(), r.dg()], n: nonce(&mut r), t: text(b"memo"), r, a, b, ib, ie } }
  fn l(&self) -> Label { label(&self.nf[1], &self.n, 1) } fn cell(&self, m: &Made) -> Cell { Cell::new(self.nf, self.n, &self.a.chg.own0(&label(&self.nf[0], &self.n, 0), 50), m) }
  fn pay(&self, a: &Address, v: u64, fs: &Dg) -> Cell { self.cell(&self.a.ovk.pay::<K>(a, &self.l(), v, &self.t, fs)) } fn p(&self) -> Cell { self.pay(&self.a1, 70, &Z) }
  fn inn(&self, c: &Cell) -> Option<Found> { self.ib.scan(&c.slot(1, 0)) } fn det(&self, c: &Cell) -> bool { self.ib.det.detect(&c.slot(1, 0)).is_some() } fn mu(&mut self) -> Mu { K::seed(by(&self.r.dg())) }
  fn dev(&self, c: &Cell, v: u64) -> bool { self.a.ovk.check::<K>(&self.a1.enc(), &c.slot(1, 0), v, &self.t, &Z).is_ok() }
  fn probe(&mut self, x: &Address) -> bool { let mu = self.mu(); let mut m = send::<K>(&self.a2, &self.l(), &mu, 5, &self.t); m.c[..K::CT - 16].copy_from_slice(&K::core(&x.d, &x.sg, &x.ek, &mu, &self.l().ad)); self.inn(&self.cell(&m)).is_some() }
  fn mint(&self, h: u64, p: u64, i: u64, mu: u64) -> bool { let mut m = self.a.ovk.mint::<K>(&self.a1, 9, &[1; 4], 2, 70, self.n, &self.t, &Z); m.mu = mu; self.ib.scan(&m.slot(h, &[p; 4], i)).is_some() } }
type At<K> = (&'static str, &'static [&'static str], fn(&mut W<K>) -> bool);
fn common<K: Dk>() -> Vec<At<K>> { vec![
 ("cross-address probe links addresses of one wallet", &["dk.reenc"], |w| { let (x, y) = (w.a1.clone(), w.e1.clone()); w.probe(&x) && !w.probe(&y) }),
 ("altered x detected", &["dk.reenc"], |w| { let mut c = w.p(); c.c[K::CT - 1] ^= 1; w.det(&c) }),
 ("copy under another nf, dtk", &["ad.nf"], |w| { let mut c = w.p(); c.nf[1] = w.r.dg(); w.det(&c) }),
 ("copy under another nf, dtk, label not in DK", &["dk.g.ad", "dk.m.ad"], |w| { let mut c = w.p(); c.nf[1] = w.r.dg(); w.det(&c) }),
 ("copy under another nf, credited", &["ad.nf", "open.cm"], |w| { let mut c = w.p(); c.nf[1] = w.r.dg(); w.inn(&c).is_some() }),
 ("copy under another N, credited", &["ad.n"], |w| { let mut c = w.p(); c.n[0] ^= 1; w.inn(&c).is_some() }),
 ("copy under another N, label in no key", &["dk.g.ad", "dk.m.ad", "k.ad"], |w| { let mut c = w.p(); c.n[0] ^= 1; w.inn(&c).is_some() }),
 ("mint at another height", &["ad.height"], |w| w.mint(10, 1, 2, 70)), ("mint on another parent", &["ad.prev"], |w| w.mint(9, 3, 2, 70)), ("mint at another rank", &["ad.index"], |w| w.mint(9, 1, 3, 70)), ("mint copied for value 1", &["ad.mu"], |w| w.mint(9, 1, 2, 1)),
 ("mint (N, c) beside another cm", &["open.cm"], |w| { let mut m = w.a.ovk.mint::<K>(&w.a1, 9, &Z, 2, 70, w.n, &w.t, &Z); m.cm = w.r.dg(); let s = m.slot(9, &Z, 2); assert!(w.ib.det.detect(&s).is_some()); w.ib.scan(&s).is_some() }),
 ("mint with v > 0 (unspendable)", &["open.cm"], |w| { let mut l = mint_label(9, &Z, 2, 70, &w.n); l.mint = false; let m = w.a.ovk.pay::<K>(&w.a1, &l, 5, &w.t, &Z); w.ib.scan(&Mint { mu: 70, n: w.n, cm: m.cm, c: m.c, out: m.out, mem: m.mem }.slot(9, &Z, 2)).is_some() }),
 ("altered body in transit strands", &["adr.au"], |w| { let mut b = w.a1.enc(); b[60] ^= 1; Address::parse::<K>(&b).is_ok_and(|a| w.inn(&w.pay(&a, 9, &Z)).is_none()) }),
 ("foreign body, au redone, same screen", &["au.body"], |w| { let a = Address { pk: w.a1.pk, ..w.e1.clone() }.fix(); a.fp() == w.a1.fp() && w.ie.det.detect(&w.pay(&a, 9, &Z).slot(1, 0)).is_some() }),
 ("pk altered in transit burns", &["au.pk"], |w| { let mut b = w.a1.enc(); b[3] ^= 1; Address::parse::<K>(&b).is_ok() }),
 ("address of another DK or net", &["adr.net"], |w| Address::parse::<K>(&Address { id: 9, ..w.a1.clone() }.fix().enc()).is_ok()),
 ("ovk bottom: payee read from out", &["out.fs"], |w| { let fs = w.r.dg(); w.a.ovk.unmask(&w.pay(&w.a1, 9, &fs).slot(1, 0)) == Some(w.a1.adr()) }),
 ("ovk bottom: candidate address confirmed", &["seed.fs"], |w| { let fs = w.r.dg(); let c = w.pay(&w.a1, 9, &fs); assert!(w.inn(&c).is_some()); check_delivery::<K>(&w.a1.enc(), &w.a.ovk.seed::<K>(&w.l().ad, &w.a1.adr(), &Z), &c.slot(1, 0)).is_ok() }),
 ("ovk bottom: Out opens", &["seed.fs", "out.fs"], |w| { let fs = w.r.dg(); w.a.ovk.scan::<K>(&w.pay(&w.a1, 9, &fs).slot(1, 0)).is_some() }),
 ("retry with new N repeats c, cm", &["ad.n"], |w| { let c = w.p(); w.n[1] ^= 1; let d = w.p(); c.c[..32] == d.c[..32] || c.cm[0] == d.cm[0] || c.cm[1] == d.cm[1] || c.out == d.out || c.mem[..16] == d.mem[..16] }),
 ("N repeated on other inputs repeats c", &["ad.nf"], |w| { let c = w.p(); w.nf = [w.r.dg(), w.r.dg()]; let d = w.p(); assert_ne!(w.inn(&c).unwrap().nf(&w.b.pak.nk), w.inn(&d).unwrap().nf(&w.b.pak.nk)); c.c[..32] == d.c[..32] || c.c[K::CT - 16..] == d.c[K::CT - 16..] }),
 ("label repeated: xor of values", &["pad.cm"], |w| w.pay(&w.a1, 70, &Z).hdr[1] ^ w.pay(&w.a1, 71, &Z).hdr[1] == 1),
 ("label repeated: xor of payees", &["out.cm"], |w| xor::<48>(&w.p().out, &w.pay(&w.e1, 70, &Z).out) == xor::<48>(&w.a1.adr(), &w.e1.adr())),
 ("label repeated: memo moved", &["mem.cm"], |w| { let (c, mut d) = (w.p(), { w.t[9] = 1; w.pay(&w.a1, 71, &Z) }); d.mem = c.mem; memo(&w.inn(&d).unwrap().k, &d.slot(1, 0)).is_some() }),
 ("label repeated: first payee reads the second", &["seed.adr"], |w| { let mu = w.ie.scan(&w.pay(&w.e1, 5, &Z).slot(1, 0)).unwrap().mu.unwrap(); check_delivery::<K>(&w.a1.enc(), &mu, &w.p().slot(1, 0)).is_ok() }),
 ("decoy (victim pk, own body) on a repeated label opens the payment", &["au.body"], |w| { let a = Address { pk: w.a1.pk, ..w.e1.clone() }.fix(); let mu = w.ie.det.detect(&w.pay(&a, 9, &Z).slot(1, 0)).unwrap().1; check_delivery::<K>(&w.a1.enc(), &mu, &w.p().slot(1, 0)).is_ok() }),
 ("splice (foreign pk, victim body) credited", &["open.cm", "k.pk"], |w| { let c = w.pay(&Address { pk: w.e1.pk, ..w.a1.clone() }.fix(), 9, &Z); assert!(w.det(&c)); w.inn(&c).is_some() }),
 ("one disclosure opens the next payment", &["seed.ad"], |w| { let mu = w.inn(&w.p()).unwrap().mu.unwrap(); w.nf[1] = w.r.dg(); check_delivery::<K>(&w.a1.enc(), &mu, &w.p().slot(1, 0)).is_ok() }),
 ("input moved to the other action repeats cm", &["ad.j"], |w| w.a.chg.own0(&label(&w.nf[0], &w.n, 0), 5).cm == w.a.chg.own0(&label(&w.nf[0], &w.n, 1), 5).cm),
 ("two dummies of a cell share nf", &["dum.j"], |w| w.a.chg.dummy(&w.n, 0).nf(&w.a.pak.nk) == w.a.chg.dummy(&w.n, 1).nf(&w.a.pak.nk)),
 ("second hdr accepted", &["open.zero"], |w| { let mut c = w.p(); c.hdr[1] ^= 1 << 60; w.inn(&c).is_some() }),
 ("false value credited", &["open.cm"], |w| { let mut c = w.p(); c.hdr[1] ^= 1 << 40; w.inn(&c).is_some() }),
 ("fee above v credited", &["open.amt"], |w| w.a.chg.scan(&w.p().slot(0, 51)).is_some()),
 ("altered memo read", &["mem.mac"], |w| { let mut c = w.p(); c.mem[20] ^= 1; memo(&w.inn(&c).unwrap().k, &c.slot(1, 0)).is_some() }),
 ("dtk reads the value without pk", &["k.pk"], |w| { let c = w.p(); let (d, mu) = w.ib.det.detect(&c.slot(1, 0)).unwrap(); c.hdr[1] ^ pad(&note_key(&mu, &w.l().ad, &d, &w.a2.pk), &c.cm[1]) == 70 }),
 ("device: c swapped", &["dev.c"], |w| { let mut c = w.p(); c.c = w.pay(&w.a2, 70, &Z).c; w.dev(&c, 70) && w.inn(&c).is_none() }), ("device: cm swapped", &["dev.cm"], |w| { let mut c = w.p(); c.cm = w.pay(&w.e1, 70, &Z).cm; w.dev(&c, 70) }),
 ("device: hdr", &["dev.hdr"], |w| { let mut c = w.p(); c.hdr[1] ^= 1; w.dev(&c, 70) && w.inn(&c).is_none() }), ("device: out", &["dev.out"], |w| { let mut c = w.p(); c.out[40] ^= 1; w.dev(&c, 70) && w.a.ovk.scan::<K>(&c.slot(1, 0)).is_none() }),
 ("device: mem", &["dev.mem"], |w| { let mut c = w.p(); c.mem[0] ^= 1; w.dev(&c, 70) }), ("device: v range", &["dev.v"], |w| w.dev(&w.pay(&w.a1, VMAX, &Z), VMAX)),
 ("device: own cm", &["dev.own.cm"], |w| { let mut c = w.p(); c.cm[0] = w.r.dg(); w.a.chg.check(&c.slot(0, 0), 50).is_ok() }), ("device: own hdr", &["dev.own.hdr"], |w| { let mut c = w.p(); c.hdr[0] ^= 1; w.a.chg.check(&c.slot(0, 0), 50).is_ok() }),
 ("device: own v range", &["dev.own.v"], |w| { let c = w.cell(&w.a.chg.own1::<K>(&w.l(), VMAX, &w.t, &Z, 1)); w.a.chg.check(&c.slot(1, 0), VMAX).is_ok() }),
 ("delivery proof without delivery", &["disc.c"], |w| { let mut c = w.p(); let f = w.inn(&c).unwrap(); c.c[5] ^= 1; let s = w.a.ovk.scan::<K>(&c.slot(1, 0)).unwrap(); assert!(w.ib.claim(&s.d, &s.k, &c.slot(1, 0)).is_some()); check_delivery::<K>(&w.a1.enc(), &f.mu.unwrap(), &c.slot(1, 0)).is_ok() && w.inn(&c).is_none() }),
 ("second reading by disclosure", &["open.cm"], |w| { let c = w.p(); check_open(&w.e1.pk, &w.inn(&c).unwrap().k, &c.slot(1, 0)).is_some() }),
 ("sg equal under two KEMs", &["sg.id"], |w| w.b.ivk.dtk().expand::<Toy>().sg(&w.a1.d) == w.b.ivk.dtk().expand::<Stock>().sg(&w.a1.d)),
 ("t > n", &["z.tn"], |w| { let mut z = Fvk::single(1, &Z, 0, w.r.dg(), w.r.dg()); z.t = 2; z.check().is_ok() }),
 ("pk equal under two KEMs", &["bk.id"], |w| w.b.ivk.expand::<Toy>().bl(&w.a1.d) == w.b.ivk.expand::<Stock>().bl(&w.a1.d)),
 ("one key twice", &["z.sorted", "z.distinct"], |w| { let mut z = Fvk::single(1, &Z, 0, w.r.dg(), w.r.dg()); z.shared = true; z.members.push(z.members[0].clone()); z.check().is_ok() }),
 ("the same view bytes twice", &["z.distinct"], |w| { let mut z = Fvk::single(1, &Z, 0, w.r.dg(), w.r.dg()); z.shared = true; z.members.push(Member { ak: [!0; 4], ..z.members[0].clone() }); z.check().is_ok() }) ] }
fn go<K: Dk>(l: Vec<At<K>>, n: u64, unattacked: &[&str]) { for (name, del, f) in &l { for s in 0..n { assert!(!f(&mut W::new(s)), "open: {name}"); assert!(without(del, || f(&mut W::new(s))), "still fails: {name}");
      if del.len() > 1 { for d in *del { let o: Vec<_> = del.iter().filter(|x| *x != d).cloned().collect(); assert!(!without(&o, || f(&mut W::new(s))), "{d} alone should stop: {name}") } } } }
  let left: Vec<_> = seen().into_iter().filter(|x| !l.iter().any(|a| a.1.contains(x))).collect(); println!("{} attacks x {n}; no attack for {left:?}", l.len()); assert_eq!(left, unattacked); }
#[test] fn toy() { let mut l = common::<Toy>(); l.push(("ground au (24-bit model, 2^10 honest addresses, 2^17 tries)", &["au.pk"], |w| { let v: Vec<_> = (0..1024).map(|i| w.ib.address(&w.ib.d_at(i))).collect(); let s: std::collections::HashMap<_, _> = v.iter().map(|a| (a.au[..3].to_vec(), a)).collect();
      (0..1 << 17).any(|i: usize| { let f = Address { sg: w.r.dg(), ..v[i % 1024].clone() }; s.get(&f.mk_au()[..3]).is_some_and(|t| Address { pk: t.pk, ..f }.mk_au()[..3] == t.au[..3]) }) })); go(l, 3, &["dk.x.sg", "dk.g.sg", "dk.g.hb", "disc.mu"]) }
fn mk<const G: usize, const F: bool>() { let mut l = common::<Mk<G, F>>(); for a in &mut l { if a.1.contains(&"dk.m.ad") { a.1 = if a.1.len() == 2 { &["dk.g.ad", "dk.m.ad", "dk.w.ad"] } else { &["dk.g.ad", "dk.m.ad", "dk.w.ad", "k.ad"] } } }
  if G > 1 { l.retain(|a| a.1 != ["dk.reenc"]); // with the test deleted a wrong scope can answer first; run at G = 1
    l.push(("cross-scope probe links scopes", &["dk.scope"], |w| { let o = (3..).map(|i| w.ib.address(&w.ib.d_at(i))).find(|a| a.ek != w.a1.ek).unwrap(); let p = |e: &Address| w.inn(&w.pay(&Address { ek: e.ek.clone(), ..w.a1.clone() }.fix(), 5, &Z)).is_some(); p(&o) && !p(&w.e1) })); }
  l.push(("unissued d detected", &["dk.g.sg"], |w| (0..64).any(|i| w.det(&w.pay(&Address { d: [i; 16], ..w.a1.clone() }.fix(), 5, &Z)))));
  l.push(("x relabelled by an observer", &["dk.g.d", "dk.g.sg"], |w| (1..64).any(|i| { let mut c = w.p(); c.c[1615] ^= i; w.det(&c) })));
  // Compressed ML-KEM ciphertexts have a known bias, which the Kemeleon encoding removes (Günther, Stebila and Veitch, ePrint 2024/1086). So our filler is a real encapsulation, and this test shows what uniform bytes would cost.
  l.push(("uniform filler told from a payment", &["fill.real"], |w| { let c = Mk::<G, F>::fill(&w.r.dg()); let mut n = [0; 2048]; for x in 0..3329 { n[((x << 11) + 1664) / 3329 & 2047] += 1 }
    (0..1024).filter(|i| { let b = 11 * i; n[(c[b / 8] as usize | (c[b / 8 + 1] as usize) << 8 | (c[b / 8 + 2] as usize) << 16) >> (b % 8) & 2047] == 1 }).count() > 310 }));
  go(l, 3, if G > 1 { &["dk.reenc", "disc.mu"] } else { &["dk.scope", "disc.mu"] }) }
#[test] fn mk8() { mk::<8, false>() } #[test] fn mk8full() { mk::<8, true>() } #[test] fn mk1() { mk::<1, false>() } #[test] fn mk1full() { mk::<1, true>() }
#[test] fn mk_forms_agree() { let mut w = W::<Stock>::new(9); let full = w.b.ivk.expand::<Mk<8, true>>(); for i in 0..300 { w.nf[1] = w.r.dg(); let mut c = w.p(); if i % 3 > 0 { let p = if i % 3 == 1 { w.r.below(1568) } else { 1568 + w.r.below(48) }; c.c[p as usize] ^= 1 << w.r.below(8) } let s = c.slot(1, 0); assert_eq!(full.det.detect(&s), w.ib.det.detect(&s)); assert_eq!(w.det(&c), i % 3 == 0) } }
#[test] fn mk_ek_check() { let mut a = W::<Stock>::new(2).a1; (a.ek[0], a.ek[1]) = (255, 255); assert_eq!(Address::parse::<Stock>(&a.fix().enc()), Err("adr.len")) } // FIPS 203 modulus check, not a deletable check
macro_rules! gauss { ($m:ident, $S:ty, $O:ty) => {
#[test] fn $m() { let mut l = common::<$S>(); l.push(("non-canonical seed: proof verifies, In rejects", &["disc.mu", "dk.mu"], |w| [(30, 128), (31, 1)].iter().all(|x| { let mut mu = w.mu(); mu[x.0] |= x.1; let c = w.cell(&without(&["dk.mu"], || send::<$S>(&w.a1, &w.l(), &mu, 5, &w.t))); check_delivery::<$S>(&w.a1.enc(), &mu, &c.slot(1, 0)).is_ok() && w.inn(&c).is_none() })));
  l.push(("altered u credited", &["dk.reenc"], |w| { let mut c = w.p(); c.c[$m::BU] ^= 1; w.inn(&c).is_some() })); l.push(("altered v credited", &["dk.reenc"], |w| { let mut c = w.p(); c.c[$m::LU + 40] ^= 1; w.inn(&c).is_some() }));
  l.push(("u = 0 hits every dtk", &["dk.reenc"], |w| { let mut c = w.p(); c.c[..$m::LC].fill(0); w.det(&c) && w.ie.det.detect(&c.slot(1, 0)).is_some() }));
  l.push(("two names (sg) for one c", &["dk.x.sg", "dk.g.sg"], |w| { let c = w.p(); check_delivery::<$S>(&Address { sg: Z, ..w.a1.clone() }.fix().enc(), &w.inn(&c).unwrap().mu.unwrap(), &c.slot(1, 0)).is_ok() }));
  l.push(("two addresses share the key error (white box)", &["dk.e.d", "dk.e.sg"], |w| { let n = |a: &Address| <$S>::noise(&w.ib.det.sk, &a.d, &a.sg); n(&w.a1).iter().zip(n(&w.a2)).map(|(a, b)| a * b).sum::<i32>() > 300 * 256 * $m::L as i32 }));
  l.push(("one e meets two A (white box)", &["dk.e.sg"], |w| { let n = |s: &Dg| <$S>::noise(&w.ib.det.sk, &w.a1.d, s); n(&w.a1.sg).iter().zip(n(&Z)).map(|(a, b)| a * b).sum::<i32>() > 300 * 256 * $m::L as i32 }));
  l.push(("two names (ek) for one c", &["dk.g.hb"], |w| (0..5).any(|_| { let mu = w.mu(); let c = <$S>::enc(&w.a1.d, &w.a1.sg, &w.a1.ek, &mu, &Z); (0..128).any(|i| { let mut e = w.a1.ek.clone(); e[$m::BK * i] ^= 1; <$S>::enc(&w.a1.d, &w.a1.sg, &e, &mu, &Z) == c }) })));
  l.push(("sg equal under MK and this set", &["sg.id"], |w| w.b.ivk.dtk().expand::<Stock>().sg(&w.a1.d) == w.a1.sg)); l.push(("pk equal under MK and this set", &["bk.id"], |w| w.b.ivk.expand::<Stock>().bl(&w.a1.d) == w.ib.bl(&w.a1.d)));
  l.push(("rejected trial hands out the decoded seed", &["dk.zero"], |w| { let mut c = w.p(); let mu = w.inn(&c).unwrap().mu.unwrap(); c.c[$m::BU] ^= 1; let r = <$S>::dec(&w.ib.det.sk, &|d| w.ib.det.sg(d), &c.c, &c.slot(1, 0).ad); !r.0 && r.2 == mu }));
  l.push(("sg equal under two Gaussian sets", &["sg.id"], |w| w.b.ivk.dtk().expand::<$O>().sg(&w.a1.d) == w.a1.sg)); l.push(("pk equal under two Gaussian sets", &["bk.id"], |w| w.b.ivk.expand::<$O>().bl(&w.a1.d) == w.ib.bl(&w.a1.d)));
  go(l, 20, &[]); let mut w = W::<$S>::new(7); assert!(!(0..64).any(|i| w.det(&w.pay(&Address { d: [i; 16], ..w.a1.clone() }.fix(), 5, &Z))), "unissued d"); for _ in 0..200 { let mut c = w.p(); c.c = <$S>::fill(&w.r.dg()); assert!(!w.det(&c)) } }
} } gauss!(l34, L34, L35); gauss!(l35, L35, L34);
#[test] #[should_panic(expected = "mu refused")] fn note_key_refuses() { let mut m = [0; 32]; m[30] = 128; nkey::<L35>(&m, &Z, &[0; 16], &Z); }
/// one seed, two sets of equal |c|: nothing crosses
#[test] fn cross_set() { let mut cor = 0i64; for s in 0..1000 { let (a, b) = (W::<L34>::new(s), W::<L35>::new(s)); assert_eq!(a.b.ivk, b.b.ivk); let (x, y) = (a.p(), b.p()); assert!(a.det(&x) && b.det(&y) && !a.det(&y) && !b.det(&x) && a.inn(&y).is_none() && b.inn(&x).is_none());
    assert!(Address::parse::<L35>(&a.a1.enc()).is_err() && Address::parse::<L34>(&b.a1.enc()).is_err() && a.ib.det.sg(&a.a1.d) != b.ib.det.sg(&a.a1.d) && a.a1.d != b.a1.d);
    let (k, l) = (L34::key(&a.nf[0]), L35::key(&a.nf[0])); for (p, q) in [(&a.ib.det.sk, &b.ib.det.sk), (&k, &l)] { let c: i64 = L34::secret(p).as_flattened().iter().zip(L35::secret(q).as_flattened()).map(|(u, v)| (u * v) as i64).sum(); assert!(c.abs() < 6 * 529 * 28); cor += c }
    let (d, sg, mu) = (a.a1.d, a.a1.sg, L34::seed([s as u8; 32])); assert!(!L35::dec(&l, &|_| sg, &L34::enc(&d, &sg, &L34::addr(&k, &d, &sg), &mu, &Z), &Z).0) } println!("corr(s, s') {:.4}", cor as f64 / (2000. * 768. * 529.)) }
