// the same interface on crate delivery with its ML-KEM-1024 instance (the test net and DK id 0 are emulated)
use ::delivery::{self as x, hash as xh, Dk, Stock as Kem};
pub struct Sk(pub x::Keys, pub x::Inc<Kem>); impl std::fmt::Debug for Sk { fn fmt(&self, _: &mut std::fmt::Formatter) -> std::fmt::Result { Ok(()) } }
pub fn derive(z: &Zd) -> A { thread_local!(static M: RefCell<HashMap<Vec<u8>, A>> = RefCell::new(HashMap::new())); M.with_borrow_mut(|m| { if m.len() > 64 { m.clear(); } m.entry(z.ser()).or_insert_with(|| {
  let k = x::Fvk { alg: ALG as u8, shared: z.shared, t: z.t, idx: z.idx as u8 % 64 + 64 * z.net, members: z.mem.iter().map(|m| x::Member { ak: dg(&m.ak), uw: { leaf(&m.ak, &m.uw); dg(&m.uw) }, c: dg(&m.c) }).collect() }.keys(); let i = k.ivk.expand::<Kem>();
  Rc::new(Acct { z: z.clone(), acc: h("acc", &[&z.ser()]), pak: Pak { nk: by(&k.pak.nk), t: z.t, leaves: k.pak.leaves.map(|l| by(&l)) }, pol: by(&k.pol), ow: by(&k.ivk.ow), chg: by(&k.chg.chg), ovk: by(&k.ovk.0), dk: by(&i.dk), dt: by(&i.det.dt), vh: by(&k.hedge), k: Sk(k, i) }) }).clone() }) }
impl Addr { fn x(&self) -> x::Address { x::Address { pk: dg(&self.pk), d: self.d, sg: dg(&self.sg), ek: self.ek.clone(), id: if self.dkid == DK { Kem::ID } else { 0 }, au: c16(&self.fp) } } pub fn fp(&self) -> D { self.x().fp() } fn ek_ok(&self) -> bool { self.ek.len() == Kem::EK && Kem::valid(&self.ek) } }
pub fn address(a: &Acct, d: [u8; 16], dkid: u8) -> Addr { let y = a.k.1.address(&d); let mut o = Addr { pk: by(&y.pk), net: a.z.net, dkid, d, sg: by(&y.sg), ek: if dkid == DK { y.ek } else { Kem::addr(&Kem::key(&y.pk), &d, &y.sg) }, fp: Z }; o.fp = o.fp(); o }
pub fn label(nf: &D, n: &Nn, j: usize) -> D { by(&x::label(&dg(nf), n, j as u8).ad) } pub fn mlabel(t: u32, prev: &D, i: usize, mu: u64, n: &Nn) -> D { by(&x::mint_label(t as u64, &dg(prev), i as u64, mu, n).ad) }
fn ow(n: &x::Note) -> OutW { OutW { v: n.v, rcm: by(&n.rcm), pk: by(&n.pk) } } fn txt(t: &[u8]) -> x::Text { x::text(&t[..t.len().min(511)]) }
fn untxt(t: Option<x::Text>) -> Option<Vec<u8>> { let t = t?; x::untext(&t).map(|y| y.to_vec()) }
pub fn note(k: &D, pk: &D, v: u64, rho: &D) -> (OutW, D, u64) { let n = x::note(&dg(k), &dg(pk), v, &dg(rho)); (ow(&n.0), by(&n.1), n.2) }
pub fn siv(k: &D, ad: &D, cm: &D, t: &[u8]) -> Vec<u8> { x::seal(&dg(k), &dg(ad), &dg(cm), &txt(t)).to_vec() }
pub fn own_k(a: &Acct, ad: &D) -> (D, D, D) { let m = a.k.0.chg.own0(&x::Label { ad: dg(ad), rho: base::Z, mint: false }, 0); (by(&m.k), Z, by(&m.note.pk)) }
pub fn seed(ovk: &D, ad: &D, adr: &[u8], fs: &D) -> D { x::Ovk(dg(ovk)).seed::<Kem>(&dg(ad), adr.try_into().unwrap(), &dg(fs)) }
pub fn pay_k(mu: &D, ad: &D, d: &[u8; 16], pk: &D) -> D { by(&x::note_key(mu, &dg(ad), d, &dg(pk))) }
pub fn omask(ovk: &D, ad: &D, cm: &D, fs: &D) -> Vec<u8> { xh::fa::<48>(&dg(ovk), "out", &[ad, cm, fs]).to_vec() }
pub fn pay_mu(ovk: &D, a: &Addr, v: u64, t: &[u8], fs: &D, ad: &D, rho: &D, mu: D) -> Env { let mu = Kem::seed(mu); let m = x::send::<Kem>(&a.x(), &x::Label { ad: dg(ad), rho: dg(rho), mint: false }, &mu, v, &txt(t)); let cm = by(&m.cm); Env { o: ow(&m.note), cm, hdr: m.hdr, c: m.c, out: xor(&a.adr(), &omask(ovk, ad, &cm, fs)), mem: m.mem.to_vec(), k: by(&m.k), mu } }
fn xc(c: &Cell) -> x::Cell { x::Cell { nf: c.nf.map(|y| dg(&y)), cm: c.cm.map(|y| dg(&y)), n: c.n, hdr: c.hdr, c: c.c.clone(), out: c.out[..].try_into().unwrap(), mem: c.mem[..].try_into().unwrap() } }
fn fg(a: &Acct, f: x::Found, s: &x::Slot, pos: usize, t: u32) -> Got { let g = got(a, by(&f.bl), ow(&f.note), by(&f.note.rho), f.w, pos, t, f.d.is_none(), if f.d.is_none() { None } else { untxt(x::memo(&f.k, s)) }); assert!(g.nf == by(&f.nf(&a.k.0.pak.nk)) && g.op.val() == f.val); g }
/// results are memoised per (account, slot) to keep the fuzzer fast
fn inc(a: &Acct, s: &x::Slot) -> Option<x::Found> { thread_local!(static M: RefCell<HashMap<D, Option<x::Found>>> = RefCell::new(HashMap::new())); let k = h("m", &[&a.acc, &by(&s.ad), &by(&s.cm), &le(s.hdr), s.c?, &by(&s.w)]); M.with_borrow_mut(|m| { if m.len() > 50000 { m.clear(); } m.entry(k).or_insert_with(|| a.k.1.scan(s)).clone() }) }
pub fn scan_cell(a: &Acct, full: bool, c: &Cell, amt0: u64, pos: usize, t: u32) -> [Option<Got>; 2] { let y = xc(c); [0, 1].map(|j| { let s = y.slot(j, amt0); let f = if full { a.k.0.chg.scan(&s) } else { None }.or(inc(a, &s))?; Some(fg(a, f, &s, pos + j, t)) }) }
pub fn scan_mint(a: &Acct, m: &Mint, t: u32, prev: &D, i: usize, pos: usize) -> Option<Got> { let y = x::Mint { mu: m.mu, cm: dg(&m.cm), n: m.n, c: m.c.clone(), out: m.out[..].try_into().unwrap(), mem: m.mem[..].try_into().unwrap() }; let s = y.slot(t as u64, &dg(prev), i as u64); Some(fg(a, inc(a, &s)?, &s, pos, t)) }
pub fn scan_out(ovk: &D, c: &Cell) -> Option<(Vec<u8>, u64, Option<Vec<u8>>)> { let y = xc(c); let s = y.slot(1, 0); let o = x::Ovk(dg(ovk)).scan::<Kem>(&s)?; Some((o.adr.to_vec(), o.val, untxt(x::memo(&o.k, &s)))) }
pub fn dummy(a: &Acct, n: &Nn, j: usize) -> Op { let f = a.k.0.chg.dummy(n, j as u8); Op { bl: by(&f.bl), rho: by(&f.note.rho), rcm: by(&f.note.rcm), ..Op::default() } }
pub fn fill(y: &D) -> Vec<u8> { Kem::fill(&dg(y)) }
