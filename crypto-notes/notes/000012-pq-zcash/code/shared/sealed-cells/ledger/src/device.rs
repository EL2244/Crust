//! A software model of the device (A.8). It stores a seed, and reads each request once, as a stream.
use crate::{account::*, notes::*, req, request::*, rules::*, scheme::*, tx::*, wire::*, xsig};
use base::{Dg, Z};
use kem::{Div, Kem};
use std::marker::PhantomData;
use std::sync::{Arc, OnceLock};
use values::*;

/// The table in the firmware. The rules give fee units, key versions and DK ids of the branches that it lists.
#[derive(Clone)]
pub struct Table { pub rules: Arc<Rules>, pub branches: Vec<u32>, /** branch, key version, set id */ pub entries: Vec<(u32, u8, u64)>, pub struck: Vec<u64> }
impl Table {
    /// Lists every branch, with set 1 for every version that has been payable.
    pub fn of(rules: &Arc<Rules>) -> Table {
        let entries = rules.branches.iter().flat_map(|b| rules.versions.iter().map(|v| (b.id, v.ver, 1))).collect();
        Table { rules: rules.clone(), branches: rules.branches.iter().map(|b| b.id).collect(), entries, struck: vec![] }
    }
    fn branch(&self, id: u32) -> Option<&Branch> { self.rules.by_id(id).filter(|_| self.branches.contains(&id)) }
    fn set(&self, branch: u32, ver: u8) -> Result<u64, E> {
        let e = self.entries.iter().find(|e| e.0 == branch && e.1 == ver);
        req!("A1.entry", e.is_some());
        req!("A1.struck", e.is_none_or(|e| !self.struck.contains(&e.2)));
        Ok(e.map_or(1, |e| e.2))
    }
    /// There is an entry, and it is not struck. In the standard-parts design a strike bars only signing.
    fn unstruck(&self, branch: u32, ver: u8) -> bool {
        self.entries.iter().any(|e| e.0 == branch && e.1 == ver && (self.rules.design == Design::Standard || !self.struck.contains(&e.2)))
    }
    fn digest(&self) -> Dg {
        let mut o = vec![NET, self.rules.design.alg() as u8];
        for v in &self.rules.versions { o.push(v.ver); o.extend(by(&self.rules.tv(v.ver).unwrap())); }
        for b in self.branches.iter().filter_map(|b| self.branch(*b)) {
            o.extend(bytes(&[b.id as u64, b.be, b.wa, b.r as u64, b.payable.len() as u64])); o.extend(&b.payable); o.extend(b.dk);
        }
        for e in &self.entries { o.extend(bytes(&[e.0 as u64, e.1 as u64, e.2, self.struck.contains(&e.2) as u64])); }
        b2("table", &o)
    }
}
/// The digest of the running program's image.
pub fn code() -> Dg {
    static C: OnceLock<Dg> = OnceLock::new();
    *C.get_or_init(|| b2("SCCode", &std::fs::read("/proc/self/exe").expect("the program's image")))
}

#[derive(Clone, PartialEq, Debug)]
pub struct Banner { pub path: KeyPath, pub t: u64, pub n: usize, pub seat: usize, pub acc: Dg }
#[derive(Clone, PartialEq, Debug)]
pub struct RefLine { pub banner: Banner, pub spent: i128, pub transparent: i128, pub kept: i128, pub notes: usize, pub dust: i128 }
#[derive(Clone, PartialEq, Debug)]
pub enum Payee { Shielded(Dg), Transparent(Dg) }
#[derive(Clone, PartialEq, Debug)]
pub struct Closing {
    pub refs: Vec<RefLine>, pub named: i128, pub lines: u32, pub fee: i128, pub cap: i128,
    pub c: usize, pub mask: u64, pub branch: u32, pub expiry: u32, pub class: u8, pub e: u8, pub msg: Dg,
}
/// What the screen shows. The user answers each page with a press or refuses.
#[derive(Clone, PartialEq, Debug)]
pub enum Page {
    Named { i: u32, of: u32, to: Payee, value: u64, text: Vec<u8>, record: bool },
    Exponent { total: i128, e: u8 },
    Closing(Closing),
    Failed,
    Show(Banner, Za),
    Address { banner: Banner, branch: u32, fp: Dg, new: bool },
    Export(Banner, Level),
    Enrol(Enrolment, u8),
    Rebuild(KeyPath, u64, usize, Option<Dg>),
    Attest { banner: Banner, branch: u32, subject: Subject, text: Vec<u8>, record: Option<(Vec<u8>, u64)> },
}
pub type User<'a> = &'a mut dyn FnMut(&Page) -> bool;
/// A failed check is reported once, after a press.
fn session<T>(user: User, call: impl FnOnce(User) -> Result<T, E>) -> Result<T, E> {
    call(user).inspect_err(|e| if *e != "refused" && base::on("A6.failed") { user(&Page::Failed); })
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Level { SakHk, Sak, Fvk, Pak, Ivk, Ovk, Chg, Dtk }
#[derive(Clone, Debug)]
pub struct Reply { pub msg: Dg, pub signatures: Vec<Signature>, pub transparent: Vec<Dg> }

struct Stream<'a> { r: Reader<'a>, h: blake2b_simd::State }
impl Stream<'_> {
    fn take(&mut self, n: usize) -> Result<&[u8], E> { let b = self.r.take(n).ok_or("request.short")?; self.h.update(b); Ok(b) }
    fn u8(&mut self) -> Result<u8, E> { Ok(self.take(1)?[0]) }
    fn int(&mut self, n: usize) -> Result<u64, E> { Ok(words(self.take(n)?)[0]) }
    fn dg(&mut self) -> Result<Dg, E> { Ok(dg(self.take(32)?)) }
    fn mask(&mut self) -> Result<Mask, E> { Ok(words(self.take(96)?).try_into().unwrap()) }
    fn size(&mut self) -> Result<usize, E> { match self.u8()? { n @ 0..=252 => Ok(n as usize), _ => Err("request.size") } }
    fn xout(&mut self) -> Result<XOut, E> { Ok(XOut { kind: self.u8()?, script: self.dg()?, amount: self.int(8)? }) }
    fn reference(&mut self) -> Result<Ref, E> {
        let path = KeyPath { net: self.u8()?, ver: self.u8()?, kind: self.u8()?, idx: self.dg()? };
        if !path.shared() { return Ok(Ref::Single(path)); }
        let (t, n) = (self.u8()? as u64, self.u8()?);
        if n > 16 { return Err("request.members"); }
        let members = (0..n).map(|_| Ok(Member { kd: self.dg()?, uw: self.dg()?, vb: self.dg()? })).collect::<Result<_, E>>()?;
        Ok(Ref::Shared(Za { path, t, members }))
    }
}

/// An account as the device holds it during a session.
pub struct Held { pub banner: Banner, pub fvk: Fvk, kd: Dg }
impl Held {
    pub fn of(a: &Account, seat: usize) -> Held {
        let (za, kd) = (&a.za, a.za.members.get(seat).map_or(Z, |m| m.kd));
        Held { banner: Banner { path: za.path, t: za.t, n: za.members.len(), seat, acc: a.acc }, fvk: a.fvk.clone(), kd }
    }
}

pub struct Device<K: Kem> {
    seed: Dg,
    pub table: Table,
    pub scheme: Arc<dyn Scheme>,
    /// The random source: a counter under a key, or stuck.
    pub source: (Dg, u64), pub stuck: bool,
    /// the last draw for signing, in RAM
    last: Dg,
    kem: PhantomData<fn() -> K>,
}
impl<K: Kem> Device<K> {
    pub fn new(seed: Dg, table: Table, scheme: Arc<dyn Scheme>, source: Dg) -> Device<K> {
        Device { seed, table, scheme, source: (source, 0), stuck: false, last: Z, kem: PhantomData }
    }
    fn design(&self) -> Design { self.table.rules.design }
    fn su(&self) -> Suite { self.design().suite() }
    fn draw(&mut self) -> Dg {
        self.source.1 += !self.stuck as u64;
        b2("SCDraw", &cat(&[self.source.0, slot(&[self.source.1])]))
    }
    fn firmware(&self) -> Dg { b2("image", &[&cat(&[code(), self.table.digest()])[..], b"software model"].concat()) }
    fn tv(&self, p: &KeyPath) -> Dg { self.table.rules.tv(p.ver).unwrap_or(Z) }
    fn with_root<T>(&self, p: &KeyPath, f: impl FnOnce(&Root) -> T) -> T {
        f(&Root { suite: self.su(), seed: &self.seed, path: &p.encode(), tv: &self.tv(p) })
    }
    /// The standard-parts design computes them twice; a mismatch gives keys that are in no list.
    fn keys(&self, p: &KeyPath) -> (Dg, Dg) {
        let run = || self.with_root(p, |r| (self.scheme.kd(r), r.key("uw")));
        let k = run();
        if self.design() == Design::Standard && k != run() { (Z, Z) } else { k }
    }
    fn view(&self, p: &KeyPath, t: u64, keys: &[(Dg, Dg)]) -> Dg {
        let (tag, list) = if self.design().flat() { ("vb", true) } else { ("view", p.shared()) };
        let list = if list { roster(t, keys) } else { vec![] };
        digest(&self.su().seeded(&self.seed, tag, &[&p.encode(), &by(&self.tv(p)), &list], 32))
    }
    fn describe(&self, r: &Ref) -> Result<(Za, usize), E> {
        let (za, own) = match r {
            Ref::Single(p) => {
                let k = self.keys(p);
                (Za { path: *p, t: 1, members: vec![Member { kd: k.0, uw: k.1, vb: self.view(p, 1, &[k]) }] }, k)
            }
            Ref::Shared(z) => (z.clone(), self.keys(&z.path)),
        };
        za.check(&self.table.rules)?;
        let seat = za.members.iter().position(|m| (m.kd, m.uw) == own);
        req!("ref.member", seat.is_some());
        req!("ref.view", seat.is_none_or(|s| za.members[s].vb == self.view(&za.path, za.t, &za.keys())));
        Ok((za, seat.unwrap_or(0)))
    }
    fn hold(&self, r: &Ref) -> Result<Held, E> {
        let (za, seat) = self.describe(r)?;
        Ok(Held::of(&Account::new(self.design(), &za), seat))
    }
    /// The transparent keys are a stub.
    fn x_key(&self, account: u64, change: u8, index: u32) -> Dg {
        let k = b2("SCXSeed", &by(&self.seed));
        self.su().f(&k, "x.key", &[&[NET], &account.to_le_bytes(), &[change], &index.to_le_bytes()])
    }
    /// A leaked seed and a leaked transparent key, for attacks.
    pub fn leak(&self) -> Dg { self.seed }
    pub fn leak_x(&self, account: u64, path: (u8, u32)) -> Dg { self.x_key(account, path.0, path.1) }
    pub fn x_script(&self, account: u64, change: u8, index: u32) -> Dg { xsig::script(&self.x_key(account, change, index)) }

    /// Shows the banner and ZA, and releases nothing.
    pub fn show(&self, r: &Ref, user: User) -> Result<(), E> { session(user, |user| {
        user(&Page::Show(self.hold(r)?.banner, self.describe(r)?.0));
        Ok(())
    }) }
    /// Shows the fingerprint of the address at d, or draws d and releases it on a press.
    pub fn show_address(&mut self, r: &Ref, branch: u32, d: Option<Div>, user: User) -> Result<Div, E> { session(user, |user| {
        let (h, new) = (self.hold(r)?, d.is_none());
        let ivk = Ivk::<K>::new(self.su(), &self.tv(&h.banner.path), &h.fvk);
        let d = d.unwrap_or_else(|| ivk.random_div(&self.draw()));
        let br = self.table.branch(branch).ok_or("show.branch")?;
        req!("show.kem", br.dk == *K::id());
        req!("show.struck", self.table.unstruck(branch, h.fvk.ver));
        let fp = ivk.address(&d).payable::<K>(self.su(), |v| self.table.rules.payable(br, v))?;
        if user(&Page::Address { banner: h.banner, branch, fp, new }) { Ok(d) } else { Err("refused") }
    }) }
    /// Releases the keys of a level on a press.
    pub fn export(&self, r: &Ref, level: Level, user: User) -> Result<Vec<u8>, E> { session(user, |user| {
        let (h, za) = (self.hold(r)?, self.describe(r)?.0);
        if level == Level::Dtk && !K::REENCRYPTS { return Err("export.level"); }
        if !user(&Page::Export(h.banner.clone(), level)) { return Err("refused"); }
        let (f, head) = (&h.fvk, [NET, h.fvk.ver]);
        Ok(match level {
            Level::SakHk => [za.encode(self.design()), by(&self.hedge(&h.banner.acc))].concat(),
            Level::Sak => za.encode(self.design()),
            Level::Fvk => [&head[..], &cat(&[f.pol, f.nk, f.vr])].concat(),
            Level::Pak => cat(&[f.pol, f.nk]),
            Level::Ivk => [&head[..], &cat(&[f.ow, f.iv])].concat(),
            Level::Ovk => by(&f.ovk),
            Level::Chg => cat(&[f.chg, f.ow]),
            Level::Dtk => by(&self.su().f(&f.iv, "dt", &[&by(&f.ow)])),
        })
    }) }
    fn hedge(&self, acc: &Dg) -> Dg {
        digest(&self.su().seeded(&self.seed, if self.design().flat() { "hk" } else { "hedge" }, &[&by(acc)], 32))
    }
    /// EXPORT of sak with hk, in typed form.
    pub fn export_account(&self, r: &Ref, user: User) -> Result<(Za, Dg), E> {
        let b = self.export(r, Level::SakHk, user)?;
        Ok((self.describe(r)?.0, dg(&b[b.len() - 32..])))
    }
    fn check_list(&self, path: &KeyPath, n: usize, keys: &[(Dg, Dg)]) -> Result<(), E> {
        check_keys(keys)?;
        req!("list.length", keys.len() == n);
        req!("list.member", keys.contains(&self.keys(path)));
        Ok(())
    }
    /// EXPORT "rebuild": the member's keys, or its vb for a list.
    pub fn rebuild(&self, pe: &Enrolment, idx: Dg, list: Option<&[(Dg, Dg)]>, user: User) -> Result<Vec<Dg>, E> { session(user, |user| {
        let path = pe.path(idx);
        check_shape(&self.table.rules, &path, pe.t, pe.n)?;
        req!("rebuild.index", path.small().is_none());
        if let Some(l) = list { self.check_list(&path, pe.n, l)?; }
        let shown = list.map(|l| self.su().h2("members", &[&roster(pe.t, l)]));
        if !user(&Page::Rebuild(path, pe.t, pe.n, shown)) { return Err("refused"); }
        Ok(match list { Some(l) => vec![self.view(&path, pe.t, l)], None => { let k = self.keys(&path); vec![k.0, k.1] } })
    }) }
    /// ENROL, step 1 and the first half of step 2.
    pub fn enrol(&mut self, pe: &Enrolment, coin: &Dg, user: User) -> Result<Enrolling, E> { session(user, |user| {
        check_shape(&self.table.rules, &pe.path(Z), pe.t, pe.n)?;
        if !user(&Page::Enrol(pe.clone(), 1)) { return Err("refused"); }
        let z = self.draw();
        let nonce = self.su().seeded(&self.seed, "en", &[&cat(&[self.tv(&pe.path(Z)), z, *coin]), &pe.encode()], 32);
        Ok(Enrolling { pe: pe.clone(), nonce: digest(&nonce) })
    }) }
    /// The set of nonces is read once: the session goes on with its index, or ends.
    pub fn enrol_keys(&self, s: Enrolling, nonces: &[Dg]) -> Result<(Enrolled, (Dg, Dg)), E> {
        req!("enrol.count", nonces.len() == s.pe.n);
        req!("enrol.distinct", nonces.iter().enumerate().all(|(i, x)| !nonces[..i].contains(x)));
        req!("enrol.own", nonces.contains(&s.nonce));
        let path = s.pe.path(s.pe.index(self.su(), nonces));
        Ok((Enrolled { pe: s.pe, path }, self.keys(&path)))
    }
    pub fn enrol_view(&self, s: Enrolled, keys: &[(Dg, Dg)], user: User) -> Result<Dg, E> { session(user, |user| {
        self.check_list(&s.path, s.pe.n, keys)?;
        if !user(&Page::Enrol(s.pe.clone(), 2)) { return Err("refused"); }
        Ok(self.view(&s.path, s.pe.t, keys))
    }) }

    /// Rule A6's last item: draw, run twice from the seed, compare, release.
    fn sign(&mut self, held: &[Held], set: u64, msg: &Dg, request: Dg) -> Result<Vec<Signature>, E> {
        let s = Session { set, firmware: self.firmware(), request, draw: self.draw() };
        let before = std::mem::replace(&mut self.last, s.draw);
        if self.design().flat() { req!("draw.repeat", before != s.draw); }
        held.iter().map(|h| {
            let run = || self.with_root(&h.banner.path, |r| self.scheme.sign(r, msg, &s));
            let (a, b) = (run().ok_or("sign.failed")?, run());
            req!("A6.twice", Some(&a) == b.as_ref());
            if self.design().flat() { req!("A6.verify", self.scheme.verify(&h.kd, msg, &a)); }
            Ok(a)
        }).collect()
    }

    /// APPROVE.
    pub fn approve(&mut self, request: &[u8], user: User) -> Result<Reply, E> {
        let Checked { held, set, closing, digest, transparent } =
            session(user, |user| check_request::<K>(&self.table, &|r| self.hold(r), &|a, c, i| self.x_script(a, c, i), request, user))?;
        if closing.e > 0 && !user(&Page::Exponent { total: closing.fee + closing.cap, e: closing.e }) { return Err("refused"); }
        let msg = closing.msg;
        if !user(&Page::Closing(closing)) { return Err("refused"); }
        let signatures = self.sign(&held, set, &msg, digest)?;
        Ok(Reply { msg, signatures, transparent: transparent.iter().map(|(a, k, m)| xsig::sign(&self.x_key(*a, k.0, k.1), m)).collect() })
    }

    /// Signs a transaction with no cells; the section digests are the empty ones.
    pub fn sign_transparent(&self, version: u32, branch: u32, x: &X, prev: &[XOut], account: u64, paths: &[(u8, u32)]) -> Vec<Dg> {
        let o = Outline { version, branch, e: 0, x: x.clone(), cells: vec![], mints: vec![] };
        let m = o.sighash(prev);
        paths.iter().enumerate().map(|(i, k)| xsig::sign(&self.x_key(account, k.0, k.1), &x_message(&o, &m, i, ALL))).collect()
    }

    /// ATTEST.
    pub fn attest(&mut self, a: &Attest, user: User) -> Result<Signature, E> { session(user, |user| {
        let (su, h) = (self.su(), self.hold(&a.r)?);
        req!("attest.branch", self.table.branch(a.branch).is_some());
        let set = self.table.set(a.branch, h.fvk.ver)?;
        let mut record = None;
        match (&a.subject, &a.opening) {
            (Subject::Payer { nf, cm, cell, a: at, .. }, AttestOpening::Payer(s, mined)) => {
                let note = Note { v: s.v, rho: s.rho, rcm: s.rcm, pk: address_key(su, &h.fvk.ow, &s.bl) };
                req!("attest.nullifier", *nf == nullifier(su, &h.fvk.nk, &s.rcm, &s.bl, &leaf(&note.cm(su), &s.meta)));
                let j = (*at % 2) as usize;
                req!("attest.cell", mined.digests() == *cell && mined.nf[j] == *nf && mined.cm[j] == *cm);
                let p = Place { ad: action_label(nf, &mined.rk, j), rho: *nf, cm: *cm, hdr: Some(mined.hdr[j]), meta: Meta::output(0) };
                if j == 1 { record = trial_out::<K>(su, &h.fvk.ovk, &mined.ct, &mined.out, &p).map(|r| (r.adr, r.note.v)); }
            }
            (Subject::Addr(fp), AttestOpening::Addr(d)) => {
                let tv = self.tv(&h.banner.path);
                req!("attest.address", Ivk::<K>::new(su, &tv, &h.fvk).address(d).fingerprint::<K>(su, &tv) == *fp);
            }
            _ => return Err("request.opening"),
        }
        let page = Page::Attest { banner: h.banner.clone(), branch: a.branch, subject: a.subject.clone(), text: a.text.clone(), record };
        if !user(&page) { return Err("refused"); }
        let m = a.subject.digest(a.branch, &a.nu, &a.rk, &a.text);
        Ok(self.sign(&[h], set, &message(&m, 1), b2("SCRequest", &by(&m)))?.pop().unwrap())
    }) }
}
/// What a request that passes leaves to sign: for each transparent input, its key path and message.
pub struct Checked { pub held: Vec<Held>, pub set: u64, pub closing: Closing, pub digest: Dg, pub transparent: Vec<(u64, (u8, u32), Dg)> }
/// Rules A1 to A5 on the stream. Hosts run them too (rule W2), with their own copies of the accounts and scripts.
pub fn check_request<K: Kem>(table: &Table, hold: &dyn Fn(&Ref) -> Result<Held, E>, script: &dyn Fn(u64, u8, u32) -> Dg,
    request: &[u8], user: User) -> Result<Checked, E> {
    let (su, flat) = (table.rules.design.suite(), table.rules.design.flat());
    let s = &mut Stream { r: Reader::new(request), h: blake2b_simd::Params::new().hash_length(32).personal(b"SCRequest").to_state() };
    let n = s.u8()? as usize;
    if n == 0 || n > 8 { return Err("request.refs"); }
    let held = (0..n).map(|_| hold(&s.reference()?)).collect::<Result<Vec<_>, E>>()?;
    let (home, c) = (s.u8()? as usize, s.u8()? as usize);
    let mask = if flat { full_mask(c) } else { s.int(8)? };
    let (branch, lines, version) = (s.int(4)? as u32, s.int(4)? as u32, s.int(4)? as u32);
    let (e, class, block) = (s.u8()?, s.u8()?, s.dg()?);
    if home >= n { return Err("request.home"); }

    let br = table.branch(branch);
    req!("A1.branch", br.is_some());
    let br = br.unwrap_or(&table.rules.branches[0]);
    let paths: Vec<&KeyPath> = held.iter().map(|h| &h.banner.path).collect();
    req!("A1.refs.count", n <= if flat { br.r.min(4) } else { 4 });
    req!("A1.refs.single", n == 1 || paths.iter().all(|p| !p.shared()));
    req!("A1.refs.index", n == 1 || paths.iter().all(|p| p.shared() || p.idx[0] < 8));
    req!("A1.refs.version", paths.iter().all(|p| p.ver == paths[0].ver));
    req!("A1.refs.distinct", paths.iter().enumerate().all(|(i, p)| !paths[..i].contains(p)));
    let set = table.set(branch, paths[0].ver)?;
    req!("A1.cells", (1..=MAX_CELLS).contains(&c));
    req!("A1.mask", mask > 0 && mask <= full_mask(c));
    req!("A1.class", paths.iter().all(|p| class as usize <= p.kmax()));
    req!("A1.exponent", e <= MAX_E);

    let mut x = X { lock: s.int(4)? as u32, expiry: s.int(4)? as u32, ..Default::default() };
    for _ in 0..s.size()? { x.ins.push(XIn { kind: s.u8()?, outpoint: s.dg()? }); }
    for _ in 0..s.size()? { x.outs.push(s.xout()?); }
    let (mut prev, mut xpaths) = (vec![], vec![]);
    for _ in 0..x.ins.len() { prev.push(s.xout()?); xpaths.push((s.u8()?, s.int(4)? as u32)); }
    let gate_in = [(s.int(8)?, s.mask()?), (s.int(8)?, s.mask()?)];
    req!("A1.grid", x.expiry % 8 == 0);
    req!("A1.lock", x.lock == 0);
    let first = mask & 1 == 1;
    let weight = br.weight(c, x.weight());
    req!("A1.weight", !first || weight <= MAX_WEIGHT);
    let phi = fee(weight, br.be, e);

    let (mut spent, mut used) = (vec![0i128; n], vec![false; n]);
    let (mut kept, mut named, mut cap, mut notes, mut dust, mut shown) = (0i128, 0i128, 0i128, 0, 0i128, 0);
    let mut line = |to, value: u64, text: Vec<u8>, record, named: &mut i128| {
        shown += 1;
        *named += value as i128;
        if user(&Page::Named { i: shown, of: lines, to, value, text, record }) { Ok(()) } else { Err("refused") }
    };
    let mut public = 0;
    if first {
        for o in &x.outs {
            req!("A4.address", o.kind == SINGLE_KEY);
            line(Payee::Transparent(o.script), o.amount, vec![], true, &mut named)?;
        }
        req!("A4.inputs.class", prev.is_empty() || class == 0);
        req!("A4.inputs.home", prev.is_empty() || !paths[home].shared());
        for ((p, i), k) in prev.iter().zip(&x.ins).zip(&xpaths) {
            req!("A4.inputs.kind", p.kind == SINGLE_KEY && i.kind == SINGLE_KEY);
            req!("A4.inputs.key", p.script == script(paths[home].idx[0], k.0, k.1));
            public += p.amount as i128;
        }
    }

    let mut digests = vec![];
    for i in 0..c {
        let whole = s.u8()? == 1;
        req!("A1.whole", whole == (mask >> i.min(63) & 1 == 1));
        if !whole { digests.push([s.dg()?, s.dg()?, s.dg()?]); continue; }
        let cell = Cell { nf: [s.dg()?, s.dg()?], cm: [s.dg()?, s.dg()?], rk: s.dg()?, lk: s.dg()?, hdr: [s.int(8)?, s.int(8)?],
            ct: s.take(K::CT)?.to_vec(), out: s.take(OUT)?.to_vec(), mem: s.take(MEM)?.to_vec() };
        digests.push(cell.digests());
        let mut by_ref = [0; 2];
        for j in 0..2 {
            let (r, v) = (s.u8()? as usize, s.int(8)?);
            let (rho, rcm, bl, m) = (s.dg()?, s.dg()?, s.dg()?, s.dg()?);
            let f = &held.get(r).ok_or("request.ref")?.fvk;
            let meta = Meta { mode: m[0], amt: m[1], w2: m[2], w3: m[3] };
            let note = Note { v, rho, rcm, pk: address_key(su, &f.ow, &bl) };
            req!("A2.nullifier", cell.nf[j] == nullifier(su, &f.nk, &rcm, &bl, &leaf(&note.cm(su), &meta)));
            req!("A2.range", v < MAX_VALUE && meta.amt < MAX_VALUE);
            req!("A2.mode", meta.mode == 0 && meta.amt <= v || meta.mode == 1 && v == 0);
            let value = meta.value(v);
            req!("A2.dummy", value > 0 || r == home && (note, bl) == dummy(su, f, &cell.rk, j) && meta == Meta::output(0));
            spent[r] += value as i128;
            (used[r], by_ref[j]) = (true, r);
            if i == 0 && j == 0 { req!("A4.inputs.first", prev.is_empty() || r == home); }
        }
        for j in 0..2 {
            let (pays, v) = (s.u8()? == 1, s.int(8)?);
            let ad = action_label(&cell.nf[j], &cell.rk, j);
            req!("A3.range", v < MAX_VALUE);
            if pays {
                let to = Address::decode::<K>(s.take(99 + K::EK)?).ok_or("request.address")?;
                let (fs, len) = (s.dg()?, s.int(2)? as usize);
                if len >= MEMO { return Err("request.text"); }
                let text = s.take(len)?.to_vec();
                req!("A3.position", j == 1);
                req!("A3.kem", br.dk == *K::id());
                let fp = to.payable::<K>(su, |v| table.rules.payable(br, v))?;
                req!("A3.struck", table.unstruck(branch, to.ver));
                let p = pay::<K>(su, &held[by_ref[j]].fvk.ovk, &to, v, &ad, &cell.nf[j], &fs, &text);
                req!("A3.pay.cm", p.cm == cell.cm[j]);
                req!("A3.pay.hdr", p.hdr == cell.hdr[j]);
                req!("A3.pay.ct", p.ct == cell.ct);
                req!("A3.pay.out", p.out == cell.out);
                req!("A3.pay.mem", p.mem == cell.mem);
                line(Payee::Shielded(fp), v, text, fs == Z, &mut named)?;
            } else {
                let (k, _, pk) = own_keys(su, &held[home].fvk, &ad);
                let (_, cm, hdr) = make(su, &k, &pk, v, &cell.nf[j]);
                req!("A3.own.cm", cm == cell.cm[j]);
                req!("A3.own.hdr", hdr == cell.hdr[j]);
                kept += v as i128;
                notes += (v > 0) as usize;
                if v <= br.be { dust += v as i128; }
            }
            if i == 0 && j == 0 {
                req!("A4.own", !pays);
                let g = gate_in.map(|(a, mask)| cv(su, a, &mask));
                req!("A4.gates", cell.lk == gates(&g[0], &g[1]));
                req!("A4.rungs", (0..2).all(|q| gate_in[q].0 == 0 || gate_in[q].0 as i128 == rung(q as u8 + 1, phi)));
                cap = gate_in[0].0.max(gate_in[1].0) as i128;
                req!("A4.cap", cap <= v as i128);
                kept -= cap;
            }
        }
    }
    if s.r.rest() > 0 { return Err("request.long"); }
    req!("A6.lines", shown == lines);
    req!("A2.every.ref", used.iter().all(|u| *u));
    req!("A3.home", n == 1 || kept <= 0 || spent[home] + public > 0);
    let rest = spent.iter().sum::<i128>() + public - kept - named - cap;
    let share = 2 * mask.count_ones() as u64 + if first { br.wa + x.weight() } else { 0 };
    req!("A5.rest", rest <= fee(share, br.be, e));

    let o = Outline { version, branch, e, x, cells: digests, mints: vec![] };
    let m = o.sighash(&prev);
    let mk = pinned(class as u64, &m, &block);
    let transparent = if !first { vec![] } else {
        xpaths.iter().enumerate().map(|(i, k)| (paths[home].idx[0], *k, x_message(&o, &mk, i, ALL))).collect()
    };
    let refs = held.iter().enumerate().map(|(r, h)| {
        let at_home = (r == home) as i128;
        RefLine { banner: h.banner.clone(), spent: spent[r] + at_home * public, transparent: at_home * public,
            kept: at_home * kept, notes: at_home as usize * notes, dust: at_home * dust }
    }).collect();
    let closing = Closing { refs, named, lines, fee: rest, cap, c, mask, branch, expiry: o.x.expiry, class, e, msg: message(&mk, mask) };
    let digest = dg(s.h.finalize().as_bytes());
    Ok(Checked { held, set, closing, digest, transparent })
}

/// The state of an enrollment between its steps.
pub struct Enrolling { pe: Enrolment, pub nonce: Dg }
pub struct Enrolled { pe: Enrolment, path: KeyPath }
pub enum AttestOpening { Payer(Spend, Cell), Addr(Div) }
pub struct Attest { pub r: Ref, pub branch: u32, pub subject: Subject, pub nu: Dg, pub rk: Dg, pub text: Vec<u8>, pub opening: AttestOpening }
