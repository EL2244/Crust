//! The wallet relation (Section A) inside a payment with two inputs and two outputs, on the ledger of the crate payment.
use crate::{prove::*, verify::verify_in, *};
use auth::{coded, walk_in, Sig, Single, TY_DIRECT}; use base::*; use payment::{leaf::*, ledger::*, schedule::*, tile::*, tx::{self, Part, Pos, Tx}, wallet::{slots, Coin, Log}}; use prover::circuit::*;
/// How a spend is authorized. Device is the main scheme. In the others the host holds nk; Both runs two verifiers, and a note has either kind of address.
#[derive(Clone)] pub enum Kind { Device(usize), HostKey(usize), Walk, Tree(coded::Set), Both(usize, coded::Set) }
#[derive(Clone, Copy, Default)] pub struct Note { pub r: Dg, pub psi: Dg, pub v: u64, pub pos: Pos, /** epoch, counter and position of a checkpoint */ pub ck: Option<(u64, u64, Pos)> }
/// The address kind is the index of the tweak: 0 for the main scheme, which has nk = 0 here.
pub fn pk(kind: u64, r: &Dg, ak: &Dg, nk: &Dg) -> Dg { h(ledger(L_PK, kind), r, &join(ak, nk)) }
pub fn cm(pk: &Dg, psi: &Dg, v: u64) -> Dg { h(ledger(L_ID, 0), psi, &join(pk, &[v, 0, 0, 0])) }
pub fn nf(k: &Dg, e: u64) -> Dg { h(ledger(L_NF, e), k, &[0; 8]) }
fn label(k: &Dg, t: u64) -> u32 { h(ledger(L_CK, 1), k, &[t, 0, 0, 0, 0, 0, 0, 0])[0] as u32 }
pub fn checkpoint(mk: &Dg, c: u64, ctr: u64) -> Dg { h(ledger(L_CK, 0), mk, &[c, ctr, 0, 0, 0, 0, 0, 0]) }
/// The input digest: a salted hash of the identifiers, then k steps of the chain that lets the fee rise. A transaction at fee level j shows step j.
pub fn pin(theta: &Dg, k: usize, l: &[Dg; 2], j: usize) -> Dg { tx::ladder(h(ledger(L_PIN, (0xff << k) & 0xff), theta, &join(&l[0], &l[1])), k, j) }
pub fn entry(p: &Params, k: &Dg, e: u64) -> Entry { let j = p.era(e); Entry { id: nf(k, j), lab: p.label_tweaks(e).map(|t| label(k, t)), bridge: if p.bridged(e) { nf(k, j + 1) } else { Z } } }
/// The signed data d, in whole blocks. The input digest comes first. They cover one closed part, so a transaction with anything more is refused.
pub fn signed(p: &Params, t: &Tx) -> Vec<u64> { let q = &t.parts[0];
    assert!(t.parts.len() == 1 && !q.open && q.link.is_none() && q.port.is_none() && t.xin.is_empty() && t.xout.is_empty() && t.mints.is_empty(), "unsigned fields");
    let mut w = [&q.w0()[..], &[p.branch, t.expiry as u64, q.base as u64, q.public as u64, q.outs.len() as u64, q.memo.len() as u64]].concat();
    for o in &q.outs { w.extend(o.0); w.extend(words(&o.1)); } w.extend(words(&q.memo)); w.resize(w.len().div_ceil(8) * 8, 0); w }
pub fn sighash(p: &Params, t: &Tx) -> Dg { chain_digest(L_PIN, 256, &bytes(&signed(p, t))) }
/// The public words, from what is on chain.
pub fn public(p: &Params, x: &Ctx2, t: &Tx, tag: u8) -> Vec<u64> { let (q, e) = (&t.parts[0], x.h / p.e);
    let mut w = [&[p.bridged(e) as u64, q.base as u64 * UNIT, q.public as u64, x.f, p.era(e), tag as u64][..], &x.forest, &x.dir, &p.label_tweaks(e), &q.w0(), &sighash(p, t)].concat(); for s in &q.entries { w.extend(s.words()); } for o in &q.outs { w.extend(o.0); } w }
pub type Ctx2 = tx::Ctx;
pub fn digest(w: &[u64]) -> Dg { hchain("seed stmt", D_STMT, w) }
#[derive(Clone, Default)] pub struct Wit { pub x: Vec<u64>, pub ins: [InW; 2], pub outs: [(Dg, Dg, u64); 2], pub theta: Dg, pub cap: [u64; LADDER], pub reply: Vec<u64>, pub ak: Dg, pub nk: Dg, pub sig: Option<Sig>, /** Both: the notes are under the tree's key */ pub second: u64 }
fn call(c: &mut Cx, t: &Kv, a: &[A]) -> ([Kv; 12], Dv) { let mut it = ins(a).into_iter(); c.h(t, &std::array::from_fn(|_| it.next().unwrap_or(In::Zero))) }
fn nf_in(c: &mut Cx, k: &Dv, e: &Kv) -> Dv { let t = c.ck(ledger(L_NF, 0)).xor(e); call(c, &t, &[A::W(k)]).1 }
fn small(c: &mut Cx, name: &'static str, e: &Kv) { let x = andc(c, e, !0 << 32); chk(c, name, |c| c.eqk(&x, &Kv::default())); }

pub fn relation(c: &mut Cx, p: &Params, kind: &Kind, tt: &Dg, w: &Wit) { let (zero, lo32) = (Kv::default(), 0xffff_ffff); let mut xv = w.x.clone(); xv.resize(54, 0);
    let (x, d) = hchain_in(c, "seed stmt", D_STMT, &[A::N(&xv)]); let m = dv(&x[22..]); let zz = c.cd(&Z);
    // authorization: st holds the device's statement, and second says whether the notes' keys come from nk
    let st = match kind { Kind::Device(t) | Kind::HostKey(t) | Kind::Both(t, _) => { let s = verify_in(c, *t, tt, &w.reply); chk(c, "w.m", |c| c.eqd(&dv(&s[4..]), &m)); let g = andc(c, &s[12], 255); chk(c, "w.tag", |c| c.eqk(&g, &x[5])); Some(s) } _ => { c.eqk(&x[5], &zero); None } };
    let other = match kind { Kind::Walk => { let (a, t) = (c.digest(&w.ak), c.ck(TY_DIRECT)); walk_in(c, auth::L, &t, &a, &m, w.sig.as_ref().unwrap_or(&auth::blank_sig(auth::L)), None); Some(a) }
        Kind::Tree(s) | Kind::Both(_, s) => { let a = c.digest(&w.ak); s.verify_in(c, &a, &m, w.sig.as_ref().unwrap_or(&auth::blank_sig(s.rows()))); Some(a) } _ => None };
    let second = matches!(kind, Kind::Both(..)).then(|| bit(c, "w.kind", w.second));
    let ak = match (&st, &other) { (Some(s), Some(a)) => seld(c, second.as_ref().unwrap(), &dv(s), a), (Some(s), None) => dv(s), (_, a) => a.clone().unwrap() };
    let nk = match kind { Kind::Device(_) => zz.clone(), _ => { let n = c.digest(&w.nk); if let Some(b) = &second { let f = not(c, b); chk(c, "w.nk0", |c| eq_if(c, &f, &n, &zz)); } n } };
    let tpk = match kind { Kind::Device(_) => c.ck(ledger(L_PK, 0)), Kind::HostKey(_) => c.ck(ledger(L_PK, 1)), Kind::Both(..) => c.ck(ledger(L_PK, 0)).xor(&second.as_ref().unwrap().scale(2)), _ => c.ck(ledger(L_PK, 2)) };
    let theta = c.digest(&w.theta); let (mut net, mut ls) = (zero.clone(), vec![]);
    for (l, i) in w.ins.iter().enumerate() { let real = bit(c, "in.real", i.real);
        let pk = call(c, &tpk, &[A::N(&i.pol), A::W(&ak), A::W(&nk)]).1; let t = c.ck(ledger(L_ID, 0)); let (n, cm) = call(c, &t, &[A::N(&i.note.rcm), A::W(&pk), A::N(&[i.note.v])]);
        let (a, lam) = hk_in(c, "leaf", &[A::W(&cm), A::N(&i.pos.words())]); let rho = [&n[..4], &lam[..]].concat();
        let own = (!matches!(kind, Kind::Device(_))).then(|| { let t = c.ck(ROLE[2]); call(c, &t, &[A::W(&nk), A::W(&rho)]).1 });
        let mk = match (&st, own, kind) { (Some(s), None, _) => { chk(c, "w.rho", |c| for q in 0..8 { c.eqk(&s[16 + 12 * l + q], &rho[q]); }); dv(&s[24 + 12 * l..]) }
            (Some(s), Some(o), Kind::Both(..)) => { let b = second.as_ref().unwrap(); let f = not(c, b); chk(c, "w.rho", |c| eq_if(c, &f, &s[16 + 12 * l..][..8], &rho)); seld(c, b, &dv(&s[24 + 12 * l..]), &o) } (_, o, _) => o.unwrap() };
        // value: the position says whether the note was minted, and what fee it pays
        let (v, mode, amt) = (&n[8], &a[4], &a[5]); chk(c, "in.mode", |c| { c.enforce(mode.f(), mode.f(), mode.f()); zero_if(c, mode, v) }); let dd = sub(c, v, amt); let ev = c.selk(mode, &dd, amt); let val = c.mulk(&real, &ev);
        range(c, "in.val", &val); range(c, "in.v", v); range(c, "in.amt", amt); net = if l == 0 { val } else { add(c, &net, &val) };
        // the note, or a checkpoint of it, is in the tree
        let tree = bit(c, "in.tree", i.tree); let t = c.ck(ledger(L_CK, 0)); let (ci, ck) = call(c, &t, &[A::W(&mk), A::N(&[i.c, i.ctr])]); let lck = hk_in(c, "leaf", &[A::W(&ck), A::Z(2), A::N(&i.ckpos.words()[2..])]).1;
        let lf = seld(c, &tree, &lam, &lck); let root = climb_in(c, D_FOREST, &lf, &i.inc, p.dinc()); chk(c, "in.incl", |c| eq_if(c, &real, &root, &x[6..10]));
        // its nullifiers have not appeared, from that epoch up to the frontier
        let mut z = c.selk(&tree, &a[6], &ci[4]); small(c, "in.epoch", &z); let cover = bit(c, "in.cover", i.cover); let (mut s, mut recs) = (c.cd(&hk("empty", &[])), vec![]);
        for q in 0..p.k { let (r, o) = unit(c, app(D_COV, q as u64), &[A::W(&s), A::N(&i.recs.get(q).unwrap_or(&NULL).words())]); recs.push(r); s = o; }
        let root = climb_in(c, D_DIR, &s, &i.dir, p.ddir); chk(c, "in.cover.root", |c| eq_if(c, &cover, &root, &x[10..14]));
        let ids = [0, 1].map(|q| { let e = c.word(i.eras[q]); small(c, "in.era", &e); let o = nf_in(c, &mk, &e); vec![andc(c, &o[2], lo32), o[1].clone(), o[0].clone(), e.scale(256).xor(&c.ck(1))] });
        for q in 0..p.k { let dl = Look::default(); let (lk, r) = (i.look.get(q).unwrap_or(&dl), &recs[q]);
            let (used, inner, era) = (bit(c, "look.used", lk.used), bit(c, "look.inner", lk.inner), bit(c, "look.era", lk.era)); implies(c, "look.cover", &used, &cover);
            // an inner record is searched by a label and 160 bits of a nullifier, and an epoch's own record by 192 bits of its nullifier
            let lb = c.mulk(&inner, &r[8]); let mut t = r[8].xor(&lb).xor(&not(c, &inner)).scale(kinv(256)).xor(&c.ck(ledger(L_NF, 0))); t.acc_bit(&inner, ledger(L_NF, 0) ^ ledger(L_CK, 1)); let o = call(c, &t, &[A::W(&mk), A::W(&[lb])]).1;
            let mut id = sel(c, &era, &ids[0], &ids[1]); let t = c.mulk(&inner, &id[3]); chk(c, "look.id", |c| zero_if(c, &used, &t.xor(&r[11])));
            id[0] = id[0].xor(&andc(c, &o[0], lo32).scale(1 << 32)); let key = sel(c, &inner, &[o[2].clone(), o[1].clone(), o[0].clone()], &id[..3]);
            let (ks, lf) = unit(c, app(D_TILE, 0), &[A::N(&lk.w.keys.concat())]); let (e1, e2) = (bit(c, "look.gap", (lk.w.gap & 1) as u64), bit(c, "look.gap", (lk.w.gap >> 1) as u64));
            let t = sel(c, &e1, &ks[..6], &ks[3..9]); let t = sel(c, &e2, &t, &ks[6..]); let rev = |v: &[Kv]| v.iter().rev().cloned().collect::<Vec<_>>();
            let (l1, l2, l3) = (c.less(&rev(&t[..3]), &rev(&key)), c.less(&rev(&key), &rev(&t[3..])), lt(c, &z, &r[9])); implies(c, "look.lo", &used, &l1); implies(c, "look.hi", &used, &l2); chk(c, "look.start", |c| zero_if(c, &used, &l3));
            let root = climb_in(c, D_TILE, &lf, &lk.w.path, p.dtile); chk(c, "look.root", |c| eq_if(c, &used, &root, &r[4..8])); z = c.selk(&used, &z, &r[10]); }
        let l1 = lt(c, &z, &x[3]); chk(c, "in.frontier", |c| zero_if(c, &real, &l1));
        // what the transaction shows
        let t = c.ck(ledger(L_DUM, l as u64)); let dk = call(c, &t, &[A::W(&theta), A::W(&x[18..22])]).1; let k = seld(c, &real, &dk, &mk); let e = &x[26 + 10 * l..];
        let id = nf_in(c, &k, &x[4]); chk(c, "nf.now", |c| c.eqd(&id, &dv(e))); let one = c.ck(1); let nx = add(c, &x[4], &one); let br = nf_in(c, &k, &nx); chk(c, "nf.next", |c| eq_if(c, &x[0], &br, &e[6..10]));
        let lab: Vec<Kv> = (0..SLOTS).map(|j| { let t = c.ck(ledger(L_CK, 1)); let o = call(c, &t, &[A::W(&k), A::W(&x[14 + j..15 + j])]).1; andc(c, &o[0], lo32) }).collect();
        chk(c, "nf.labels", |c| for j in 0..2 { c.eqk(&lab[2 * j].xor(&lab[2 * j + 1].scale(1 << 32)), &e[4 + j]); }); ls.extend(sel(c, &real, &zz, &lam)); }
    net = sub(c, &net, &x[2]); let mut v0 = zero.clone();
    for (o, q) in w.outs.iter().enumerate() { let t = c.ck(ledger(L_ID, 0)); let (a, cm) = call(c, &t, &[A::N(&q.1), A::N(&q.0), A::N(&[q.2])]); range(c, "out.v", &a[8]); chk(c, "out.cm", |c| c.eqd(&cm, &dv(&x[46 + 4 * o..]))); net = sub(c, &net, &a[8]); if o == 0 { v0 = a[8].clone(); } }
    chk(c, "balance", |c| c.eqk(&net, &zero));
    // the input digest, and the first output covers the highest fee
    let g: Vec<Kv> = w.cap.iter().map(|b| bit(c, "cap.bit", *b)).collect(); let top = |j: usize| 1u64 << T[j].ilog2(); let (mut kw, mut p1, mut p2) = (c.ck(ledger(L_PIN, 0)), c.ck(top(LADDER)), c.ck(T[LADDER] ^ top(LADDER)));
    for j in 0..LADDER { kw = kw.xor(&g[j].scale(1 << j)); p1 = p1.xor(&g[j].scale(top(j) ^ top(j + 1))); p2 = p2.xor(&g[j].scale(T[j] ^ top(j) ^ T[j + 1] ^ top(j + 1))); if j > 0 { implies(c, "cap.monotone", &g[j - 1], &g[j]); } }
    let (c1, c2) = (c.mulk(&x[1], &p1), c.mulk(&x[1], &p2)); let cap = add(c, &c1, &c2); let l = lt(c, &v0, &cap); chk(c, "cap.covered", |c| c.eqk(&l, &zero));
    let e = call(c, &kw, &[A::W(&theta), A::W(&ls)]).1; let mut cur = e.clone(); for j in (0..LADDER).rev() { let t = [c.ck(j as u64)]; let nx = hk_in(c, "lad", &[A::W(&t), A::W(&cur)]).1; cur = seld(c, &g[j], &nx, &e); } chk(c, "w.pin", |c| c.eqd(&cur, &dv(&x[18..])));
    for i in 0..4 { c.public(1 + i, &d[i]); } }
/// The names of the constraints that fail, evaluated without proving.
pub fn check(p: &Params, k: &Kind, tt: &Dg, w: &Wit) -> (bool, Vec<&'static str>, Count) { failed(); let mut c = Cx::native(); relation(&mut c, p, k, tt, w); (c.ok, failed(), c.n) }
pub fn setup(p: &Params, k: &Kind, tt: &Dg, sh: &Shape) -> Circuit { let mut c = Cx::new(Mode::Setup, sh); relation(&mut c, p, k, tt, &Wit::default()); failed(); c.finish().1.unwrap() }
pub fn prove_wallet(p: &Params, k: &Kind, tt: &Dg, ci: &Circuit, w: &Wit, seed: u64) -> ([u64; 8], Vec<u64>) { (0..).find_map(|i| { let mut c = Cx::new(Mode::Witness, &ci.sh); relation(&mut c, p, k, tt, w); failed(); let w = c.finish().0; let x = w.x;
    prover::prove::prove_dbg(ci, &ci.vk, w, &[seed, i, 1, 1], false, &mut Default::default()).map(|y| (x, y)) }).unwrap() }
/// The smallest shape of the family that holds the circuit, with the fewest queries for a round error of 2^-132.
pub fn shape(p: &Params, k: &Kind, tt: &Dg, calls: usize, d1: usize) -> String { let old = std::panic::take_hook(); std::panic::set_hook(Box::new(|_| ())); let mut nf = (calls + 65 + 15) / 16 * 4;
    let s = loop { let nb = if nf <= 256 { 10 } else { 11 }; let f = |t0, t1| format!("{nb},50,1,1,8,0,{nf},6,12,{t0},18,4,{},{t1},18@60", d1.max(nb + 2));
        let t0 = (30..64).find(|&t| Shape::parse(&f(t, 60)).bits() >= 132.).unwrap(); let s = (15..60).map(|t| f(t0, t)).find(|s| Shape::parse(s).bits() >= 132.).unwrap();
        if std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { setup(p, k, tt, &Shape::parse(&s)); })).is_ok() { break s; } nf += 4; }; std::panic::set_hook(old); s }

// ---- an account, the device's approval, and the host
pub enum Other { None, Walk(Single), Tree(coded::Cl) }
pub struct Account { pub kind: Kind, pub keys: Keys, pub other: Other, pub second: bool, /** for tests: go on when a nullifier has appeared, with the gap of another key */ pub force: bool }
impl Account {
    pub fn new(kind: &Kind, seed: &Dg, second: bool) -> Account { Account { kind: kind.clone(), keys: Keys::derive(seed, 1, 0), second, force: false,
        other: match kind { Kind::Walk => Other::Walk(Single::new(*seed, 0, auth::TEST, auth::SignMode::C)), Kind::Tree(s) | Kind::Both(_, s) => Other::Tree(coded::Cl::new(*seed, s.clone())), _ => Other::None } } }
    fn other_ak(&self) -> Dg { match &self.other { Other::Walk(s) => s.key.ak, Other::Tree(s) => s.ak, _ => Z } }
    pub fn address(&self, r: &Dg) -> Dg { match (&self.kind, self.second) { (Kind::Device(_), _) | (Kind::Both(..), false) => pk(0, r, &self.keys.ak(), &Z), (Kind::HostKey(_), _) => pk(1, r, &self.keys.ak(), &self.keys.nk), _ => pk(2, r, &self.other_ak(), &self.keys.nk) } }
    pub fn cm(&self, n: &Note) -> Dg { cm(&self.address(&n.r), &n.psi, n.v) } pub fn id(&self, n: &Note) -> Dg { tx::lam(&self.cm(n), &n.pos) } pub fn rho(&self, n: &Note) -> Blk { join(&n.psi, &self.id(n)) }
    /// Approve of Section A: the device computes the identifiers under its own key, and refuses unless the transaction's input digest lists them.
    pub fn approve(&self, t: usize, p: &Params, tt: &Dg, x: &Tx, theta: &Dg, k: usize, n: &[Note], b: Build) -> Option<Reply> { if !(1..=2).contains(&n.len()) { return None; } let l = [self.id(&n[0]), n.get(1).map_or(Z, |q| self.id(q))];
        if pin(theta, k, &l, 0) != x.parts[0].w0() { return None; } sign(t, &self.keys, tt, &sighash(p, x), [self.rho(&n[0]), self.rho(n.last().unwrap())], b) }
    /// What the host sends to the device: network, account, k, the number of notes, the salt, two notes (r, psi, value, position) and d.
    pub fn request(&self, p: &Params, x: &Tx, theta: &Dg, k: usize, n: &[Note]) -> Vec<u8> { let mut w = vec![1, k as u64 | (n.len() as u64) << 32]; w.extend(theta);
        for q in [&n[0], n.last().unwrap()] { w.extend([&q.r[..], &q.psi, &[q.v], &q.pos.words()].concat()); } w.extend(signed(p, x)); bytes(&w) }
    /// The witness of one input, or None if the note is spent or too old for one pass.
    pub fn input(&self, ch: &Chain, n: &Note) -> Option<InW> { let mk = self.keys.mk(&self.rho(n)); let coin = Coin { note: tx::Note { a: 0, v: n.v, rcm: n.psi, pk: Z }, pos: n.pos, pol: n.r, ck: n.ck, ..Default::default() };
        let mut v = slots(ch, &coin, true, 0, &mut Log::default()).ok()?; if v.len() > 1 { return None; } let mut w = v.pop()?;
        for (q, lk) in w.look.iter_mut().enumerate() { if lk.used == 1 { let r = &w.recs[q]; let key = if r.tid == 0 { mkkey(&nf(&mk, r.t >> 8), None) } else { mkkey(&nf(&mk, r.tid >> 8), Some(label(&mk, r.t))) }; let pb = ch.bits(r); let pre = if pb == 0 { 0 } else { key[0] >> (64 - pb) };
            match ch.ar.tiles[r].serve(pre, pb).open(&ch.p, r, pre, pb, &key).ok()? { Some(g) => lk.w = g, None => if !self.force { return None; } } } } Some(w) }
    /// A payment from one or two notes to two outputs (address, psi, value): the transaction, its tag and the witness.
    pub fn pay(&self, ch: &Chain, tt: &Dg, n: &[Note], outs: [(Dg, Dg, u64); 2], theta: &Dg, b: Build) -> Option<(Tx, u8, Wit)> { if !(1..=2).contains(&n.len()) { return None; } let (p, cx, k) = (&ch.p, ch.anchor(), 2); let first = self.input(ch, &n[0])?;
        let ins = [first.clone(), match n.get(1) { Some(q) => self.input(ch, q)?, None => InW { real: 0, ..first } }]; let w0 = pin(theta, k, &[self.id(&n[0]), n.get(1).map_or(Z, |q| self.id(q))], 0);
        let key = |l: usize| n.get(l).map_or(h(ledger(L_DUM, l as u64), theta, &join(&w0, &Z)), |q| self.keys.mk(&self.rho(q)));
        let x = Tx { expiry: p.expiry(ch.tip() / p.e + 1), parts: vec![Part { base: 7, outs: outs.iter().map(|o| (cm(&o.0, &o.1, o.2), [0; 16])).collect(), memo: vec![0; 82], w: w0, anchor: cx.h as u32, entries: (0..2).map(|l| entry(p, &key(l), cx.h / p.e)).collect(), ..Default::default() }], ..Default::default() };
        let m = sighash(p, &x); let reply = match (&self.kind, self.second) { (Kind::Both(t, _), true) => sign(*t, &Keys::derive(theta, 0, 0), tt, &m, [[0; 8]; 2], b)?.words, // throwaway keys
            (Kind::Device(t) | Kind::HostKey(t) | Kind::Both(t, _), _) => self.approve(*t, p, tt, &x, theta, k, n, b)?.words, _ => vec![] };
        let tag = *reply.get(12).unwrap_or(&0) as u8; let sig = match &self.other { Other::Walk(s) => Some(s.walk(&m)), Other::Tree(s) => Some(s.raw(&m)), _ => None };
        let nk = if matches!(self.kind, Kind::Both(..)) && !self.second { Z } else { self.keys.nk };
        Some((x.clone(), tag, Wit { x: public(p, &cx, &x, tag), ins, outs, theta: *theta, cap: unary(k), reply, ak: self.other_ak(), nk, sig, second: self.second as u64 })) } }
/// A test ledger that takes proofs as checked: the caller verifies them.
pub struct Checked; impl Verifier for Checked { fn stamp(&self, _: &[u8], _: &[Dg]) -> bool { true } fn shape(&self, _: usize, _: usize) -> bool { true } }
pub fn block(ch: &mut Chain, mints: Vec<(Dg, [u8; 16], u64)>, x: Option<&Tx>) -> Result<(), &'static str> { let p = ch.p.clone(); let mut b = Block { txs: vec![Tx { expiry: ch.tip() as u32 + 1, mints, ..Default::default() }.encode(&p)], ..Default::default() };
    if let Some(x) = x { b.txs.push(x.encode(&p)); b.evidence.push((vec![0], vec![])); } ch.apply(&Checked, &b) }
/// The schedule and tree depths for 100 payments a second, with epochs of two blocks.
pub fn params() -> Params { let q = Params::tps100(); Params::new(4, 5, 7, [2, 2, 0, 0, 2, 3, 126], [q.dblk, q.depo, q.dglo, q.ddir, q.dtile]) }
/// A chain with n minted notes of the account, old enough to need every lookup.
pub fn aged(a: &Account, n: usize, r: &mut Rng) -> (Chain, Vec<Note>) { let mut ch = Chain::new(&params(), &[]); let mut v: Vec<Note> = (0..n).map(|_| Note { r: r.dg(), psi: r.dg(), ..Default::default() }).collect();
    block(&mut ch, v.iter().map(|q| (a.cm(q), [0; 16], 400_000 / n as u64)).collect(), None).unwrap(); for q in &mut v { q.pos = ch.find(&a.cm(q))[0]; }
    while ch.lane_c.len() < 7 || ch.anchor().f < ch.lane_c[6].b { block(&mut ch, vec![], None).unwrap(); } (ch, v) }
