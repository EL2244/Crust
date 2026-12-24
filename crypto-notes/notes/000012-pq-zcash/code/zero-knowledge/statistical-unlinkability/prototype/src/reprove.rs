//! Public rerandomisation: Prove, Rerand, absorb-and-hide and merge are one ZK recursive step with a hidden branch.
//! Object = (proof, statement, one point claim on the registry polynomial, public type id).
use crate::circuit::*; use crate::field::*; use crate::hash::*; use crate::prove::*; use crate::recursion::*; use crate::verify::*;
/// k switchable child slots; a child has type child + (cb private bits); depth = nodes of the application path.
#[derive(Clone)] pub struct Ty { pub sh: Shape, pub k: usize, pub child: usize, pub cb: usize, pub depth: usize }
/// y0: public string, d0 = g(y0) (tests plant d0 = g(tau)); cbits < 64 truncates the coset digest (tests only); hide = false removes pads and coset (control).
#[derive(Clone)] pub struct Par { pub y0: [u64; 12], pub d0: Dg, pub cbits: u32, pub hide: bool }
pub fn g(y: &[u64; 12]) -> Dg { h(tweak(T_APP + 7, 15, 0, 0), &y[..4].try_into().unwrap(), &y[4..].try_into().unwrap()) }
impl Par { pub fn real() -> Par { let y0 = [0x243F6A8885A308D3, 0x13198A2E03707344, 0xA4093822299F31D0, 0x082EFA98EC4E6C89, 0x452821E638D01377, 0xBE5466CF34E90C6C,
    0xC0AC29B7C97C50DD, 0x3F84D5B5B5470917, 0x9216D5D98979FB1B, 0xD1310BA698DFB5AC, 0x2FFD72DBD01ADFB7, 0xB8E1AFED6A267E96]; // digits of pi
    Par { y0, d0: g(&y0), cbits: 256, hide: true } } }
pub struct Sys { pub r: Registry, pub ty: Vec<Option<Ty>>, pub dm: Dims, pub par: Par, pub dummy: Vec<u64> }
#[derive(Clone, PartialEq, Debug)] pub struct Obj { pub proof: Vec<u64>, pub x: Dg, pub acc: Vec<u64>, pub id: usize }
impl Obj { pub fn bytes(&self) -> usize { 8 * (self.proof.len() + self.acc.len() + 5) } }
/// Hidden application witness: base secret, optional lift along a ternary path, optional simulation (tau, statement).
#[derive(Clone, Default)] pub struct App { pub sk: [u64; 12], pub path: Option<Vec<(usize, [Dg; 2])>>, pub sim: Option<([u64; 12], Dg)> }
/// Coins of the accumulation layer: pads | T (12) | k0 (4) | s (9); hooks for tests.
#[derive(Default)] pub struct Hook<'a> { pub coins: Vec<u64>, pub c: Option<Dg>, pub d: Dg, pub pd: Pads, pub fake: Option<&'a Circuit>, pub force: bool, pub off0: bool, pub hkey: u64, pub dbg: Dbg }
pub const T_BASE: u64 = tweak(T_APP, 1, 0, 0); pub const T_MERGE: u64 = tweak(T_APP, 2, 0, 0);
pub fn t_path(i: usize) -> u64 { tweak(T_APP, 3, 0, i as u64) }
pub fn ncoins(s: &Sys) -> usize { (if crate::PAD_CHALLENGES { 3 } else { 6 }) * (s.dm.len() - 1) + 25 }
/// C = h(d + k0 + T s, s), T a 4 x 9 Hankel matrix over K, s 576 bits.
pub fn coset(c: &mut Cx, d: &Dv, w: &[u64], cbits: u32) -> (Vec<Kv>, Dv) { let tk: Vec<Kv> = w[..16].iter().map(|&v| c.word(v)).collect(); let s: Vec<Kv> = w[16..25].iter().map(|&v| c.word(v)).collect();
    let t3: Vec<Fv> = (0..9).map(|k| Fv::pack(&tk[k..k + 3])).collect(); let dk: Vec<Kv> = (0..4).map(|i| d[i].xor(&tk[12 + i])).collect();
    let u = c.dot(t3.iter().zip(s.iter().map(|x| x.f())), &Fv::pack(&dk)); let v = c.dot(tk[3..12].iter().map(|x| x.f()).zip(s.iter().map(|x| x.f())), dk[3].f());
    let t = c.ck(tweak(T_ACC, 1, 0, 0)); let mut y = [u.v.0[0], u.v.0[1], u.v.0[2], v.v.0[0]]; for (a, b) in y.iter_mut().zip(&w[25..]) { *a ^= b; } // extra words: test hook
    let (iv, o) = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::New(y[i]) } else { In::Wire(&s[i - 4]) })); c.eq(&Fv::pack(&iv), &u); c.eq(iv[3].f(), &v);
    let mut o = c.hw(tweak(T_ACC, 1, 0, 1), &[&o[..], &s[8..]].concat());
    if cbits < 64 { let m = c.ck((1 << cbits) - 1); o = [c.alu(&o[0], &m, &Kv::default()).2, Kv::default(), Kv::default(), Kv::default()]; } (tk, o) }
pub fn hdr(s: &Sys, o: &Obj) -> Vec<u64> { [&s.r.key[..], &o.x[..], &o.acc[..]].concat() }
fn seld(c: &mut Cx, b: &Kv, x: &[Kv], y: &[Kv]) -> Dv { std::array::from_fn(|i| c.selk(b, &x[i], &y[i])) }
fn pubx(c: &Cx, hd: &Dv, id: Kv) -> [Kv; 7] { std::array::from_fn(|i| if i < 4 { hd[i].clone() } else if i == 4 { id.clone() } else { c.ck(0) }) }
pub fn build(c: &mut Cx, s: &Sys, live: bool, id: usize, ch: &[&Obj], app: &App, hk: &mut Hook) -> Obj {
    let ty = s.ty[id].as_ref().unwrap(); let (r, dm) = (&s.r, s.dm); let Dims { ng, ib, nb } = dm; assert!(ch.len() <= ty.k && ty.k <= 2); let z = Fv::default();
    if ty.k == 2 { c.parallel(ty.sh.zb() + if ty.sh.zk { 102 } else { 68 } + ty.depth, 2); }
    let key = c.digest(&r.key); let (mut cl, mut bind, mut st, mut on) = (vec![], vec![], vec![], vec![]);
    let dummy = Obj { proof: vec![], x: [0; 4], acc: s.dummy.clone(), id: ty.child };
    for copy in 0..ty.k { let a = *ch.get(copy).unwrap_or(&&dummy); c.copy(copy, |c| { let o = c.bit(copy < ch.len() && !(copy == 0 && hk.off0));
        let b: Vec<Kv> = (0..ty.cb).map(|i| c.bit(a.id >> i & 1 == 1)).collect(); let mut cid = c.ck(ty.child as u64); for (i, b) in b.iter().enumerate() { cid.acc_bit(b, 1 << i); }
        let ci = hk.fake.unwrap_or(r.c[a.id].as_ref().unwrap()); let mut w = hdr(s, a); w[0] ^= hk.hkey; let mut h = header(w.len()); let w = h.fresh(c, &w); for i in 0..4 { c.eqk(&w[i], &key[i]); } let w = &w[4..]; st.extend_from_slice(&w[..4]);
        let x = pubx(c, &h.st, cid); let k = verify_on(c, ci, key.clone(), &x, &a.proof, Some(&o)); let p: Vec<Fv> = w[4..].chunks(3).map(Fv::pack).collect(); let e = ng + nb + 8;
        cl.push(Cl { row: Row::Eq(p[..ng].to_vec()), sel: Sel::Eq(p[e..e + 5 + ib].to_vec()), blk: p[ng..ng + nb].to_vec(), word: p[ng + nb..e].to_vec(), v: p[e + 5 + ib].clone(), mv: vec![], copy });
        let idb: Vec<Fv> = (0..ib).map(|i| if i < ty.cb { b[i].f().clone() } else { c.cf(F::k((ty.child >> i & 1) as u64)) }).collect(); let [m1, m2] = k.mv;
        bind.extend(k.st); bind.extend(k.v1.clone()); bind.extend(k.v2.clone()); on.push(o);
        cl.push(Cl { row: Row::Skip(k.xw, k.z, k.s6), sel: Sel::Tab(vec![k.alpha[0].clone(), k.alpha[1].clone(), c.cf(F::ONE)], vec![]), blk: k.rl[8..].to_vec(), word: k.rl[..8].to_vec(), v: Fv::pack(&k.v1), mv: vec![(0, m1)], copy });
        cl.push(Cl { row: Row::Eq(k.xg), sel: Sel::Tab(k.coef, idb), blk: k.rw[8..].to_vec(), word: k.rw[..8].to_vec(), v: Fv::pack(&k.v2), mv: vec![(a.id, m2)], copy }); }); }
    // deferred claims -> one claim at a point that is a function of (T, k0, C, padded messages) only, or, with padded challenges, transcript output plus a pad committed in C
    let acc: Vec<Kv> = if ty.k == 0 { s.dummy.iter().map(|&v| c.word(v)).collect() } else { let mut tr = Tr::new(key.clone(), T_ACC, (id as u64) << 32); tr.wired(c, &bind);
        if ty.sh.zk && s.par.hide { let n = ncoins(s) - 25;
            if crate::PAD_CHALLENGES { let mut t2 = Tr::new(key.clone(), T_ACC, (id as u64) << 32 | 1 << 20); hk.pd.pw = t2.fresh(c, &hk.coins[..n]);
                let (tk, mut cc) = coset(c, &t2.st, &hk.coins[n..], s.par.cbits); if let Some(v) = hk.c { cc = c.digest(&v); } hk.c = Some(std::array::from_fn(|i| cc[i].v())); tr.wired(c, &[&cc[..], &tk[..]].concat()); }
            else { hk.pd.p = tr.fresh(c, &hk.coins[..n]).chunks(3).map(Fv::pack).collect(); hk.d = std::array::from_fn(|i| tr.st[i].v());
                let (tk, mut cc) = coset(c, &tr.st, &hk.coins[n..], s.par.cbits); if let Some(v) = hk.c { cc = c.digest(&v); } hk.c = Some(std::array::from_fn(|i| cc[i].v())); tr.st = cc; tr.wired(c, &tk); } }
        accumulate(c, live.then_some(r), dm, &mut tr, &cl, &mut hk.pd) };
    // statement: base h(sk) | child 0 | h(child 0, child 1), then optionally the root of a hidden path
    let t = c.ck(T_BASE); let mut cur = c.h(&t, &app.sk.map(In::New)).1;
    if ty.k > 0 { cur = seld(c, &on[0], &cur, &st); }
    if ty.k > 1 { let n = c.not(on[0].f()); c.enforce(on[1].f(), &n, &z); let m = c.hw(T_MERGE, &st); cur = seld(c, &on[1], &cur, &m); }
    if ty.depth > 0 { let lift = c.bit(app.path.is_some()); let mut u = cur.clone();
        for i in 0..ty.depth { let (p, sb) = app.path.as_ref().map_or((0, [[0; 4]; 2]), |p| p[i]); let (e1, e2) = (c.bit(p == 1), c.bit(p == 2)); c.enforce(e1.f(), e2.f(), &z); let t = c.ck(t_path(i)); u = c.node(&t, &u, &e1, &e2, [&sb[0], &sb[1]]); }
        cur = seld(c, &lift, &cur, &u); }
    if ty.sh.zk { // simulation branch: x = cur, or tau != y0 and g(tau) = d0
        let sim = c.bit(app.sim.is_some() && !hk.off0); let (tau, xs) = app.sim.unwrap_or(([0; 12], std::array::from_fn(|i| cur[i].v()))); let t = c.ck(tweak(T_APP + 7, 15, 0, 0)); let (iv, o) = c.h(&t, &tau.map(In::New));
        let d: Vec<Kv> = (0..4).map(|i| o[i].xor(&c.ck(s.par.d0[i]))).collect(); c.gated(&sim, &d);
        let df: Vec<Fv> = (0..4).map(|i| Fv::pack(&iv[3 * i..]).add(&c.cf(F(s.par.y0[3 * i..3 * i + 3].try_into().unwrap())))).collect(); let j = df.iter().position(|x| !x.v.is_zero());
        let iw: Vec<Fv> = (0..4).map(|i| c.elem(if Some(i) == j { df[i].v.inv().mulk(sim.v()) } else { F::ZERO })).collect(); let u = c.dot(df.iter().zip(&iw), &z); c.eq(&u, sim.f());
        let x = c.digest(&xs); let d: Vec<Kv> = (0..4).map(|i| x[i].xor(&cur[i])).collect(); let real = sim.xor(&c.ck(1)); c.gated(&real, &d); cur = x; }
    let mut h = header(8 + acc.len()); h.wired(c, &[&key[..], &cur[..], &acc[..]].concat()); let x = pubx(c, &h.st, c.ck(id as u64)); for i in 0..7 { c.public(1 + i, &x[i]); }
    Obj { proof: vec![], x: std::array::from_fn(|i| cur[i].v()), acc: acc.iter().map(|x: &Kv| x.v()).collect(), id } }
pub fn setup(tys: Vec<(usize, Ty)>, par: Par) -> Sys { let mx = tys.iter().map(|t| t.0).max().unwrap(); let nb = tys.iter().map(|t| t.1.sh.nb).max().unwrap(); let dm = Dims { ng: (nb + 2).max(14), ib: (mx.ilog2() + 1) as usize, nb };
    let mut s = Sys { r: Registry { c: vec![None; 16], node: vec![None; 16], key: [0; 4], n: vec![Count::default(); 16] }, ty: vec![None; 16], dm, par, dummy: vec![0; 3 * dm.len()] };
    for (i, t) in &tys { assert!(*i > 0); s.r.c[*i] = Some(Circuit::empty(&t.sh)); s.ty[*i] = Some(t.clone()); }
    for (i, t) in &tys { if t.k > 0 { assert!(t.child > 0 && t.child % (1 << t.cb) == 0); for j in t.child..t.child + (1 << t.cb) { assert!(s.ty[j].as_ref().unwrap().sh == s.ty[t.child].as_ref().unwrap().sh); } }
        let mut c = Cx::new(Mode::Setup, &t.sh); build(&mut c, &s, false, *i, &[], &App::default(), &mut Hook { coins: vec![0; ncoins(&s)], ..Default::default() }); s.r.n[*i] = c.n.clone(); s.r.c[*i] = c.finish().1; }
    for (i, c) in s.r.c.iter().enumerate() { if let Some(c) = c { s.r.key = h3(tweak(T_TR, 14, 0, i as u64), &s.r.key, &c.vk, &[0; 4]); } }
    for a in s.r.c.iter().flatten() { for b in s.r.c.iter().flatten() { assert!(a.sh == b.sh || a.sh.sid() != b.sh.sid(), "shape id clash"); } }
    s.dummy = prg(&s.r.key, 5, 3 * dm.len()); let v = value(&s.r, dm, &s.dummy); s.dummy[3 * dm.len() - 3..].copy_from_slice(&v.0);
    for (i, t) in &tys { assert!(!t.sh.zk || t.sh.ns == 9); let mut c = Cx::new(Mode::Witness, &t.sh); build(&mut c, &s, true, *i, &[], &App::default(), &mut Hook { coins: vec![0; ncoins(&s)], ..Default::default() }); assert!(c.finish().0.ok, "off slots must be satisfiable"); } s }
/// No test parameter is set and every shape has 128 bits.
pub fn production(s: &Sys) -> bool { let r = Par::real(); (s.par.y0, s.par.d0, s.par.cbits, s.par.hide) == (r.y0, r.d0, 256, true) && s.ty.iter().flatten().all(|t| t.sh.bits() >= 128.) }
fn shape_ok(s: &Sys, o: &Obj) -> bool { o.acc.len() == 3 * s.dm.len() && matches!(s.ty.get(o.id), Some(Some(_))) }
/// (proof verifies, deferred claim true)
pub fn check_parts(s: &Sys, o: &Obj, c: &mut Cx) -> (bool, bool) { if !shape_ok(s, o) { return (false, false); }
    let key = c.cd(&s.r.key); let ci = s.r.c[o.id].as_ref().unwrap(); let w = hdr(s, o); let mut h = header(w.len()); h.fresh(c, &w); let x = pubx(c, &h.st, c.ck(o.id as u64));
    let (_, d) = rayon::join(|| verify_in(c, ci, key, &x, &o.proof), || decide(&s.r, s.dm, &o.acc)); (c.ok, d) }
pub fn check(s: &Sys, o: &Obj) -> bool { check_parts(s, o, &mut Cx::native()) == (true, true) }
/// Coin-free type, shape and path test of an input.
pub fn typed(s: &Sys, id: usize, ch: &[&Obj], app: &App) -> bool { let Some(Some(ty)) = s.ty.get(id) else { return false };
    !(ch.len() > ty.k || (app.sim.is_some() && !ty.sh.zk) || ch.iter().any(|a| !shape_ok(s, a) || a.id >> ty.cb != ty.child >> ty.cb) || app.path.as_ref().map_or(false, |p| p.len() != ty.depth || p.iter().any(|e| e.0 > 2))) }
pub const ATTEMPTS: u64 = 4;
/// One attempt of a step. Witness generation runs Check on every input (same code, same caps); None = an input is invalid, or a public abort.
pub fn step_hook(s: &Sys, id: usize, ch: &[&Obj], app: &App, seed: &Dg, hk: &mut Hook, log: bool) -> Option<Obj> { s.ty.get(id)?.as_ref()?; let ci = s.r.c[id].as_ref()?;
    if !typed(s, id, ch, app) { return None; }
    let t = std::time::Instant::now(); if hk.coins.is_empty() { let mut v = vec![id as u64, ch.len() as u64]; // a repeated seed must not repeat coins on other inputs
        for a in ch { v.extend(a.x.iter().chain(&a.acc).chain(&a.proof)); } v.extend(app.sk); for e in app.path.iter().flatten() { v.push(1 + e.0 as u64); v.extend(e.1.concat()); } if let Some((_, x)) = app.sim { v.extend(x); }
        hk.coins = prg(&v.chunks(8).enumerate().fold(*seed, |k, (i, c)| h(tweak(T_PRG, 3, 1, i as u64), &k, &std::array::from_fn(|j| *c.get(j).unwrap_or(&0)))), 3, ncoins(s)); }
    let mut c = Cx::new(Mode::Witness, &ci.sh); let mut o = build(&mut c, s, true, id, ch, app, hk); if log { eprint!("witness {:.1} | ", t.elapsed().as_secs_f64() * 1e3); }
    let (w, test) = (c.finish().0, hk.force || !hk.dbg.replay.is_empty() || hk.dbg.lazy); if !w.ok && !hk.force { return None; } hk.force = true; o.proof = prove_dbg(ci, &s.r.key, w, seed, log, &mut hk.dbg)?;
    (test || !ci.sh.zk || check(s, &o)).then_some(o) } // a hiding object is checked before release (faults)
pub fn step(s: &Sys, id: usize, ch: &[&Obj], app: &App, seed: &Dg) -> Option<Obj> {
    for a in 0..ATTEMPTS { let mut hk = Hook::default(); let o = step_hook(s, id, ch, app, &h(tweak(T_PRG, 3, 0, a), seed, &[0; 8]), &mut hk, false); if o.is_some() || !hk.force { return o; } } None }
pub fn fresh() -> Dg { use std::io::Read; let mut b = [0u8; 32]; std::fs::File::open("/dev/urandom").unwrap().read_exact(&mut b).unwrap(); unsafe { std::mem::transmute(b) } }
/// Input-independent true coins for one attempt; may be collected ahead of time, used once.
pub fn true_coins(s: &Sys, id: usize) -> Hook<'static> {
    Hook { coins: true_words(ncoins(s)), dbg: Dbg { pool: true_words(s.ty[id].as_ref().map_or(0, |t| t.sh.zk as usize * pool_len(&t.sh))), ..Default::default() }, ..Default::default() } }
pub fn step_true(s: &Sys, id: usize, ch: &[&Obj], app: &App) -> Option<Obj> { for _ in 0..ATTEMPTS { let mut hk = true_coins(s, id); let o = step_hook(s, id, ch, app, &[0; 4], &mut hk, false); if o.is_some() || !hk.force { return o; } } None }
pub fn prove_base(s: &Sys, id: usize, app: &App) -> Option<Obj> { step(s, id, &[], app, &fresh()) }
pub fn rerand(s: &Sys, id: usize, o: &Obj) -> Option<Obj> { step(s, id, &[o], &App::default(), &fresh()) }
pub fn absorb(s: &Sys, id: usize, o: &Obj, path: Vec<(usize, [Dg; 2])>) -> Option<Obj> { step(s, id, &[o], &App { path: Some(path), ..Default::default() }, &fresh()) }
pub fn merge(s: &Sys, id: usize, a: &Obj, b: &Obj) -> Option<Obj> { step(s, id, &[a, b], &App::default(), &fresh()) }
pub fn simulate(s: &Sys, id: usize, tau: [u64; 12], x: Dg) -> Option<Obj> { step(s, id, &[], &App { sim: Some((tau, x)), ..Default::default() }, &fresh()) }
/// id:k:child:cb:depth:SHAPE
pub fn parse(a: &[&str]) -> Vec<(usize, Ty)> { a.iter().map(|s| { let p: Vec<&str> = s.split(':').collect(); let n = |i: usize| p[i].parse::<usize>().unwrap(); (n(0), Ty { k: n(1), child: n(2), cb: n(3), depth: n(4), sh: Shape::parse(p[5]) }) }).collect() }
