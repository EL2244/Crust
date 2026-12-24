//! Constructions 1 and 2 at toy sizes: honest runs, each check, and each item of Proposition 13 carried to a forgery.
use walk::{fp::*, hash::*, host::*, threshold::*, walk::*};
const P: Params = Params { l: 24, h: 1, w: 2, g: 2, ty: TY_DIRECT }; const FW: Fw = Fw { p: P, delta: 15, q0: 15, rules: ALL };
const M: Dg = [1, 1, 2, 3]; const EVIL: Dg = [6, 6, 6, 6]; const OK: Msg = Msg::Sighash(M);
fn ctx() -> Ctx { Ctx::one([7; 3]) }
fn group(fw: &Fw, s: u64) -> Group { Group::new(fw, &ctx(), &mut Rng::new(s), |_, _, _, _| {}).unwrap() }
fn good(s: &Sig, ak: &Desc, m: &Dg) -> bool { s.check(P.l, TY_DIRECT, ak, m) }
fn col(t: &[Vec<Dg>], x: usize) -> Vec<Dg> { t.iter().map(|r| r[x]).collect() }
/// Adds every secret of the layers picked by f, from the given keys.
fn know(seen: &mut Seen, ks: &[(u64, Dg)], f: impl Fn(usize) -> bool) { for n in 0..P.insts() { for i in (0..=P.lp()).filter(|&i| f(i)) { for v in 0..P.layer(i) { seen.0.insert((n, i, v), node_secret(&P, ks, n, i, v)); } } } }
fn holds(d: &Dev) -> Seen { let mut s = Seen::default(); for w in (0..3).filter(|&w| w != d.id) { know(&mut s, &term_keys(&ctx(), &d.s[w]), |i| i % 3 == w); } s }
fn learn(seen: &mut Seen, o: &Opened) { for (j, x) in &o.x { seen.0.entry((inst_of(&P, &o.d), j - P.h, win_of(&P, &o.d, j - P.h))).or_insert(*x); } }
/// Tries 256 randomizers: with four digests per accepted one, this succeeds only where a good share of all paths is covered.
fn forges(seen: &Seen, tab: &Cache, ak: &Desc) -> bool { (0..256).any(|i| seen.forge(tab, ak, &[i, 9, 9, 0], &EVIL).is_some_and(|s| good(&s, ak, &EVIL))) }
/// A graph of the adversary's own: its layers under pid, and their secrets.
fn own_graph(pid: u64) -> (Cache, Seen) { let (ks, mut t, mut s) = ([(0, [66; 4])], Cache::new(&P, pid, true), Seen::default()); know(&mut s, &ks, |_| true);
    for n in 0..P.insts() { for i in (0..=P.lp()).rev() { t.lab[n][i] = layer_from(&P, &ks, pid, n, i, t.lab[n].get(i + 1).map_or(&[], |x| x)); } } (t, s) }
fn top(t: &mut Cache) -> Desc { for n in 0..P.insts() { t.top[P.h][n] = t.lab[n][0][0]; } t.finish() }
fn through(d: &Dg, target: &Dg, i: usize) -> bool { inst_of(&P, d) == inst_of(&P, target) && win_of(&P, d, i) == win_of(&P, target, i) }
fn interpolate(pts: &[(Fp, Fp)], z: Fp) -> Fp { pts.iter().fold(Fp::ZERO, |s, &(x, y)| { let (n, d) = pts.iter().filter(|q| q.0 != x).fold((y, Fp::ONE), |a, q| (a.0 * (z - q.0), a.1 * (x - q.0))); s + n * d.inv() }) }

// ---- honest runs and single checks ----
#[test] fn two_of_three_all_quorums() { let mut g = group(&FW, 1); let ak = g.ak(); assert!(g.d.iter().all(|d| d.address() == Some((ak, ctx())) && d.record_bytes() == 288 && d.count == 2));
    for a in 0..3 { for b in 0..3 { if a != b { let s = g.sign(a, b, &M).unwrap().0; assert!(good(&s, &ak, &M) && !good(&s, &ak, &EVIL)); assert_eq!(s, g.sign(b, a, &M).unwrap().0); } } }
    assert!(g.session(0, 1, &OK, &Msg::Sighash(EVIL)).is_none() && g.d[0].confirm(0, &OK).is_none() && g.d[0].confirm(3, &OK).is_none()); }
#[test] fn firmware_and_ctx() { let r = &mut Rng::new(2);
    for p in [Params { ty: TY_BATCH, ..P }, Params { ty: TY_CHAIN, ..P }, Params { h: 0, ..P }] { assert!(Cer::new(&Fw { p, ..FW }, &ctx(), 0, r).is_none()); }
    for c in [Ctx { n0: 4, ..ctx() }, Ctx { t: 1, ..ctx() }, Ctx::two(4, 3, 3, [0; 3]), Ctx::two(1, 3, 3, [0; 3])] { assert!(Cer::new(&FW, &c, 0, r).is_none()); }
    assert!(ceremony(&FW, &[ctx(), ctx(), Ctx::one([8; 3])], r, |_, _, _, _| {}).is_none()); }
#[test] fn steps_run_once_in_order_behind_the_barrier() { let r = &mut Rng::new(3); let (c, t) = start(&FW, &[ctx(); 3], r, &mut [0; 3]).unwrap();
    let mut x = c[0].clone(); assert!(x.turn(0, &[]).is_none() && x.attest(&[Z]).is_none() && x.open(&[Z; 3]).is_none() && x.barrier(&col(&t, 0)).is_some() && x.barrier(&col(&t, 0)).is_none() && x.turn(0, &[]).is_some());
    for y in [1, 2] { let (mut x, mut bad) = (c[0].clone(), col(&t, 0)); bad[y][0] ^= 1; assert!(x.barrier(&bad).is_none() && x.barrier(&col(&t, 0)).is_none() && x.turn(0, &[]).is_none()); }
    let (_, t2) = start(&FW, &[ctx(); 3], r, &mut [0; 3]).unwrap(); assert!(c[1].clone().barrier(&col(&t2, 1)).is_none());
    let mut x = Cer::new(&FW, &ctx(), 0, r).unwrap(); let cm = x.seeds(&[Z; 3]).unwrap(); let o = x.open(&[cm, cm, cm]).unwrap(); assert!(x.identify(&[o, o, o]).is_none()); }
#[test] fn any_altered_layer_stops_the_ceremony() { for (c, n0) in [(ctx(), 3), (Ctx::two(2, 3, 4, [0; 3]), 4)] { for x in 0..n0 { for i in (0..=P.lp()).filter(|&i| c.class(i) == c.missing(x)) {
    assert!(ceremony(&FW, &vec![c; n0], &mut Rng::new(4), |y, n, j, l| if (y, n, j) == (x, 1, i) { l[0][0] ^= 1 }).is_none()); } } } }
#[test] fn approvals_are_counted() { let mut g = group(&FW, 5); for i in 2..15 { assert!(g.sign(0, 1, &[i; 4]).is_some()); } assert!(g.d[0].confirm(1, &OK).is_none() && g.d[1].confirm(2, &OK).is_none() && g.d[2].confirm(0, &OK).is_some());
    let c = Ctx::two(2, 3, 3, [0; 3]); let mut q = Quorum::new(&FW, &c, &mut Rng::new(5)).unwrap(); for i in 0..15 { assert!(q.sign(0b011, &[i; 4]).is_some()); } assert!(q.sign(0b101, &M).is_none() && q.sign(0b110, &M).is_none()); }
#[test] fn completion_needs_tests_and_both_tags() { let r = &mut Rng::new(6); let (c, tab, setup) = ceremony(&FW, &[ctx(); 3], r, |_, _, _, _| {}).unwrap();
    let mut g = Group { d: c.into_iter().map(|x| x.into_device(r).unwrap()).collect(), tab, gamma: vec![vec![vec![]; 3]; 3], setup, deal: [0; 3], tests: [0; 3] }; for z in 0..3 { g.redeal(z); }
    let t = Msg::Test(r.dg()); assert!(g.d[0].address().is_none() && g.session(0, 1, &t, &t).is_some() && g.session(0, 2, &OK, &OK).is_some() && g.d[0].stored_tags().is_none() && !g.d[0].finish(&[Z; 3]));
    let mut bad = g.clone(); bad.gamma[2][1][3] = Fp::ONE; assert!(!bad.test(r) && bad.d.iter().all(|d| d.address().is_none()));
    let new = Dev::newcomer(&FW, &ctx(), 2, &[g.d[0].replace(2), g.d[1].replace(2), None], r).unwrap(); assert!(!new.complete);
    g.session(0, 2, &t, &t).unwrap(); g.session(1, 2, &t, &t).unwrap(); let s: Vec<_> = g.d.iter().map(|d| d.stored_tags().unwrap()).collect();
    assert!(!g.d[0].finish(&[Z, s[1][0], Z]) && !g.d[0].finish(&[Z, s[0][1], s[0][2]]) && g.d[0].finish(&[Z, s[1][0], s[2][0]])); }
#[test] fn respond_checks_token_tag_and_mac() { let mut g = group(&FW, 7); let (a, b) = (g.d[0].confirm(1, &OK).unwrap(), g.d[1].confirm(0, &OK).unwrap()); let (gm, e) = (g.gamma_at(1, 0, &OK, &b), Msg::Sighash(EVIL));
    let o = g.d[0].respond(1, &OK, &a.rho, &a.token, &b.rho, &b.tag, &gm); assert!(o.is_some() && o == g.d[0].respond(1, &OK, &a.rho, &a.token, &b.rho, &b.tag, &gm));
    let b2 = g.d[1].confirm(0, &e).unwrap(); let gm2 = g.gamma_at(1, 0, &e, &b2); let c = g.d[2].confirm(0, &OK).unwrap(); let gc = g.gamma_at(2, 0, &OK, &c);
    let (z, lie) = (point(&g.ak(), 3, &M), Fp(b.rho) + Fp::ONE); let tg = tag(&ALL, &g.d[1].s[2], 1, 0, L::Share, &[&z.0, &lie.0]); let d = &mut g.d[0];
    assert!(d.respond(1, &e, &a.rho, &a.token, &b2.rho, &b2.tag, &gm2).is_none() && d.respond(1, &OK, &a.rho, &a.token, &b2.rho, &b2.tag, &gm2).is_none() && d.respond(2, &OK, &a.rho, &a.token, &c.rho, &c.tag, &gc).is_none());
    assert!(d.respond(1, &OK, &lie.0, &a.token, &b.rho, &b.tag, &gm).is_none() && d.respond(1, &OK, &a.rho, &b.token, &b.rho, &b.tag, &gm).is_none() && d.respond(1, &OK, &a.rho, &a.token, &a.rho, &a.tag, &gm).is_none());
    for x in [Fp(gm), Fp(gm) + Fp::ONE, Fp(gm) + lie] { assert!(d.respond(1, &OK, &a.rho, &a.token, &lie.0, &tg, &x.0).is_none()); } }
#[test] fn replacement_and_rebuilding() { let (mut g, r) = (group(&FW, 8), &mut Rng::new(9)); let (ak, s, old) = (g.ak(), g.sign(0, 2, &M).unwrap().0, g.gamma.clone());
    for y in 0..3 { let h: [_; 3] = core::array::from_fn(|x| g.d[x].replace(y)); g.d[y] = Dev::newcomer(&FW, &ctx(), y, &h, r).unwrap(); g.redeal(y); assert!(g.d[y].complete && g.gamma == old && g.sign(0, 2, &M).unwrap().0 == s);
        let mut one = h.clone(); one[(y + 1) % 3] = None; let mut hd = h.clone(); hd[(y + 1) % 3].as_mut().unwrap().hd.lambda[0] ^= 1;
        assert!(Dev::newcomer(&FW, &ctx(), y, &one, r).is_none() && Dev::newcomer(&FW, &ctx(), y, &hd, r).is_none() && Dev::newcomer(&FW, &Ctx::one([8; 3]), y, &h, r).is_none() && Dev::newcomer(&Fw { p: Params { g: 0, ..P }, ..FW }, &ctx(), y, &h, r).is_none()); }
    let mut t = Cache::new(&P, ak[2], true); for n in 0..P.insts() { for i in (0..=P.lp()).rev() { let b = t.lab[n].get(i + 1).cloned().unwrap_or_default(); t.lab[n][i] = g.d[(i % 3 == 0) as usize].layer(n, i, &b).unwrap(); } }
    assert!(top(&mut t) == ak && t.lab == g.tab.lab && g.d[0].layer(0, 3, &g.tab.lab[0][4]).is_none()); }
#[test] fn t_of_n_in_both_layouts() { for (t, n, n0) in [(3, 5, 3), (3, 5, 4), (2, 2, 4), (4, 4, 3), (2, 4, 3)] { let (c, r) = (Ctx::two(t, n, n0, [0; 3]), &mut Rng::new(10)); let mut q = Quorum::new(&Fw { q0: 99, ..FW }, &c, r).unwrap(); let ak = q.ak();
    assert!(q.s.iter().all(|s| s.address() == Some((ak, c))));
    for set in subsets(n, t) { let (s, v) = q.sign(set, &M).unwrap(); assert!(good(&s, &ak, &M) && !good(&s, &ak, &EVIL) && v.len() == 2 * t - 1);
        let ex: Vec<Keys> = members(set).iter().map(|&j| q.s[j].export()).collect(); assert!(rebuild(&FW, &ex).unwrap().lab == q.tab.lab && rebuild(&FW, &ex[1..]).is_none()); }
    if n > t { let from: Vec<_> = (1..=t).map(|i| (i, q.s[i].replace(0).unwrap())).collect(); assert!(Signer::newcomer(&FW, &c, 0, &from[1..], r).is_none());
        let mut twice = from.clone(); twice[0].0 = twice[1].0; let mut bad = from.clone(); for x in &mut bad { for k in &mut x.1.k { k.2[0] ^= 1; } } let mut part = from.clone(); part[0].1.complete = false;
        assert!(Signer::newcomer(&FW, &c, 0, &twice, r).is_none() && Signer::newcomer(&FW, &c, 0, &bad, r).is_none() && !Signer::newcomer(&FW, &c, 0, &part, r).unwrap().complete);
        q.s[0] = Signer::newcomer(&FW, &c, 0, &from, r).unwrap(); q.next[0] = 0; assert!(q.s[0].complete && good(&q.sign((1 << t) - 1, &M).unwrap().0, &ak, &M)); } } }
#[test] fn enrollment_checks_headers_keys_and_table() { for n0 in [3, 4] { let (c, r) = (Ctx::two(3, 5, n0, [0; 3]), &mut Rng::new(11)); let (mut cs, tab, _) = ceremony(&FW, &vec![c; n0], r, |_, _, _, _| {}).unwrap();
    let k: Vec<Keys> = cs.iter().map(|x| x.enroll(0).unwrap()).collect(); let mut s = Signer::enroll(&FW, &c, 0, &k, &tab, r).unwrap(); assert!(s.address().is_none());
    let mut b = k.clone(); b[1].hd.theta[0][0][0] ^= 1; assert!(Signer::enroll(&FW, &c, 0, &b, &tab, r).is_none() && Signer::enroll(&FW, &c, 0, &k[1..], &tab, r).is_none() && Signer::enroll(&FW, &c, 1, &k, &tab, r).is_none());
    b = k.clone(); for x in &mut b[0].k { x.2[0] ^= 1; } assert!(Signer::enroll(&FW, &c, 0, &b, &tab, r).unwrap().k == s.k); for x in &mut b[1].k { x.2[0] ^= 1; } assert!(Signer::enroll(&FW, &c, 0, &b, &tab, r).is_none());
    for i in 0..=P.lp() { let mut t = tab.clone(); t.lab[2][i][0][1] ^= 1; assert!(Signer::enroll(&FW, &c, 0, &k, &t, r).is_none()); } let mut t = tab.clone(); t.top[0][0][0] ^= 1; assert!(Signer::enroll(&FW, &c, 0, &k, &t, r).is_none());
    assert!(Signer::enroll(&Fw { p: Params { g: 0, ..P }, ..FW }, &c, 0, &k, &tab, r).is_none() && Signer::enroll(&FW, &Ctx { rest: [1; 3], ..c }, 0, &k, &tab, r).is_none());
    for j in [0, 0, 1, 2, 3] { assert_eq!(cs[0].ack(j), Some(false)); } assert!(cs[0].ack(4) == Some(true) && cs[0].enroll(0).is_none() && cs[0].pair.is_empty());
    for x in 0..n0 { assert!(!s.complete); s.completion(0); s.completion(x); } assert!(s.complete); } }
#[test] fn nonces_are_burnt_and_sessions_bound() { let (c, r) = (Ctx::two(3, 5, 4, [0; 3]), &mut Rng::new(12)); let mut q = Quorum::new(&FW, &c, r).unwrap(); let s = Session { set: 0b10101, m: M, a: vec![q.s[0].commit(3), q.s[2].commit(0)] };
    assert!(q.s[0].confirm_last(&s).is_none() && q.s[1].confirm(&s, &Z, 0).is_none() && q.s[4].confirm(&s, &Z, 0).is_none() && q.s[4].confirm_last(&Session { set: 0b10001, ..s.clone() }).is_none());
    let l = q.s[4].confirm_last(&s).unwrap(); assert!(q.s[0].confirm(&s, &l.0, 4).is_none()); let (a, b) = (q.s[0].confirm(&s, &l.0, 3).unwrap(), q.s[2].confirm(&s, &l.0, 0).unwrap());
    let c2 = q.s[0].commit(2); assert!(q.s[0].confirm(&s, &Z, 3).is_none() && q.s[0].confirm(&Session { a: vec![c2, s.a[1]], ..s.clone() }, &Z, 2).is_none()); let rs = [a.0, b.0, l.0];
    assert!(q.s[0].respond(&s, &rs, &a.1).is_some() && q.s[0].respond(&s, &[a.0, b.0, Z], &a.1).is_none() && q.s[0].respond(&s, &[a.0, Z, l.0], &a.1).is_none() && q.s[0].respond(&s, &rs, &b.1).is_none());
    let s2 = Session { a: vec![s.a[0], com(2, &Z)], ..s.clone() }; assert!(q.s[4].respond(&s2, &[a.0, Z, l.0], &l.1).is_none() && q.s[4].respond(&Session { m: EVIL, ..s.clone() }, &rs, &l.1).is_none() && q.s[4].confirm_last(&s2).unwrap().0 != l.0);
    q.s[0].reset(r); assert!(q.s[0].confirm(&s, &Z, 3).is_none()); }
#[test] fn refusals_in_construction_1() { let r = &mut Rng::new(13); assert!(Cer::new(&Fw { delta: 14, ..FW }, &ctx(), 0, r).is_none());
    let (c, t) = start(&FW, &[ctx(); 3], r, &mut [0; 3]).unwrap(); let mut x = c[0].clone(); assert!(x.barrier(&col(&t, 0)).is_some() && x.attest(&[Z]).is_none());
    let mut d = ceremony(&FW, &[ctx(); 3], r, |_, _, _, _| {}).unwrap().0.remove(0).into_device(r).unwrap(); let from = |y: usize| tag(&ALL, &d.s[3 - y], y, 0, L::Stored, &[&d.hd.lambda]);
    let t = [Z, from(1), from(2)]; assert!(!d.finish(&t)); // valid tags, but no test session
    let mut g = group(&FW, 13); let mut hd = g.d[0].hd.clone(); hd.theta[1][0][0] ^= 1; assert!(lambda_of(&FW, &hd, &g.tab).unwrap() != hd.lambda);
    for x in [0, 1] { let h = [g.d[0].replace(2), g.d[1].replace(2), None]; let (mut seed, mut part) = (h.clone(), h); seed[x].as_mut().unwrap().seed[0] ^= 1; part[x].as_mut().unwrap().complete = false;
        assert!(Dev::newcomer(&FW, &ctx(), 2, &seed, r).is_none() && !Dev::newcomer(&FW, &ctx(), 2, &part, r).unwrap().complete); }
    let (a, b) = (g.d[0].confirm(1, &OK).unwrap(), g.d[1].confirm(0, &OK).unwrap()); let (mut gm, mut c) = (g.gamma_at(1, 0, &OK, &b), 0u128);
    for (x, p) in gm.iter_mut().zip([!18u64, !0, !0, !0 >> 1]) { c += *x as u128 + p as u128; *x = c as u64; c >>= 64; }
    assert!(g.d[0].respond(1, &OK, &a.rho, &a.token, &b.rho, &b.tag, &gm).is_none()); }
#[test] fn refusals_in_construction_2() { let (c, r) = (Ctx::two(3, 5, 3, [0; 3]), &mut Rng::new(14)); let mut q = Quorum::new(&FW, &c, r).unwrap(); let a = q.s[0].commit(0);
    for (set, n) in [(0b011, 2), (0b1111, 2), (0b100011, 2), (0b111, 1), (0b111, 3)] { assert!(q.s[0].confirm(&Session { set, m: M, a: vec![a; n] }, &Z, 0).is_none()); }
    let s = Session { set: 0b111, m: M, a: vec![a; 2] }; assert!(sid(&q.ak(), &s) != sid(&q.ak(), &Session { set: 0b1011, ..s.clone() }) && q.s[0].confirm(&s, &Z, 0).is_some());
    q.s[2].count = FW.q0; assert!(q.s[2].confirm_last(&s).is_none());
    let from: Vec<_> = (1..4).map(|i| (i, q.s[i].replace(0).unwrap())).collect(); let mut own = from.clone(); own[0].0 = 0;
    assert!(Signer::newcomer(&FW, &c, 0, &own, r).is_none() && Signer::newcomer(&FW, &c, 0, &[&from[..], &from[..1]].concat(), r).is_none()); }

// ---- Proposition 13: each attack forges without the rule and fails with it ----
#[test] fn item1_attesting_only_the_root() { for keep in [false, true] { let (fw, r) = (Fw { rules: Rules { attest_table: keep, ..ALL }, ..FW }, &mut Rng::new(21));
    let (mut c, t) = start(&fw, &[ctx(); 3], r, &mut [0; 3]).unwrap(); let th: Vec<_> = (0..3).map(|x| c[x].barrier(&col(&t, x)).unwrap()).collect(); let (mut own, mut seen) = own_graph(c[0].pid);
    for n in 0..P.insts() { let mut lab = vec![vec![]; P.lp() + 1]; while c[0].next_layer(n).is_some() { for x in [0, 1] { let Some(i) = c[x].next_layer(n) else { continue };
        let given = if (x, i) == (1, 1) { own.lab[n][1].clone() } else { lab[i].clone() }; for (j, l) in c[x].turn(n, &given).unwrap() { lab[j] = l; } } } own.lab[n][0] = lab[0].clone(); }
    let ak = top(&mut own); let (a, b) = (c[0].attest(&th[1][0]).unwrap(), c[1].attest(&th[0][1]).unwrap()); let from2 = |y: usize, l: &Dg| tag(&fw.rules, &c[2].pair[y], 2, y, L::Table, &[l]); let (ta, tb) = (from2(0, &a.0), from2(1, &b.0));
    let ok = c[0].accept(&[Z, b.1[0], ta]).is_some() & c[1].accept(&[a.1[1], Z, tb]).is_some(); assert_eq!(ok, !keep); if keep { continue; }
    let (s0, s1) = (c[2].seed(0).unwrap(), c[2].seed(1).unwrap()); let mut d: Vec<Dev> = c.drain(..2).map(|x| x.into_device(r).unwrap()).collect(); let h = |seed| Some(Handover { seed, hd: d[0].hd.clone(), complete: false });
    let me = Dev::newcomer(&fw, &ctx(), 2, &[h(s1), h(s0), None], r).unwrap(); d.push(me); // what corrupt device 2 computes from its seeds and the header
    let mut g = Group { d, tab: own.clone(), gamma: vec![vec![vec![]; 3]; 3], setup: Setup::default(), deal: [0; 3], tests: [0; 3] }; for z in 0..3 { g.redeal(z); }
    for (x, y) in [(0, 1), (1, 2), (2, 0)] { let m = Msg::Test(r.dg()); g.session(x, y, &m, &m).unwrap(); } let s: Vec<_> = g.d.iter().map(|d| d.stored_tags().unwrap()).collect();
    for x in 0..2 { assert!(g.d[x].finish(&core::array::from_fn(|y| s[y][x])) && g.d[x].address().unwrap().0 == ak); }
    know(&mut seen, &term_keys(&ctx(), &s0), |i| i == 0); assert!(forges(&seen, &own, &ak)); } }
#[test] fn item2_tags_without_a_direction() { for keep in [false, true] { let (fw, r) = (Fw { rules: Rules { directed_tags: keep, ..ALL }, ..FW }, &mut Rng::new(22));
    let (c, t) = start(&fw, &[ctx(); 3], r, &mut [0; 3]).unwrap(); let (mut own, seen) = own_graph(c[0].pid); let ak = top(&mut own);
    let mut alone = |x: usize| { let mut d = c[x].clone(); d.barrier(&t[x])?; for n in 0..P.insts() { while let Some(i) = d.next_layer(n) { d.turn(n, &own.lab[n][i])?; } } let a = d.attest(&[Z])?; d.accept(&a.1)?; d.into_device(r) };
    let (d0, d2) = (alone(0), alone(2)); assert_eq!(d0.is_some(), !keep); if keep { continue; } let (mut d0, d2) = (d0.unwrap(), d2.unwrap());
    assert!(d0.hd.ak == ak && forges(&seen, &own, &ak)); // the host alone
    let (s0, s2, g10) = (c[1].seed(0).unwrap(), c[1].seed(2).unwrap(), &d2.deal()[1]); let m = Msg::Test(r.dg()); // device 1 is corrupt
    let (a, z) = (d0.confirm(1, &m).unwrap(), point(&ak, 0b011, &m.m())); let rho = eval(&s0, L::F, 1, 0, 15, z);
    d0.respond(1, &m, &a.rho, &a.token, &rho.0, &tag(&fw.rules, &s2, 1, 0, L::Share, &[&z.0, &rho.0]), &(ev(g10, z) - eval(&s0, L::E, 1, 0, 15, z)).0).unwrap();
    let (a, z) = (d0.confirm(2, &m).unwrap(), point(&ak, 0b101, &m.m())); d0.respond(2, &m, &a.rho, &a.token, &a.rho, &a.tag, &(eval(&s2, L::B, 2, 0, 15, z) + scalar(&s2, 2, 0) * Fp(a.rho)).0).unwrap();
    let s = d0.stored_tags().unwrap(); assert!(d0.finish(&s) && d0.address().unwrap().0 == ak); } }
#[test] fn item3_no_tag_on_shares() { for keep in [false, true] { let mut g = group(&Fw { rules: Rules { tag_shares: keep, ..ALL }, ..FW }, 23); let (ak, mut seen) = (g.ak(), holds(&g.d[2])); assert!(!forges(&seen, &g.tab, &ak));
    let (a, z, sx) = (g.d[0].confirm(1, &OK).unwrap(), point(&ak, 3, &M), g.d[2].s[1]); let (b, dl) = (eval(&sx, L::B, 1, 0, 15, z), scalar(&sx, 1, 0));
    for i in 0..1000 { if let Some(o) = g.d[0].respond(1, &OK, &a.rho, &a.token, &Fp::int(i).0, &Z, &(b + dl * Fp::int(i)).0) { learn(&mut seen, &o); } }
    assert_eq!(forges(&seen, &g.tab, &ak), !keep); } }
#[test] fn item4_no_check_of_the_seeds() { for keep in [false, true] { let fw = Fw { rules: Rules { check_seeds: keep, ..ALL }, ..FW }; let mut g = group(&fw, 24); let (ak, mut seen, lie) = (g.ak(), holds(&g.d[1]), [9; 4]);
    let new = Dev::newcomer(&fw, &ctx(), 2, &[g.d[0].replace(2), Some(Handover { seed: lie, ..g.d[1].replace(2).unwrap() }), None], &mut Rng::new(1)); assert_eq!(new.is_some(), !keep); let Some(new) = new else { continue };
    let c0 = |s: &Dg, l| poly(s, l, 1, 0, 15)[0]; let sy = g.d[1].s[0]; let dl = (g.gamma[1][0][0] - new.deal()[1][0] - c0(&sy, L::E) + c0(&lie, L::E)) * (c0(&sy, L::F) - c0(&lie, L::F)).inv();
    let (a, b, z) = (g.d[0].confirm(1, &OK).unwrap(), g.d[1].confirm(0, &OK).unwrap(), point(&ak, 3, &M)); let (gm, sz) = (Fp(g.gamma_at(1, 0, &OK, &b)), g.d[1].s[2]);
    for i in 1..1000 { let rho = Fp(b.rho) + Fp::int(i); learn(&mut seen, &g.d[0].respond(1, &OK, &a.rho, &a.token, &rho.0, &tag(&ALL, &sz, 1, 0, L::Share, &[&z.0, &rho.0]), &(gm + dl * Fp::int(i)).0).unwrap()); }
    assert!(forges(&seen, &g.tab, &ak)); } }
#[test] fn item5_approvals_past_the_degree() { for (q0, wins) in [(99, true), (7, false)] { let mut g = group(&Fw { delta: 7, q0, ..FW }, 25); let (ak, mut seen, s) = (g.ak(), holds(&g.d[1]), g.d[1].s); let z = |m: &Dg| point(&ak, 3, m);
    let pts: Vec<(Fp, Fp)> = (0..8).filter_map(|i| Some((z(&[i; 4]), Fp(g.d[0].confirm(1, &Msg::Sighash([i; 4]))?.rho)))).collect();
    if q0 == 99 { assert!(interpolate(&pts[..7], z(&M)) != eval(&g.d[0].s[1], L::F, 0, 1, 7, z(&M))); }
    let (rt, dt) = grind(&[5; 4], &ak, &EVIL); let (mut n, mut used) = (100, 0);
    for i in (0..=P.lp()).filter(|i| i % 3 == 1) { let m = loop { n += 1; let m = [n; 4]; let r = coin1(&s[2], 0, 1, z(&m), &interpolate(&pts, z(&m)).0, &eval(&s[0], L::F, 1, 0, 7, z(&m)).0); if through(&grind(&r, &ak, &m).1, &dt, i) { break Msg::Sighash(m); } };
        g.d[1].count = 0; if let Some((o, _)) = g.session(1, 0, &m, &m) { learn(&mut seen, &o[0]); used += 1; } }
    assert!(seen.forge(&g.tab, &ak, &rt, &EVIL).is_some_and(|x| good(&x, &ak, &EVIL)) == wins && used <= 8); } }
#[test] fn item6_rolling_back_a_nonce() { for (n0, back) in [(3, true), (4, true), (3, false)] { let c = Ctx::two(3, 5, n0, [0; 3]); let q = Quorum::new(&Fw { q0: 99, ..FW }, &c, &mut Rng::new(26)).unwrap(); let ak = q.ak();
    let s = Session { set: 0b00111, m: M, a: vec![q.s[0].commit(0), com(1, &Z)] }; let (mut h, id, mut seen) = (q.s[0].clone(), sid(&ak, &s), Seen::default()); let r0 = h.confirm(&s, &Z, 0).unwrap().0; let (rt, dt) = grind(&[5; 4], &ak, &EVIL); let mut n = 0;
    let ours = |w: usize| -> Vec<(u64, Dg)> { c.names().into_iter().filter(|e| e & 1 == 1).map(|e| (e, q.s[1].k.iter().chain(&q.s[2].k).find(|x| (x.0, x.1) == (w, e)).unwrap().2)).collect() };
    for i in 0..=P.lp() { let last = loop { n += 1; if through(&grind(&coin2(&id, &[r0, Z, [n; 4]]), &ak, &M).1, &dt, i) { break [n; 4]; } }; if back { h = q.s[0].clone(); }
        let Some((r, tok)) = h.confirm(&s, &last, 0) else { continue }; let o = h.respond(&s, &[r, Z, last], &tok).unwrap(); let (x, y) = (o.x[i].1, node_secret(&P, &ours(c.class(i)), inst_of(&P, &dt), i, win_of(&P, &dt, i)));
        seen.0.insert((inst_of(&P, &dt), i, win_of(&P, &dt, i)), core::array::from_fn(|k| x[k] ^ y[k])); }
    assert_eq!(seen.forge(&q.tab, &ak, &rt, &EVIL).is_some_and(|x| good(&x, &ak, &EVIL)), back); } }
#[test] fn item7_second_encoding_of_a_share() { for keep in [false, true] { let mut g = group(&Fw { rules: Rules { one_encoding: keep, ..ALL }, ..FW }, 27); let (a, b, z) = (g.d[0].confirm(1, &OK).unwrap(), g.d[1].confirm(0, &OK).unwrap(), point(&g.ak(), 3, &M));
    let (mut rho, mut c, gm) = (b.rho, 0u128, g.gamma_at(1, 0, &OK, &b)); for (x, p) in rho.iter_mut().zip([!18u64, !0, !0, !0 >> 1]) { c += *x as u128 + p as u128; *x = c as u64; c >>= 64; }
    let tg = tag(&ALL, &g.d[1].s[2], 1, 0, L::Share, &[&z.0, &rho]); let (o1, o2) = (g.d[0].respond(1, &OK, &a.rho, &a.token, &b.rho, &b.tag, &gm).unwrap(), g.d[0].respond(1, &OK, &a.rho, &a.token, &rho, &tg, &gm));
    assert_eq!(o2.is_some_and(|o| o.d != o1.d), !keep); } }
