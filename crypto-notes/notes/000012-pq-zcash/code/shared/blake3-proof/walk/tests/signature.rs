use walk::{fp::*, hash::*, host::*, policy::*, walk::*};
fn pp(l: usize, h: usize, w: usize, g: usize) -> Params { Params { l, h, w, g, ty: TY_DIRECT } }
const SK: Dg = [9, 8, 7, 6]; const M: Dg = [1, 1, 2, 3]; const M2: Dg = [1, 1, 2, 4];
#[test] fn hash_matches_blake3_crate() { let mut r = Rng::new(1); for _ in 0..200 { let (k, m, t) = (r.dg(), cat(&r.dg(), &r.dg()), r.dg()[0] >> 6);
    let kb: Vec<u8> = k.iter().flat_map(|x| x.to_le_bytes()).collect(); let mb: Vec<u8> = m.iter().flat_map(|x| x.to_le_bytes()).collect();
    let mut x = blake3::Hasher::new_keyed(&kb.try_into().unwrap()).update(&mb).finalize_xof(); x.set_position(64 * t); let mut o = [0u8; 64]; x.fill(&mut o);
    assert_eq!(o.to_vec(), xof(t, &k, &m).iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>()); } }
#[test] fn field() { let mut r = Rng::new(2); for _ in 0..50 { let (a, b, c) = (Fp::new(r.dg()), Fp::new(r.dg()), Fp::new(r.dg()));
    assert_eq!(a * (b + c), a * b + a * c); assert_eq!(a * a.inv(), Fp::ONE); assert_eq!(a - b + b, a); } assert_eq!(Fp::new([!0; 4]), Fp::int(37)); }
#[test] fn one_verifier_all_parameters() { for (h, w, g) in [(0, 1, 0), (0, 3, 2), (1, 1, 0), (2, 2, 5), (3, 2, 0), (1, 4, 1), (2, 3, 0), (0, 5, 0)] { let p = pp(40, h, w, g); let k = Wallet::new(&SK, 0, &p, true);
    for i in 0..20 { let m = [i, 0, 0, 1]; let s = k.sign(&m); assert_eq!(s, k.sign_cached(&m)); assert_eq!(count(|| s.check(40, TY_DIRECT, &k.ak, &m)), (true, 41)); } } }
#[test] fn every_node_has_its_own_tweak_and_secret() { let p = pp(12, 2, 3, 0); let d = Device::new(&SK, 0, &p); let (mut a, mut x) = (std::collections::HashSet::new(), std::collections::HashSet::new());
    for j in 0..p.h { for q in 0..1 << (2 * j) { assert!(a.insert((j, sel_addr(&p, j, q)))); } }
    for n in 0..p.insts() { for i in 0..=p.lp() { for v in 0..p.layer(i) { assert!(a.insert((p.h + i, node_addr(&p, n, i, v)))); let s = secret(&p, &d.seed, n, i, v); assert!(s[2] >> 40 == 0 && x.insert(s)); } } } }
#[test] fn tampering_fails() { let p = pp(70, 2, 2, 3); let k = Wallet::new(&SK, 0, &p, false); let s = k.sign(&M); let v = |s: &Sig, ak: &Desc, m: &Dg| s.check(70, TY_DIRECT, ak, m); assert!(v(&s, &k.ak, &M));
    for j in 0..70 { for w in 0..11 { let mut t = s.clone(); let b = 1 << ((j * 11 + w) % 64); if w < 3 { t.rows[j].x[w] ^= b } else { t.rows[j].b[w - 3] ^= b } assert!(!v(&t, &k.ak, &M)); } }
    for b in 0..256 { let f = |mut d: Dg| { d[b / 64] ^= 1 << (b % 64); d }; let mut t = s.clone(); t.r = f(t.r); assert!(!v(&t, &k.ak, &M) && !v(&s, &f(k.ak), &M) && !v(&s, &k.ak, &f(M))); }
    let mut t = s.clone(); t.rows.swap(30, 31); assert!(!v(&t, &k.ak, &M)); t = s.clone(); t.rows.pop(); assert!(!v(&t, &k.ak, &M)); assert!(!s.check(70, TY_CHAIN, &k.ak, &M));
    let d = digest(&s.r, &k.ak, &M); let (r, a) = (&s.rows[9], raw_addr(&d, 9) & k.ak[3] & AMASK); let l = label(k.ak[2], 9, a, &r.x, &r.b);
    assert!(l != label(k.ak[2], 10, a, &r.x, &r.b) && l != label(k.ak[2], 9, a ^ 1, &r.x, &r.b) && l != label(k.ak[2] ^ 1, 9, a, &r.x, &r.b)); }
/// A prefix of a signature passes a shorter verifier: the row count must be a function of the key type.
#[test] fn row_count_must_be_fixed_by_type() { let k = Wallet::new(&SK, 0, &pp(70, 1, 2, 0), false); let mut s = k.sign(&M); s.rows.truncate(20); assert!(s.check(20, TY_DIRECT, &k.ak, &M)); }
#[test] fn grind_is_enforced() { let p = pp(30, 1, 2, 8); let k = Wallet::new(&SK, 0, &p, true); let r = [5; 4]; let d = digest(&r, &k.ak, &M); assert!(!ground(&k.ak, &d));
    let mut rows = vec![Row::default(); 30]; k.dev.open(&d, |j, x| rows[j].x = x); k.cache.fill_blocks(&d, &mut rows); assert!(!verify(30, TY_DIRECT, &k.ak, &M, &r, &rows)); }
#[test] fn parameter_sets_do_not_mix() { let ps = [pp(30, 1, 2, 0), pp(30, 2, 2, 0), pp(30, 1, 3, 0), pp(30, 1, 2, 1), pp(31, 1, 2, 0), Params { ty: TY_CHAIN, ..pp(30, 1, 2, 0) }];
    let ks: Vec<Wallet> = ps.iter().map(|p| Wallet::new(&SK, 0, p, false)).collect();
    for a in &ks { for b in &ks { if a.dev.p == b.dev.p { continue; } assert!(a.dev.seed != b.dev.seed && a.ak[2] != b.ak[2] && !a.dev.owns(&b.ak, &b.token));
        let mix = [a.ak[0], a.ak[1], a.ak[2], b.ak[3]]; if mix != a.ak { assert!(!a.sign(&M).check(a.dev.p.l, ty(&mix), &mix, &M)); assert!(a.dev.sign_secrets(&mix, &a.token, &M, |_, _| panic!()).is_none()); } } } }
#[test] fn restore_from_seed_and_replay() { let p = pp(30, 2, 2, 2); let (a, b) = (Wallet::new(&SK, 0, &p, false), Wallet::new(&SK, 0, &p, false)); assert_eq!((a.ak, a.sign(&M)), (b.ak, b.sign(&M))); assert!(a.ak != Wallet::new(&SK, 1, &p, false).ak); }
#[test] fn corrupt_cache_changes_nothing_the_device_emits() { let p = pp(30, 2, 2, 0); let mut k = Wallet::new(&SK, 0, &p, true); let s = k.sign_cached(&M);
    for l in k.cache.lab.iter_mut().flatten().flatten() { l[0] ^= 1; } let t = k.sign_cached(&M); assert!(s.rows.iter().zip(&t.rows).all(|(a, b)| a.x == b.x) && !t.check(30, TY_DIRECT, &k.ak, &M)); assert_eq!(s, k.sign(&M)); }
#[test] fn meter_is_exact() { let p = pp(9, 1, 2, 0); let mut r = Rng::new(3); let ds: Vec<Dg> = (0..30).map(|_| r.dg()).collect();
    for t in [1, 3] { let hid = |i: usize| (p.lp() - i) % t == 0; let n = (0..1u64 << 16).filter(|&x| { let d = [x, 0, 0, 0];
        (0..=p.lp()).all(|i| !hid(i) || ds.iter().any(|e| inst_of(&p, e) == inst_of(&p, &d) && win_of(&p, e, i) == win_of(&p, &d, i))) }).count();
        assert!((meter(&p, &ds, hid) * 65536.0 - n as f64).abs() < 1e-6 && n > 0); } }
/// Full-size rows: if the host chooses R (or the digest has no secret randomizer), about l/4 signatures forge.
#[test] fn host_chosen_randomizer_is_fatal() { let p = pp(96, 2, 3, 0); let k = Wallet::new(&SK, 0, &p, true); let mut r = Rng::new(4); let (rt, mut seen, mut n) = (r.dg(), Seen::default(), 0); let dt = digest(&rt, &k.ak, &M2);
    let mut i = 3; while seen.forge(&k.cache, &k.ak, &rt, &M2).is_none() { let hi = (i + 3).min(p.lp());
        let d = loop { let d = digest(&r.dg(), &k.ak, &M); if inst_of(&p, &d) == inst_of(&p, &dt) && win_of(&p, &d, i) == win_of(&p, &dt, i) && win_of(&p, &d, hi) == win_of(&p, &dt, hi) { break d; } };
        let mut rows = vec![Row::default(); p.l]; k.dev.open(&d, |j, x| rows[j].x = x); seen.add(&p, &d, &rows); n += 1; i = (hi + 1).min(p.lp()); }
    assert!(seen.forge(&k.cache, &k.ak, &rt, &M2).unwrap().check(96, TY_DIRECT, &k.ak, &M2) && n <= 24); }
const C: Cfg = Cfg { l: 40, le: 30, pol: 2, batch: 2 };
#[test] fn policies() { let w = |i, ty| Wallet::new(&SK, i, &Params { ty, ..pp(40, 1, 2, 0) }, false); let (a, b, ch, ba, sub) = (w(0, TY_DIRECT), w(1, TY_DIRECT), w(2, TY_CHAIN), w(3, TY_BATCH), w(4, TY_DIRECT));
    let lf = |k: &Wallet, from, and| Leaf { key: k.ak, from, until: 1000, and }; let ls = [lf(&a, 0, b.ak), lf(&a, 500, Z), lf(&ch, 0, Z), lf(&ba, 0, Z)];
    let t = Tree::new(1, 2, ls.iter().map(|l| l.hash()).collect(), &SK); let root = t.root(); let au = |i: usize, sig, mode| Auth { leaf: ls[i], path: t.path(i), sig, mode }; let v = |k: &Desc, m, now, x: &Auth| verify_hidden(&C, &root, k, m, now, x);
    assert!(v(&Z, &M, 9, &au(0, a.sign(&M), Mode::And(b.sign(&M))))); assert!(!v(&Z, &M, 9, &au(0, a.sign(&M), Mode::Direct))); assert!(!v(&Z, &M, 9, &au(0, a.sign(&M), Mode::And(a.sign(&M)))));
    assert!(!v(&Z, &M, 9, &au(0, a.sign(&M), Mode::And(b.sign(&M2))))); let d = au(1, a.sign(&M), Mode::Direct); assert_eq!(count(|| v(&Z, &M, 500, &d)), (true, 44)); assert!(!v(&Z, &M, 499, &d) && !v(&Z, &M, 1001, &d) && !v(&Z, &M2, 500, &d));
    let mut x = d.clone(); x.leaf.from = 0; assert!(!v(&Z, &M, 9, &x)); x = d.clone(); x.path[0].0 = 2; assert!(!v(&Z, &M, 500, &x)); x.path[0].0 = 3; assert!(!v(&Z, &M, 500, &x));
    let cm = cert_msg(TY_CHAIN, &sub.ak, 50); let c = |s: &Wallet, until| au(2, ch.sign(&cm), Mode::Chain { sub: s.ak, until, sig: s.sign(&M) });
    assert!(v(&Z, &M, 50, &c(&sub, 50)) && !v(&Z, &M, 51, &c(&sub, 50)) && !v(&Z, &M, 51, &c(&sub, 60)) && !v(&Z, &M, 9, &c(&b, 50)));
    assert!(!v(&Z, &cm, 9, &au(2, ch.sign(&cm), Mode::Direct))); assert!(!v(&Z, &M, 500, &au(1, a.sign(&cert_msg(TY_CHAIN, &sub.ak, 900)), Mode::Chain { sub: sub.ak, until: 900, sig: sub.sign(&M) })));
    let pe = Params { ty: TY_EXPOSED, ..pp(30, 0, 2, 0) }; let (mut st, ks, bt) = Batch::issue(&C, [4; 4], &pe); let cert = ba.sign(&cert_msg(TY_BATCH, &bt.root(), 70));
    let e = au(3, cert, Mode::Batch { until: 70, salt: st.salt(4), path: bt.path(4) }); assert!(v(&ks[4], &M, 9, &e) && v(&ks[4], &M2, 9, &e) && !v(&ks[5], &M, 9, &e) && !v(&ks[4], &M, 71, &e));
    let s = st.sign(4, &M).unwrap(); assert!(verify_public(&C, &ks[4], &M, &s) && !verify_public(&C, &ks[4], &M2, &s) && !verify_public(&C, &ks[5], &M, &s));
    assert!(st.sign(4, &M) == Some(s) && st.sign(4, &M2).is_none() && st.sign(3, &M).is_none() && st.sign(9, &M).is_none() && st.sign(5, &M2).is_some() && st.sign(4, &M).is_none());
    let (mut st2, ..) = Batch::issue(&C, [5; 4], &pe); assert!(!verify_public(&C, &ks[4], &M2, &st2.sign(4, &M2).unwrap()));
    assert!(pk(&nk(&SK, 0), &root, &Z) != pk(&nk(&SK, 1), &root, &Z)); }
