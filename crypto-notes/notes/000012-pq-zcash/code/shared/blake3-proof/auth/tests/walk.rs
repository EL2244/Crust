use auth::*; use base::*; use prover::{circuit::*, field::*, prove::prove, verify::verify}; use walk::walk::digest;
const M: Dg = [1, 2, 3, 4]; const M2: Dg = [1, 2, 3, 5]; const SH: &str = "10,49,1,1,8,0,256,6,10,57,19,4,10,32,16";
/// Real proof of gadget f (which returns words to publish); true iff it verifies against the expected statement.
fn real(f: &dyn Fn(&mut Cx) -> Vec<Kv>, want: &[u64]) -> bool { let sh = Shape::parse(SH); let g = |c: &mut Cx| { let w = f(c); let d = chain_in(c, D_STMT, &w); for i in 0..4 { c.public(1 + i, &d[i]); } };
    let mut c = Cx::new(Mode::Setup, &sh); g(&mut c); let ci = c.finish().1.unwrap(); let d = chain(D_STMT, want);
    let p = (0..9).find_map(|s| { let mut c = Cx::new(Mode::Witness, &sh); g(&mut c); prove(&ci, &ci.vk, c.finish().0, &[s, 9, 9, 9], false) }); failed();
    let mut c = Cx::native(); let w = f(&mut c); failed(); let nat = c.ok && w.iter().map(|k| k.v()).eq(want.iter().copied());
    let ok = p.map_or(false, |p| verify(&ci, &[1, d[0], d[1], d[2], d[3], 0, 0, 0], &p).0); assert_eq!(ok, nat); ok }
/// (h, expiry) vary; (lo, hi) = (2, 3)
fn rows(n: usize, w: &AuthWit, pol: &Dg, m: &Dg, h: u64, e: u64) -> bool { real(&|c| { let (x, v) = (c.digest(m), c.digest(&[2, 3, h, e])); let p = auth_rows(c, n, w, &x, &v[0], &v[1], &v[2], &v[3]); [&p[..], &x, &v].concat() }, &[&pol[..], m, &[2, 3, h, e]].concat()) }
fn inl(w: &AuthWit, pol: &Dg, m: &Dg, h: u64, e: u64) -> bool { rows(2, w, pol, m, h, e) }
fn nat(w: &AuthWit, pol: &Dg, m: &Dg, h: u64, e: u64) -> bool { auth_ok(w, pol, m, 2, 3, h, e) }
fn sg(s: &dyn Signer, m: &Dg) -> AuthWit { s.sign(&msg(m, 2, 3)) }
fn one(i: u64) -> Single { Single::new([i; 4], 0, TEST, SignMode::C) }
fn crt(w: &CertWit, pol: &Dg, k: &Dg, lo: u64, hi: u64) -> bool { real(&|c| { let (x, a, b) = (c.digest(k), c.word(lo), c.word(hi)); let p = cert_in(c, w, &x, &a, &b); [&p[..], &x, &[a, b]].concat() }, &[&pol[..], k, &[lo, hi]].concat()) }
fn pubp(k: &Dg, m: &Dg, s: &Sig) -> bool { real(&|c| { let (x, y) = (c.digest(k), c.digest(m)); authp_in(c, &x, &y, s); [&x[..], &y].concat() }, &[&k[..], m].concat()) }
fn only(name: &str, f: impl Fn() -> bool) { assert!(!f(), "{name} passes on the full system"); assert!(without(&[name], &f), "{name} attack fails with the check deleted"); failed(); }
fn both(n: &str, w: &AuthWit, pol: &Dg, m: &Dg, lo: u64, hi: u64) { only(&format!("auth.{n}"), || inl(w, pol, m, lo, hi)); only(&format!("auth.n.{n}"), || nat(w, pol, m, lo, hi)); }
fn bitsof(d: &Dg) -> Vec<u64> { (0..192).map(|i| d[i / 64] >> (i % 64) & 1).collect() }
#[test] fn honest_all_signers_one_circuit() { let mut pr = Pairs::new(vec![one(1), one(2), one(3)], Z); pr.quorum = (1, 2);
    let v: Vec<Box<dyn Signer>> = vec![Box::new(Single::new([1; 4], 0, TEST, SignMode::R)), Box::new(one(1)), Box::new(Single::once([2; 4])), Box::new(TwoOfThree::new(TEST, 5)), Box::new(pr), Box::new(Single::chain([1; 4], 0, TEST, SignMode::R))];
    assert!(v[0].pol() == v[1].pol() && v[0].sign(&M).sig == v[1].sign(&M).sig);
    for (i, s) in v.iter().enumerate() { let (w, p) = (sg(&**s, &M), s.pol()); assert!(nat(&w, &p, &M, 5, 9) && inl(&w, &p, &M, 5, 9) && !nat(&w, &p, &M2, 5, 9) && !inl(&w, &p, &M2, 5, 9) && !inl(&w, &M, &M, 5, 9));
        assert!(rows(1, &w, &p, &M, 5, 9) == (i < 4) && !rows(1, &w, &p, &M2, 5, 9)); let x = s.sign(&msg(&M, 2, 4)); assert!(!inl(&x, &p, &M, 5, 9) && !nat(&x, &p, &M, 5, 9)); }
    let vk = |w: &AuthWit| { let mut c = Cx::new(Mode::Setup, &Shape::parse(SH)); let (x, a) = (c.digest(&M), c.word(1)); auth_in(&mut c, w, &x, &a, &a, &a, &a); c.finish().1.unwrap().vk }; assert_eq!(vk(&AuthWit::default()), vk(&v[5].sign(&M))); }
#[test] fn policy_checks() { let s = one(1); let mut l = Leaf { from: 10, until: 20, ..Leaf::always(s.key.ak) }; let o = Leaf::always([7; 4]);
    let s = s.with_policy(Policy::new(vec![o, o, o, o, o, l], Z), 5); let (w, p) = (sg(&s, &M), s.pol()); assert!(inl(&w, &p, &M, 10, 19) && nat(&w, &p, &M, 10, 19));
    both("from", &w, &p, &M, 9, 19); both("until", &w, &p, &M, 10, 20); let x = s.sign(&msg(&M, 2, 3)); only("auth.n.pol", || nat(&x, &M, &M, 10, 19));
    let mid = pol_climb(l.hash(), &w.path[..2].to_vec()); let mut x = s.sign(&msg(&M, 2, 3)); x.path.pop(); only("auth.n.depth", || nat(&x, &mid, &M, 10, 19));
    // the same signature is also accepted under another policy with the same key: the effect commitment, not msg, names pol
    let q = Policy::new(vec![l], Z); let x = AuthWit::direct(&q, 0, w.sig.clone()); assert!(inl(&x, &q.root(), &M, 10, 19), "msg does not name pol; the effect commitment does");
    // a position "bit" that selects neither child
    let v = Policy::new(vec![o; 8], Z); let mut x = s.sign(&msg(&M, 2, 3)); x.path[2] = (kmul(12, kinv(60)), v.path(0)[2].1); only("auth.polbit", || inl(&x, &v.root(), &M, 10, 19));
    l.alg = 2; let s = s.with_policy(Policy::new(vec![l], Z), 0); both("alg", &sg(&s, &M), &s.pol(), &M, 10, 19); }
#[test] fn pair_and_chain() { let g = Pairs::new(vec![one(1), one(2)], Z); let p = g.pol(); let mut x = sg(&g, &M); x.sig[1] = x.sig[0].clone(); assert!(!inl(&x, &p, &M, 0, 0)); only("auth.one_same", || rows(1, &x, &p, &M, 0, 0));
    x.sub = x.leaf.aka; both("second", &x, &p, &M, 0, 0);
    let (c, d) = (Single::chain([5; 4], 0, TEST, SignMode::R), one(6)); let cert = |q: &Dg| c.key.assemble(&chain_msg(&d.key.ak, q, 30), c.dev.delegate(&c.key, &d.key.ak, q, 30).unwrap());
    let w = |q: &Policy| AuthWit { chain: 1, sub: d.key.ak, until2: 30, ..AuthWit::direct(q, 0, [cert(&q.root()), d.walk(&msg(&M, 2, 3))]) }; let x = w(&c.policy);
    assert!(inl(&x, &c.pol(), &M, 0, 29) && !inl(&AuthWit { until2: 99, ..x.clone() }, &c.pol(), &M, 0, 30)); both("until2", &x, &c.pol(), &M, 0, 30);
    let q = Policy::new(vec![Leaf::pair(c.key.ak, [9; 4])], Z); both("same", &w(&q), &q.root(), &M, 0, 0);
    // a direct key tricked into signing a certificate digest does not delegate
    let s = one(7); let x = AuthWit { chain: 1, sub: d.key.ak, ..AuthWit::direct(&s.policy, 0, [s.walk(&chain_msg(&d.key.ak, &s.pol(), !0)), d.walk(&msg(&M, 2, 3))]) }; both("type", &x, &s.pol(), &M, 0, 0);
    only("auth.dev.chain_type", || s.dev.delegate(&s.key, &d.key.ak, &Z, 1).is_some()); let y = c.sign(&msg(&M, 2, 3)); let sp = Policy::new(vec![Leaf::pair(s.key.ak, y.sub)], Z); let y = AuthWit::direct(&sp, 0, [s.walk(&msg(&M, 2, 3)), y.sig[1].clone()]); only("auth.sub_chain", || inl(&y, &sp.root(), &M, 0, 0));
    only("auth.dev.finite", || c.dev.delegate(&c.key, &d.key.ak, &Z, !0).is_some()); only("auth.dev.sub_set", || c.dev.delegate(&c.key, &y.sub, &Z, 1).is_some());
    let weak = [1, 1, 1, TY_DIRECT << 44]; only("auth.dev.sub_set", || c.dev.delegate(&c.key, &weak, &Z, 1).is_some());
    let wp = Policy::new(vec![Leaf::pair(s.key.ak, weak)], s.policy.vs); only("auth.dev.leaf_set", || s.dev.enrol(&wp, &[&s.key], &[wp.leaves[0].hash()]).is_some());
    only("auth.cert_pol", || { let mut y = w(&c.policy); y.sig[0] = cert(&M); inl(&y, &c.pol(), &M, 0, 0) }); }
#[test] fn walk_checks() { let s = one(1); let (w, p, ak) = (sg(&s, &M), s.pol(), s.key.ak); let (m1, m2) = (msg(&M, 2, 3), msg(&M2, 2, 3)); let with = |g: Sig| AuthWit { sig: [g.clone(), g], ..w.clone() };
    // a signature moved to another message
    let r2 = walk::walk::grind(&[5; 4], &ak, &m2).0; let mut x = with(Sig { r: r2, ..w.sig[0].clone() }); both("link", &x, &p, &M2, 0, 0);
    x.bits = Some(bitsof(&digest(&w.sig[0].r, &ak, &m1))); only("auth.digits", || inl(&x, &p, &M2, 0, 0));
    // a path of the forger's own making
    both("root", &with(unpack_sig(L, &ak, &m2, &[bytes(&r2), vec![0; 69 * L - 48]].concat()).unwrap()), &p, &M2, 0, 0);
    // a path opened for a digest that misses the grind mask
    let r = (0..).map(|i| [i, 0, 0, 0]).find(|r| !walk::walk::ground(&ak, &digest(r, &ak, &m2))).unwrap(); let mut g = blank_sig(L); g.r = r;
    walk::walk::Device::new(&[1; 4], 0, &TEST.direct).open(&digest(&r, &ak, &m2), |j, y| g.rows[j].x = y); both("grind", &with(s.key.assemble(&m2, g)), &p, &M2, 0, 0);
    let x = with(Sig { r: r2, rows: w.sig[0].rows[..1].to_vec() }); only("auth.n.len", || nat(&x, &p, &M2, 0, 0)); }
/// Shown on a 32-row walk, where the two unused digest bits can absorb the whole difference.
#[test] fn non_boolean_digits() { let k = walk::host::Wallet::new(&[1; 4], 0, &Params { l: 32, h: 0, w: 1, g: 0, ty: TY_DIRECT }, false); let s = k.sign(&M); let (d, d2) = (digest(&s.r, &k.ak, &M), digest(&s.r, &k.ak, &M2));
    let mut b = bitsof(&d); b[63] ^= kmul(d[0] ^ d2[0], kinv(1 << 63)); only("auth.bit", || real(&|c| { let (x, y) = (c.digest(&k.ak), c.digest(&M2)); let t = c.ck(TY_DIRECT); walk_in(c, 32, &t, &x, &y, &s, Some(&b)); [&x[..], &y].concat() }, &[k.ak, M2].concat())); }
#[test] fn gadget_matches_reference() { let s = one(1); let (w, mut r) = (s.walk(&M), Rng::new(3));
    for _ in 0..3000 { let (mut x, mut ak) = (w.clone(), s.key.ak); let (j, k, b) = (r.below(L as u64) as usize, r.below(20) as usize, 1 << r.below(64));
        if k < 3 { x.rows[j].x[k] ^= b } else if k < 11 { x.rows[j].b[k - 3] ^= b } else if k < 15 { ak[k - 11] ^= b } else if k < 19 { x.r[k - 15] ^= b }
        let mut c = Cx::native(); let (m, a, t) = (c.digest(&M), c.digest(&ak), c.ck(1)); walk_in(&mut c, L, &t, &a, &m, &x, None); let rf = x.check(L, TY_DIRECT, &ak, &M); assert!(c.ok == rf && rf == (k == 19) && rf == walk_ok(L, TY_DIRECT, &ak, &M, &x)); } failed(); }
#[test] fn exposed() { let mut e = Exposed::new([3; 4], 0, TEST, [4; 4], 50); let p = e.pol(); let (k, c) = e.cert(0); let s = e.sign(0, &M).unwrap();
    assert!(cert_ok(&c, &p, &k, 1, 49) && crt(&c, &p, &k, 1, 49) && authp_ok(&k, &M, &s) && pubp(&k, &M, &s) && !authp_ok(&k, &M2, &s) && !pubp(&k, &M2, &s) && inl(&sg(&e.inline, &M), &p, &M, 0, 99));
    let k1 = e.cert(1).0; assert!(!crt(&c, &p, &k1, 1, 49) && !cert_ok(&c, &p, &k1, 1, 49) && !pubp(&k1, &M, &s) && crt(&e.cert(80).1, &p, &e.cert(80).0, 1, 49));
    only("auth.cert_until", || crt(&c, &p, &k, 1, 50)); only("auth.n.cert_until", || cert_ok(&c, &p, &k, 1, 50)); let mut x = c.clone(); x.until = 99; assert!(!crt(&x, &p, &k, 1, 50));
    let b = pack_sig(&k, &M, &s); assert!(unpack_sig(LE, &k, &M, &b).unwrap() == s && b.len() == 4952);
    let q = Policy::new(vec![Leaf::pair(e.cert_key.ak, M)], Z); let x = CertWit { auth: AuthWit::direct(&q, 0, c.auth.sig.clone()), ..c.clone() }; only("auth.cert_same", || crt(&x, &q.root(), &k, 1, 2)); only("auth.n.cert_same", || cert_ok(&x, &q.root(), &k, 1, 2));
    // a direct key is not a certifying key
    let ks = vec![(k1, Z); 81]; let t = batch_tree(&ks); let x = CertWit { auth: e.inline.sign(&cert_msg(&t.root(), 50)), until: 50, salt: Z, path: t.path(0) }; only("auth.type", || crt(&x, &p, &k1, 1, 2));
    assert!(e.sign(0, &M).unwrap() == s && e.sign(0, &M2).is_none() && e.sign(2, &M2).is_none() && without(&["auth.dev.reuse"], || e.sign(0, &M2)).is_some() && without(&["auth.dev.skip"], || e.sign(80, &M2)).is_some()); }
#[test] fn device_rules() { let e = Exposed::new([3; 4], 0, TEST, [4; 4], 50); let (d, k) = (&e.inline.dev, &e.inline.key);
    only("auth.dev.list", || d.gen(0, &ONCE.direct, SignMode::R).is_some()); only("auth.dev.type", || d.sign(&e.cert_key, &M).is_some()); only("auth.dev.issue_type", || d.issue(k, Z, 1).is_some());
    let mut f = k.clone(); f.ak[0] ^= 1; assert!(d.sign(&f, &M).is_none()); let mut f = k.clone(); f.p = ONCE.direct; assert!(d.sign(&f, &M).is_none());
    let (own, h, vs) = ([k, &e.cert_key], Leaf::always([9, 9, 9, k.ak[3]]), e.inline.policy.vs); let t = d.enrol(&e.inline.policy, &own, &[]).unwrap(); assert!(d.enrolled(&e.pol(), &vs, &t));
    let mut p = e.inline.policy.clone(); p.leaves.push(h); only("auth.dev.leaves", || d.enrol(&p, &own, &[]).is_some()); assert!(d.enrol(&p, &own, &[h.hash()]).is_some());
    only("auth.dev.tau", || d.enrolled(&p.root(), &vs, &t)); assert!(!d.enrolled(&e.pol(), &M, &t));
    let mut p = e.inline.policy.clone(); p.vs = M; only("auth.dev.vs", || d.enrol(&p, &own, &[]).is_some()); assert!(d.enrol(&p, &own, &[M]).is_some()); }
#[test] fn two_of_three() { let g = TwoOfThree::new(TEST, 5); let p = g.pol(); let m = msg(&M, 2, 3);
    for a in 0..3 { for b in 0..3 { if a != b { assert!(nat(&g.session(a, b, &m, &m, true).unwrap(), &p, &M, 0, 0) && !nat(&g.session(a, b, &m, &m, false).unwrap(), &p, &M, 0, 0) && g.session(a, b, &M, &M2, false).is_none()); } } }
    for i in [0, 1, 2, 50, 94] { assert!(TwoOfThree::ceremony(TEST, 5, |_, n, j, l| if (n, j) == (1, i) { l[0][0] ^= 1 }).is_none()); }
    g.g.lock().unwrap().gamma[0][1][3].0[0] ^= 1; assert!(g.session(0, 1, &M, &M, true).is_none() && g.session(0, 2, &M, &M, true).is_some()); failed(); }
