use auth::*; use base::*; use prover::{circuit::*, field::*, prove::prove_dbg, verify::verify};
const M: Dg = [1, 2, 3, 4]; const M2: Dg = [1, 2, 3, 5]; const SH: &str = "11,50,1,1,8,0,512,6,11,60,15,4,10,38,14";
/// Real proof of gadget f (which returns words to publish); true iff it verifies against the expected statement.
fn real(f: &dyn Fn(&mut Cx) -> Vec<Kv>, want: &[u64]) -> bool { let sh = Shape::parse(SH); let g = |c: &mut Cx| { let w = f(c); let d = chain_in(c, D_STMT, &w); for i in 0..4 { c.public(1 + i, &d[i]); } };
    let mut c = Cx::new(Mode::Setup, &sh); g(&mut c); let ci = c.finish().1.unwrap(); let d = chain(D_STMT, want);
    let p = (0..9).find_map(|s| { let mut c = Cx::new(Mode::Witness, &sh); g(&mut c); prove_dbg(&ci, &ci.vk, c.finish().0, &[s, 9, 9, 9], false, &mut Default::default()) }); failed();
    let mut c = Cx::native(); let w = f(&mut c); failed(); let nat = c.ok && w.iter().map(|k| k.v()).eq(want.iter().copied());
    let ok = p.map_or(false, |p| verify(&ci, &[1, d[0], d[1], d[2], d[3], 0, 0, 0], &p).0); assert_eq!(ok, nat); ok }
/// the geometry that the key names; in inl and nat, (h, expiry) vary and (lo, hi) = (2, 3)
fn geo(w: &AuthWit) -> &'static Geo { for g in [&hypertree::CTINY, &hypertree::MAIN] { if w.leaf.aka[3] >> 32 == g.word(0, 0) >> 32 { return g; } } [&hypertree::TINY, &hypertree::FULL, &hypertree::TINY, &hypertree::WIDE][(w.leaf.aka[3] >> 8 & 3) as usize] }
fn inl(w: &AuthWit, pol: &Dg, m: &Dg, h: u64, e: u64) -> bool { real(&|c| { let (x, v) = (c.digest(m), c.digest(&[2, 3, h, e])); let p = auth_in(c, geo(w), false, w, &x, &v[0], &v[1], &v[2], &v[3]); [&p[..], &x, &v].concat() }, &[&pol[..], m, &[2, 3, h, e]].concat()) }
fn nat(w: &AuthWit, pol: &Dg, m: &Dg, h: u64, e: u64) -> bool { auth_ok(geo(w), w, pol, m, 2, 3, h, e) }
fn sg(s: &dyn Signer, m: &Dg) -> AuthWit { s.sign(&msg(m, 2, 3)) }
fn one(i: u64) -> Single { Single::new([i; 4], 0, TEST) }
fn only(name: &str, f: impl Fn() -> bool) { assert!(!f(), "{name} passes on the full system"); assert!(without(&[name], &f), "{name} attack fails with the check deleted"); failed(); }
fn both(n: &str, w: &AuthWit, pol: &Dg, m: &Dg, lo: u64, hi: u64) { only(&format!("auth.{n}"), || inl(w, pol, m, lo, hi)); only(&format!("auth.n.{n}"), || nat(w, pol, m, lo, hi)); }
fn bitsof(d: &Dg) -> Vec<u64> { (0..192).map(|i| d[i / 64] >> (i % 64) & 1).collect() }
#[test] fn honest_all_signers_one_circuit() { let mut pr = Pairs::new(vec![one(1), one(2), one(3)], Z); pr.quorum = (1, 2);
    let mut v: Vec<Box<dyn Signer>> = vec![Box::new(pr)]; for g in [&hypertree::TINY, &hypertree::FULL, &hypertree::WIDE, &hypertree::MAIN] { for set in 0..g.sets.len() { v.push(Box::new(Single::new([1; 4], 0, Fw { g, set, twice: set == 0 }))); } }
    for s in &v { let (w, p) = (sg(&**s, &M), s.pol()); assert!(nat(&w, &p, &M, 5, 9) && inl(&w, &p, &M, 5, 9) && !nat(&w, &p, &M2, 5, 9) && !inl(&w, &p, &M2, 5, 9) && !inl(&w, &M, &M, 5, 9));
        let x = s.sign(&msg(&M, 2, 4)); assert!(!inl(&x, &p, &M, 5, 9) && !nat(&x, &p, &M, 5, 9)); }
    let vk = |w: &AuthWit| { let mut c = Cx::new(Mode::Setup, &Shape::parse(SH)); let (x, a) = (c.digest(&M), c.word(1)); auth_in(&mut c, &hypertree::FULL, false, w, &x, &a, &a, &a, &a); c.finish().1.unwrap().vk }; assert_eq!(vk(&AuthWit::default()), vk(&v[5].sign(&M))); }
#[test] fn policy_checks() { let s = one(1); let mut l = Leaf { from: 10, until: 20, ..Leaf::always(s.key.ak) }; let o = Leaf::always([7; 4]);
    let s = s.with_policy(Policy::new(vec![o, o, o, o, o, l], Z), 5); let (w, p) = (sg(&s, &M), s.pol()); assert!(inl(&w, &p, &M, 10, 19) && nat(&w, &p, &M, 10, 19));
    both("from", &w, &p, &M, 9, 19); both("until", &w, &p, &M, 10, 20); let x = s.sign(&msg(&M, 2, 3)); only("auth.n.pol", || nat(&x, &M, &M, 10, 19));
    let mid = pol_climb(l.hash(), &w.path[..2].to_vec()); let mut x = s.sign(&msg(&M, 2, 3)); x.path.pop(); only("auth.n.depth", || nat(&x, &mid, &M, 10, 19));
    // the same signature is also accepted under another policy with the same key: the effect commitment, not msg, names pol
    let q = Policy::new(vec![l], Z); let x = AuthWit::direct(&q, 0, w.sig.clone()); assert!(inl(&x, &q.root(), &M, 10, 19), "msg does not name pol; the effect commitment does");
    // a position "bit" that selects neither child
    let v = Policy::new(vec![o; 8], Z); let mut x = s.sign(&msg(&M, 2, 3)); x.path[2] = (kmul(12, kinv(60)), v.path(0)[2].1); only("auth.polbit", || inl(&x, &v.root(), &M, 10, 19));
    l.alg = 2; let s = s.with_policy(Policy::new(vec![l], Z), 0); both("alg", &sg(&s, &M), &s.pol(), &M, 10, 19); }
#[test] fn pair_and_chain() { let g = Pairs::new(vec![one(1), one(2)], Z); let p = g.pol(); let mut x = sg(&g, &M); x.sig[1] = x.sig[0].clone(); assert!(!inl(&x, &p, &M, 0, 0));
    only("auth.one_same", || real(&|c| { let (m, v) = (c.digest(&M), c.digest(&[2, 3, 0, 0])); auth_in(c, &hypertree::CTINY, true, &x, &m, &v[0], &v[1], &v[2], &v[3]).to_vec() }, &p));
    x.sub = x.leaf.aka; both("second", &x, &p, &M, 0, 0);
    let (c, d) = (Single::chain([5; 4], 0, TEST), one(6)); let cert = |q: &Dg| c.key.assemble(&chain_msg(&d.key.ak, q, 30), c.dev.delegate(&c.key, &d.key.ak, q, 30).unwrap());
    let w = |q: &Policy| AuthWit { chain: 1, sub: d.key.ak, until2: 30, ..AuthWit::direct(q, 0, [cert(&q.root()), d.walk(&msg(&M, 2, 3))]) }; let x = w(&c.policy);
    assert!(inl(&x, &c.pol(), &M, 0, 29) && !inl(&AuthWit { until2: 99, ..x.clone() }, &c.pol(), &M, 0, 30)); both("until2", &x, &c.pol(), &M, 0, 30);
    let q = Policy::new(vec![Leaf::pair(c.key.ak, [9; 4])], Z); both("same", &w(&q), &q.root(), &M, 0, 0);
    // a direct key tricked into signing a certificate digest does not delegate
    let s = one(7); let x = AuthWit { chain: 1, sub: d.key.ak, ..AuthWit::direct(&s.policy, 0, [s.walk(&chain_msg(&d.key.ak, &s.pol(), !0)), d.walk(&msg(&M, 2, 3))]) }; only("ht.type", || inl(&x, &s.pol(), &M, 0, 0)); only("ht.n.type", || nat(&x, &s.pol(), &M, 0, 0));
    only("auth.dev.chain_type", || s.dev.delegate(&s.key, &d.key.ak, &Z, 1).is_some());
    only("auth.dev.finite", || c.dev.delegate(&c.key, &d.key.ak, &Z, !0).is_some()); only("auth.dev.sub_set", || c.dev.delegate(&c.key, &c.key.ak, &Z, 1).is_some());
    let weak = [1, 1, 1, TY_DIRECT << 44]; only("auth.dev.sub_set", || c.dev.delegate(&c.key, &weak, &Z, 1).is_some());
    let wp = Policy::new(vec![Leaf::pair(s.key.ak, weak)], s.policy.vs); only("auth.dev.leaf_set", || s.dev.enrol(&wp, &[&s.key], &[wp.leaves[0].hash()]).is_some());
    only("auth.cert_pol", || { let mut y = w(&c.policy); y.sig[0] = cert(&M); inl(&y, &c.pol(), &M, 0, 0) }); }
/// first counter for forged rows that the circuit code accepts with the check deleted
fn forge(n: &str, f: &dyn Fn(u64) -> AuthWit) -> AuthWit { (0..1 << 22).map(f).find(|w| without(&[n], || { failed(); let mut c = Cx::native(); let (x, v) = (c.digest(&M2), c.digest(&[2, 3, 0, 0])); auth_in(&mut c, geo(w), false, w, &x, &v[0], &v[1], &v[2], &v[3]); c.ok })).expect(n) }
static PLAIN: Fw = Fw { g: &hypertree::TINY, set: 0, twice: false };
#[test] fn tree_checks() { let one = |i: u64| Single::new([i; 4], 0, PLAIN); let (s, g) = (one(1), &hypertree::TINY); let (w, p, ak) = (sg(&s, &M), s.pol(), s.key.ak); let (m1, m2) = (msg(&M, 2, 3), msg(&M2, 2, 3)); let (o, im) = (&w.sig[0], g.imask(0)); let (d1, ys) = (digest(&o.r, &ak, &m1), g.open(TY_DIRECT, &ak, &m1, o).unwrap());
    let with = |i: u64, from: usize, h: Hint| { let mut x = Sig { r: [i, 7, 7, 7], ..o.clone() }; for r in &mut x.rows[from..] { r.x[0] = i; } AuthWit { sig: [x.clone(), x], hint: h, ..w.clone() } }; let bits = |d: Dg| bitsof(&[d[0] & im, d[1], d[2], 0]);
    let go = |n: &str, f: &dyn Fn(u64) -> AuthWit| { let x = forge(n, f); only(n, || inl(&x, &p, &M2, 0, 0)); assert!(!nat(&x, &p, &M2, 0, 0)); }; let (n, d2) = (g.rows(), |i| digest(&[i, 7, 7, 7], &ak, &m2));
    // forgeries on a message never signed
    go("ht.link", &|i| with(i, n, Hint::default())); go("ht.root", &|i| with(i, 0, Hint { fill: Some(0), ..Default::default() }));
    go("ht.digits", &|i| with(i, n, Hint { bits: Some(bits(d1)), ..Default::default() }));
    for k in [1, 2] { go("ht.inner", &|i| with(i, g.start(k), Hint { inner: Some((k, ys[k])), fill: Some(g.start(k)), ..Default::default() })); }
    // a digit that selects no child cuts the walk; the other bits of the word absorb it
    let u = kmul(4, kinv(12)); go("ht.bit", &|i| { let d = d2(i); let mut b = bits([d[0], d[1] ^ u, d[2], 0]); (b[64], b[65]) = (u, 0); with(i, g.start(2) + 1, Hint { bits: Some(b), fill: Some(g.start(2) + 1), ..Default::default() }) });
    // acceptance only: no grinding, a wrong address, an unlisted set, a chosen instance
    for n in ["ht.grind", "ht.grind.inner", "ht.index"] { let (x, q) = (2..).map(|i| without(&[n], || { let s = one(i); (sg(&s, &M), s.pol()) })).find(|y| !nat(&y.0, &y.1, &M, 0, 0)).unwrap(); only(n, || inl(&x, &q, &M, 0, 0)); }
    for (n, low, set, bi) in [("ht.set.one", 3, None, false), ("ht.set.bit", 2, Some([2, 0]), false), ("ht.index.bits", 0, None, true)] { let a0 = [0, 0, 5, g.word(TY_DIRECT, low)];
        let mk = |i: u64| { let d = digest(&[i, 7, 7, 7], &a0, &m2); with(i, 0, Hint { set, fill: Some(0), bits: bi.then(|| bits([!d[0], d[1], d[2], 0])), ..Default::default() }) };
        let f = |c: &mut Cx, x: &AuthWit| { let (a, m, t) = (c.digest(&a0), c.digest(&m2), c.ck(1)); g.verify_in(c, &t, &a, &m, &x.sig[0], &x.hint); a.to_vec() };
        let x = (0..1 << 16).map(mk).find(|x| without(&[n, "ht.root"], || { let mut c = Cx::native(); f(&mut c, x); c.ok })).expect(n); assert!(without(&[n, "ht.root"], || real(&|c| f(c, &x), &a0)) && !without(&["ht.root"], || real(&|c| f(c, &x), &a0)), "{n}"); } failed(); }
#[test] fn gadget_matches_reference() { for g in [&hypertree::TINY, &hypertree::FULL, &hypertree::WIDE] { for set in 0..g.sets.len() { let s = Single::new([4; 4], 1, Fw { g, set, twice: false }); let (w, mut r) = (s.walk(&M), Rng::new(3));
    for _ in 0..1500 { let (mut x, mut ak) = (w.clone(), s.key.ak); let (j, k, b) = (r.below(g.rows() as u64) as usize, r.below(20) as usize, 1 << r.below(64));
        if k < 3 { x.rows[j].x[k] ^= b } else if k < 11 { x.rows[j].b[k - 3] ^= b } else if k < 15 { ak[k - 11] ^= b } else if k < 19 { x.r[k - 15] ^= b }
        let mut c = Cx::native(); let (m, a, t) = (c.digest(&M), c.digest(&ak), c.ck(1)); g.verify_in(&mut c, &t, &a, &m, &x, &Hint::default()); assert!(c.ok == (k == 19) && c.ok == g.verify(TY_DIRECT, &ak, &M, &x)); failed(); } } } }
/// In our signer, one glitch below a layer makes its one-time key open a second path (the fault of Castelnovi, Martinelli and Prest, ePrint 2018/102), unless the device computes twice.
#[test] fn faults() { let s = Single::new([1; 4], 0, Fw { g: &hypertree::WIDE, ..WALLET }); let (d, k, g) = (&s.dev, &s.key, &hypertree::WIDE); let a = d.sign(k, &M).unwrap();
    for n in [5, 3_000, 9_000] { only("auth.dev.twice", || { hypertree::glitch(n); d.sign(k, &M).is_some_and(|b| (0..g.start(12)).filter(|&j| a.rows[j].x != b.rows[j].x).count() > 30) }); }
    for n in (1..200_000).step_by(4999) { hypertree::glitch(n); assert!(d.sign(k, &M).map_or(true, |b| a == b)); hypertree::glitch(0); }
    only("auth.dev.twice", || { hypertree::glitch(999); d.gen(0, TY_DIRECT).is_some_and(|x| x.ak != k.ak) });
    let ak = |i, t, set| Device::new([1; 4], Fw { set, ..PLAIN }).gen(i, t).unwrap().ak[2]; let v = [ak(0, 1, 0), ak(64, 1, 0), ak(128, 1, 0), ak(0, 2, 0), ak(0, 3, 0), ak(0, 1, 1), k.ak[2]]; assert!((0..7).all(|i| !v[..i].contains(&v[i]))); }
/// Firmware with another bottom layer must not reuse the one-time keys above it.
#[test] fn geometries() { static OTHER: Geo = Geo { cl: &[], id: 2, s: &[4, 3], lo: 20, g: 2, lb: 41, g0: 2, tb: 3, sets: &[(&[2, 1], 2), (&[3, 2], 2), (&[4, 3], 3)] }; only("ht.params", || Single::new([1; 4], 0, PLAIN).key.ak == Single::new([1; 4], 0, Fw { g: &OTHER, ..TEST }).key.ak); }
#[test] fn device_rules() { let e = one(3); let (d, k) = (&e.dev, &e.key); let c = d.gen(0, TY_CHAIN).unwrap();
    only("auth.dev.index", || d.gen(999, TY_DIRECT).is_some()); only("auth.dev.type", || d.sign(&c, &M).is_some()); only("auth.dev.ident_type", || d.ident(k, &M).is_some());
    let mut f = k.clone(); f.ak[0] ^= 1; only("auth.dev.token", || d.sign(&f, &M).is_some()); let mut f = k.clone(); f.cache.clear(); assert!(d.sign(&f, &M) == d.sign(k, &M));
    let (own, h, vs) = ([k], Leaf::always([9, 9, 9, k.ak[3]]), e.policy.vs); let t = d.enrol(&e.policy, &own, &[]).unwrap(); assert!(d.enrolled(&e.pol(), &vs, &t));
    let mut p = e.policy.clone(); p.leaves.push(h); only("auth.dev.leaves", || d.enrol(&p, &own, &[]).is_some()); assert!(d.enrol(&p, &own, &[h.hash()]).is_some());
    only("auth.dev.tau", || d.enrolled(&p.root(), &vs, &t)); assert!(!d.enrolled(&e.pol(), &M, &t));
    let mut p = e.policy.clone(); p.uw = M; only("auth.dev.uw", || d.enrol(&p, &own, &[]).is_some());
    let mut p = e.policy.clone(); p.vs = M; only("auth.dev.vs", || d.enrol(&p, &own, &[]).is_some()); assert!(d.enrol(&p, &own, &[M]).is_some()); }
/// A glitch in either pass releases only rows of the true signature.
#[test] fn chunks() { let s = Single::new([1; 4], 0, Fw { g: &hypertree::WIDE, ..WALLET }); let (d, k) = (&s.dev, &s.key); let a = d.sign(k, &M).unwrap(); let mut r = Rng::new(2); for i in 0..40 { let n = 1 + r.below(90_000); if i & 1 == 0 { hypertree::glitch(n); } let t = d.pre(k, &M).unwrap(); if i & 1 == 1 { hypertree::glitch(n); }
    let mut it = a.rows.rchunks(16); let o = d.post(k, &M, &t, &mut |c| assert!(Some(c) == it.next())); assert!(o.map_or(true, |o| o == a)); hypertree::glitch(0); } }
#[test] fn recompute() { let s = Single::new([1; 4], 0, Fw { twice: true, ..TEST }); only("auth.dev.msg2", || { let n = std::cell::Cell::new(0); s.dev.sign_with(&s.key, &|| { n.set(n.get() + 1); if n.get() == 1 { M2 } else { M } }).is_some() });
    let mut g = s.dev.sign(&s.key, &M).unwrap(); assert!(!TEST.g.verify(TY_DIRECT, &s.key.ak, &M2, &s.key.assemble(&M2, g.clone()))); g.rows.truncate(3); assert!(!TEST.g.verify(TY_DIRECT, &s.key.ak, &M, &s.key.assemble(&M, g))); }
