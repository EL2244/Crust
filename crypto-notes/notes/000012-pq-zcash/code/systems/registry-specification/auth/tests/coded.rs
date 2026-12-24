use auth::{coded::*, hypertree::*, *}; use base::*; use prover::{circuit::*, field::*, prove::prove_dbg, verify::verify}; use ladder::signer as rf;
const M: Dg = [1, 2, 3, 4]; const M2: Dg = [1, 2, 3, 5];
fn go(c: &mut Cx, g: &Geo, ty: u64, ak: &Dg, m: &Dg, s: &Sig, h: &Hint) { let (a, x, t) = (c.digest(ak), c.digest(m), c.ck(ty)); g.verify_in(c, &t, &a, &x, s, h); let d = c.hw(11 << 54, &[a, x].concat()); for i in 0..4 { c.public(1 + i, &d[i]); } }
fn nat(g: &Geo, ty: u64, ak: &Dg, m: &Dg, s: &Sig, h: &Hint) -> bool { let mut c = Cx::native(); go(&mut c, g, ty, ak, m, s, h); failed(); c.ok }
/// forced proof, real verifier
fn real(g: &Geo, ty: u64, ak: &Dg, m: &Dg, s: &Sig, h: &Hint) -> bool { let sh = Shape::parse("10,51,1,1,8,0,256,6,10,57,10,4,10,32,10"); let mut c = Cx::new(Mode::Setup, &sh); go(&mut c, g, ty, &Z, &Z, &blank_sig(0), &Hint::default()); let ci = c.finish().1.unwrap(); let d = hw(11 << 54, &[*ak, *m].concat());
    let p = (0..9).find_map(|i| { let mut c = Cx::new(Mode::Witness, &sh); go(&mut c, g, ty, ak, m, s, h); prove_dbg(&ci, &ci.vk, c.finish().0, &[i, 9, 9, 9], false, &mut Default::default()) }); failed();
    let ok = p.is_some_and(|p| verify(&ci, &[1, d[0], d[1], d[2], d[3], 0, 0, 0], &p).0); assert_eq!(ok, nat(g, ty, ak, m, s, h)); ok }
#[test] fn matches_reference() { let s = rf::Set::coded(&[10, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], 4, 75, 8); assert_eq!(s, MAIN.reference(1)); let k = rf::Key::new(2, &s); let m = M; let g = k.sign(&m);
    assert!(real(&MAIN, 1, &k.ak, &m, &flat(&g), &Hint::default()) && !real(&MAIN, 2, &k.ak, &m, &flat(&g), &Hint::default())); let mut c = Cx::native(); go(&mut c, &MAIN, 1, &k.ak, &m, &flat(&g), &Hint::default()); println!("{:?}", c.n); assert_eq!(c.n.hash, 641); }
#[test] fn flips() { for g in [&CTINY, &MAIN] { let s = Single::new([4; 4], 1, Fw { g, set: 0, twice: true }); let h = Hint::default(); for i in 0..40 { let w = s.walk(&[i; 4]); assert!(g.verify(1, &s.key.ak, &[i; 4], &w) && nat(g, 1, &s.key.ak, &[i; 4], &w, &h) && !nat(g, 1, &s.key.ak, &M, &w, &h)); }
    let (w, mut r) = (s.walk(&M), Rng::new(3)); for j in (0..g.rows()).cycle().take(3000) { let (mut x, mut ak) = (w.clone(), s.key.ak); let (k, b) = (r.below(19) as usize, 1 << r.below(64));
        if k < 3 { x.rows[j].x[k] ^= b } else if k < 11 { x.rows[j].b[k - 3] ^= b } else if k < 15 { ak[k - 11] ^= b } else { x.r[k - 15] ^= b } assert!(!nat(g, 1, &ak, &M, &x, &h) && !g.verify(1, &ak, &M, &x)); } } }
#[test] fn attacks() { let g = &CTINY; let (k, s) = (Single::new([1; 4], 0, TEST), g.reference(1)); let (ak, o, h0, d) = (k.key.ak, k.walk(&M), Hint::default(), s.d()); let d1 = digest(&o.r, &ak, &M); let ix = s.index(&d1);
    let only = |n: &[&str], m: &Dg, x: &Sig, h: &Hint| { assert!(!g.verify(1, &ak, m, x) || h.cheat.is_some()); assert!(!without(&n[1..], || real(g, 1, &ak, m, x, h)), "{n:?} accepted"); assert!(without(n, || real(g, 1, &ak, m, x, h)), "{n:?} no attack"); };
    let bits = |d: &Dg| (0..256).map(|i| d[i / 64] >> (i % 64) & 1).collect::<Vec<u64>>(); let head = |x: &Sig, l: usize| rf::head(&s, &rf::pid(&ak), l, ix >> s.below(l), &(x.rows[g.start(l)].x, x.rows[g.start(l)].b));
    let same = |f: &dyn Fn(&Sig) -> bool| (1..).map(|i| foreign(&s, &ak, &M2, i)).find(|x| s.index(&digest(&x.r, &ak, &M2)) == ix && f(x)).unwrap(); let top = |mut x: Sig, n: usize| { x.rows[..n].copy_from_slice(&o.rows[..n]); x };
    // forgeries on a message never signed
    only(&["ht.root"], &M2, &foreign(&s, &ak, &M2, 1), &h0); only(&["ht.link"], &M2, &top(foreign(&s, &ak, &M2, 1), 1), &h0); only(&["cl.digest"], &M2, &o, &Hint { bits: Some(bits(&d1)), ..h0.clone() });
    for l in 1..=d { only(&["ht.inner"], &M2, &top(same(&|_| true), g.start(l)), &Hint { y: Some((l - 1, head(&o, l))), ..h0.clone() }); }
    only(&["cl.label"], &M2, &top(same(&|x| s.pos(&head(x, 1))[1] == s.pos(&head(&o, 1))[1]), s.sel(0) + 2), &h0);
    let x = same(&|x| { let e = digest(&x.r, &ak, &M2); (s.digit(&e, 1), s.digit(&e, 2)) == (3, 0) }); let mut b = bits(&digest(&x.r, &ak, &M2)); let (p, u) = (g.g0 + 4, kinv(3)); (b[p], b[p + 1], b[p + 2]) = (u, 0, u);
    only(&["cl.bit"], &M2, &top(x, g.start(d) + 1), &Hint { bits: Some(b), fill: Some(g.start(d) + 1), ..h0.clone() });
    // a row with a wrong secret
    let last = g.start(1) - 1; let mut x = o.clone(); x.rows[last].x[0] ^= 1; for (n, c) in [("cl.lambda", 1), ("cl.mu", 2)] { only(&[n], &M, &x, &Hint { cheat: Some((last, c)), ..h0.clone() }); }
    let e = s.pos(&head(&o, 1)); let i = (s.v - 3..=s.v).find(|&i| e[i] & 2 > 0).unwrap() + s.sel(0); let mut x = o.clone(); x.rows[i].x[0] ^= 1; only(&["cl.half"], &M, &x, &Hint { cheat: Some((i, 3)), ..h0.clone() });
    // acceptance only; wrong coefficients are shown with the checks that read them deleted
    only(&["cl.cube", "cl.lambda"], &M, &o, &Hint { cheat: Some((last - 3, 4)), ..h0.clone() }); for (n, c) in [("cl.lambda2", 5), ("cl.mu2", 6)] { only(&[n, "cl.label"], &M, &o, &Hint { cheat: Some((s.sel(0) + 4, c)), ..h0.clone() }); }
    let mut x = o.clone(); x.rows[0].x[2] ^= 1 << 20; only(&["ht.index", "ht.root"], &M, &x, &h0); let mut x = o.clone(); x.r = (0..).map(|i| [i, 0, 0, 0]).find(|r| { let e = digest(r, &ak, &M2); s.index(&e) == ix && e[0] & 3 > 0 }).unwrap(); only(&["ht.grind", "ht.link"], &M2, &x, &h0);
    for (n, want) in [("ht.grind.inner", (false, true)), ("cl.distinct", (true, false))] { let mut x = o.clone(); loop { x.rows[g.start(1)].x[0] += 1; let y = head(&x, 1); let e = s.pos(&y); if (y[0] & 3 == 0, s.shape(&e)) == want && s.shape(&e[..s.v - 2]) { break; } } only(&[n, "ht.link", "cl.label"], &M, &x, &h0); }
    let mut x = o.clone(); loop { x.rows[g.start(1)].x[0] += 1; let y = head(&x, 1); let e = s.pos(&y); if y[0] & 3 == 0 && !s.shape(&e[..s.v - 3]) { break; } } assert!(!without(&["ht.link", "cl.label", "cl.distinct"], || real(g, 1, &ak, &M, &x, &h0))); }
#[test] fn faults() { let s = Single::new([1; 4], 0, WALLET); let (d, k) = (&s.dev, &s.key); let a = d.sign(k, &M).unwrap(); let mut bad = 0;
    for n in (1..100_000).step_by(2499) { glitch(n); assert!(d.sign(k, &M).map_or(true, |b| a == b)); bad += without(&["auth.dev.twice"], || { glitch(n); d.sign(k, &M).is_some_and(|b| a != b) }) as u32; } assert!(bad > 30);
    glitch(999); assert!(d.gen(0, 1).map_or(true, |x| !d.owns(&x))); let ak = |i, t| Device::new([1; 4], TEST).gen(i, t).unwrap().ak[2]; let v = [ak(0, 1), ak(64, 1), ak(128, 1), ak(1, 1), ak(0, 2), ak(0, 3), k.ak[2]]; assert!((0..7).all(|i| !v[..i].contains(&v[i]))); }
