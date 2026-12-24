use walk::{firmware::*, hash::*, host::*, policy::*, walk::*};
const fn pp(l: usize, h: usize, w: usize, g: usize, ty: u64) -> Params { Params { l, h, w, g, ty } }
const P: Params = pp(24, 1, 2, 2, TY_DIRECT); const M: Dg = [1, 1, 2, 3]; const SK: [Dg; 1] = [[11; 4]];
const C: Cfg = Cfg { l: 24, le: 20, pol: 2, batch: 2 }; const L: [Params; 3] = [P, pp(24, 1, 2, 0, TY_CHAIN), pp(24, 1, 2, 0, TY_BATCH)];
fn fw() -> Fw<'static> { Fw { sk: SK[0], list: &L, sub: pp(24, 0, 2, 0, TY_DIRECT), nsub: 16 } }
#[test] fn downgrade() { let p = pp(96, 0, 1, 0, TY_DIRECT); let k = Wallet::new(&SK[0], 0, &p, true); let mut s = Seen::default(); for i in 0..10 { let (m, x) = ([i; 4], k.sign(&[i; 4])); s.add(&p, &digest(&x.r, &k.ak, &m), &x.rows); }
    assert!((0..1 << 20).find_map(|i| s.forge(&k.cache, &k.ak, &[i, 0, 0, 0], &M)).unwrap().check(96, TY_DIRECT, &k.ak, &M));
    let f = Fw { list: &LIST, ..fw() }; for p in [p, pp(96, 2, 4, 12, TY_DIRECT), pp(96, 0, 4, 12, TY_DIRECT), pp(95, 4, 4, 12, TY_DIRECT)] { assert!(f.gen(0, &p, false).is_none()); } }
#[test] fn address_display() { let f = fw(); let pol = [5; 4]; let t = f.enrol_pol(&pol); let a = f.show(3, &pol, &t).unwrap(); let n = nk(&f.nk_root(), 3);
    assert!(f.show(3, &[8; 4], &t).is_none() && f.show(3, &pol, &[9; 4]).is_none());
    assert_eq!(a, pk(&n, &pol, &UW0)); }
fn one(k: &Desc) -> (Leaf, Tree) { let l = Leaf { key: *k, from: 0, until: !0, and: Z }; (l, Tree::new(1, 2, vec![l.hash()], &Z)) }
#[test] fn chain_index_is_the_devices() { let f = fw(); let ch = f.gen(0, &L[1], false).unwrap(); let (l, t) = one(&ch.ak); let mut seen = std::collections::HashSet::new();
    for i in 0..40 { let (s, mode, ix) = f.chain_sign(&ch, &[i; 4]); seen.insert(ix); let a = Auth { leaf: l, path: t.path(0), sig: s, mode }; assert_eq!(count(|| verify_hidden(&C, &t.root(), &Z, &[i; 4], 9, &a)), (true, 54)); assert!(!verify_hidden(&C, &t.root(), &Z, &M, 9, &a)); }
    assert!(seen.len() > 8 && f.gen(0, &f.sub, false).is_none()); }
#[test] fn salted_leaves() { let f = fw(); let ba = f.gen(0, &L[2], false).unwrap(); let (b, ks, t, s) = f.issue(&C, &ba, [4; 4], &pp(20, 0, 2, 0, TY_EXPOSED), 70); let raw = Tree::new(2, 2, ks.clone(), &Z);
    let links = |p: &Path| ks.iter().any(|k| p[0].1.contains(k) || p[0].1.contains(&salted(&b.salt(4), k))) || p[1].1.contains(&raw.path(4)[1].1[0]); assert!(links(&raw.path(4)) && !links(&t.path(4)));
    let (l, pt) = one(&ba.ak); let v = |salt| verify_hidden(&C, &pt.root(), &ks[4], &M, 9, &Auth { leaf: l, path: pt.path(0), sig: s.clone(), mode: Mode::Batch { until: 70, salt, path: t.path(4) } }); assert!(v(b.salt(4)) && !v(b.salt(5))); }
