//! For each check of Scheme::verify that a changed row does not reach, a signature that breaks that check alone; and each part of the gate's context.
use super::*;
/// Signs with the key's secrets, taking the first digest that dig accepts and the first output for level k that out accepts.
fn forge(g: &Guarded, key: &(Dg, Dg, Vec<Label>), m: &Dg, dig: impl Fn(&Dg) -> bool, out: impl Fn(usize, &Dg) -> bool) -> Sig { let (sc, s, ak) = (&g.sc, &g.sc.s, &key.0);
    let b = Builder { sc, k: Keys::new(&g.seed, &Z, s, &fingerprint(sc, g.v).0), left: 0, counters: vec![] }; let p = b.k.pid;
    let mut o = Gate::new(Z, Request { path: Z, ak: Z, tau: Z, m: Z, stop: None }); (o.second, o.force) = (true, true);
    let (r, d) = (0..).map(|c| ([c, 0, 0, 0], digest(&[c, 0, 0, 0], ak, m))).find(|x| dig(&x.1)).unwrap(); o.item(bytes(&r, 32));
    let idx = s.index(&d); let at = |k: usize| idx >> s.below(k + 1); let ks = b.k.keys(idx); let lk = |k: usize| b.k.split(&ks[k], k, at(k)).0; let mut es = vec![vec![]; s.d() + 1];
    for k in (1..=s.d()).rev() { let pre = idx >> s.below(k);
        let (x, top) = if k == s.d() { b.bottom(&ks[k], idx, &d, &mut o) } else { b.tree(k, &ks[k], pre, Some((at(k), lk(k), &es[k])), &mut o) };
        let (c, y) = (0..).map(|c| (c, head(s, &p, k, pre, &([c, 0, 0], x)))).find(|x| out(k - 1, &x.1)).unwrap(); o.item([top, bytes(&[c], 4)].concat()); es[k - 1] = sc.pos(k - 1, at(k - 1), &y); }
    b.ladder(0, lk(0), at(0), Some((&es[0], &mut o))); o.end(); let mut sg = sc.expand(ak, m, &o.out, &key.2);
    for k in 0..s.d() { for i in 0..es[k].len() { sg.segs[k].lad[i] = sg.segs[k].lad[es[k].iter().position(|q| *q == es[k][i]).unwrap()]; } } sg }
#[test] fn one_check_at_a_time() { let (m, mut n) = ([5; 4], 0);
    for share in [false, true] { let c = Scheme { s: Set::coded(&[2, 3, 2], 2, 20, 4), share }; let s = &c.s; let g = Guarded::new([3; 4], &c, 1 << 15); let k = g.keygen(&Z, Z);
        let dig = |d: &Dg| bits(d, 0, s.g0) == 0; let sg = forge(&g, &k, &m, dig, |l, y| c.valid(l, y)); assert!(c.verify(&k.0, &m, &sg));
        let mut bad = vec![forge(&g, &k, &m, |d| !dig(d), |l, y| c.valid(l, y))];
        for at in 0..s.d() { let zero = |y: &Dg| bits(y, 0, s.g) == 0; let extra = |y: &Dg| c.shared(at) == 0 || bits(y, s.g, 1) == 0;
            // a zero bit set; a digit repeated in the last layer; the further zero bit of a shared root set
            bad.push(forge(&g, &k, &m, dig, |l, y| if l == at { !zero(y) && extra(y) && s.shape(&s.pos(y)) } else { c.valid(l, y) }));
            bad.push(forge(&g, &k, &m, dig, |l, y| if l == at { let e = s.pos(y); zero(y) && extra(y) && s.shape(&e[..s.v]) && !s.shape(&e) } else { c.valid(l, y) }));
            if c.shared(at) == 1 { bad.push(forge(&g, &k, &m, dig, |l, y| if l == at { s.valid(y) && !extra(y) } else { c.valid(l, y) })); }
            for sel in [false, true] { let mut a = sg.clone(); let x = &mut a.segs[at]; if sel { &mut x.sel } else { &mut x.lad }.push(([0; 3], C)); bad.push(a); } }
        let mut a = sg.clone(); a.bot.push(([0; 3], C)); bad.push(a); let mut a = sg.clone(); a.segs.pop(); bad.push(a);
        for a in &bad { assert!(!c.verify(&k.0, &m, a)); } n += bad.len();
        // a key of another role, and a key of the other form where no level can share
        let mut role = c.clone(); role.s.ty = 2; let flat = |share| Scheme { s: Set::coded(&[2, 2, 2], 2, 20, 4), share };
        for (x, y) in [(role, c.clone()), (flat(share), flat(!share))] { let g = Guarded::new([3; 4], &x, 1 << 15); let k = g.keygen(&Z, Z);
            let a = forge(&g, &k, &m, dig, |l, y| x.valid(l, y)); assert!(x.verify(&k.0, &m, &a) && !y.verify(&k.0, &m, &a)); n += 1; } }
    println!("refused {n}"); }
/// Two passes with equal chunks and one unequal part of the context: the chunk is held back.
#[test] fn context() { let q = Request { path: [1; 4], ak: [2; 4], tau: [3; 4], m: [4; 4], stop: Some(1) }; let (par, p) = ([5; 4], [6; 2]);
    let out = |a: Request, b: Dg, c: Pid| { let mut o = Gate::new(Z, q); o.begin(&a, &b, &c); o.item(vec![7; 16]); o.end(); o.second = true; o.begin(&q, &par, &p); o.item(vec![7; 16]); o.end(); o.out.len() };
    assert_eq!(out(q, par, p), 16);
    for a in [Request { path: Z, ..q }, Request { ak: Z, ..q }, Request { tau: Z, ..q }, Request { m: Z, ..q }, Request { stop: Some(0), ..q }, Request { stop: None, ..q }] { assert_eq!(out(a, par, p), 0); }
    assert_eq!(out(q, Z, p) + out(q, par, [0, 6]) + out(q, par, [6, 0]), 0);
    // a flip, in pass 1, of a bit that nothing reads: in the digest, and in the output of the bottom head
    let c = Scheme { s: Set::coded(&[2, 3, 2], 2, 20, 4), share: false }; let new = || Builder { sc: &c, k: Keys::new(&Z, &Z, &c.s, &Z), left: !0, counters: vec![] };
    let run = |f: Option<u64>| { let (mut o, mut b) = (Gate::new(Z, q), new()); o.begin(&q, &par, &p); arm(f.map(|i| (i, 200))); b.sign(&q.ak, &q.m, 0, &mut o); arm(None);
        o.second = true; o.begin(&q, &par, &p); new().sign(&q.ak, &q.m, 0, &mut o); (o.out, b.counters[0]) };
    let (all, head) = run(None); let r = Rd(&all).get(32); let (d, tries, b) = (digest(&r, &q.ak, &q.m), r[3] & 0xffffffff, new()); let idx = c.s.index(&d);
    let mut o = Gate::new(Z, q); o.item(bytes(&r, 32)); let key = b.k.keys(idx)[c.s.d()]; let walk = count(|| b.bottom(&key, idx, &d, &mut o)).1;
    let at = 3 + tries + c.s.d() as u64 + walk + head; assert!(run(Some(1 + tries)).0.is_empty() && run(Some(at)).0.len() < all.len() && run(Some(at - 1)).0 == all && head > 0); }
