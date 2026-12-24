use ladder::{forge::*, hash::*, profile::*, *};
fn toys() -> Vec<Params> { vec![Params::new(&[3, 2], vec![1; 5], 2, 2, 6, 2), Params::new(&[2, 3], vec![2, 2, 2], 1, 2, 6, 2), Params::new(&[1, 4], vec![1, 2, 4, 1], 1, 3, 6, 1), Params::new(&[3, 1], vec![2, 2, 1], 1, 2, 6, 1)] }
/// Full-size ladders and bottom, short trees.
fn full() -> Vec<Params> { [Params::uncoded(), Params::coded()].into_iter().map(|(f, g)| Params::new(&[3, 2, 2], f, g, 3, 89, 8)).collect() }
fn setup(p: &Params, s: u64) -> (Key, Rng, Dg, Sig, View, u128) { let mut r = Rng::new(s); let k = Key::new(&r.dg(), p); let m = r.dg(); let g = k.sign(&m);
    let mut v = View::default(); v.add(p, &k.ak, &m, &g); let i = index(p, &digest(&g.r, &k.ak, &m)); (k, r, m, g, v, i) }
#[test] fn hash_is_keyed_blake3() { let mut r = Rng::new(1); let (k, m, t) = (r.dg(), cat(&r.dg(), &r.dg()), (1u64 << 58) - 5); let by = |w: &[u64]| w.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    let mut x = blake3::Hasher::new_keyed(&by(&k).try_into().unwrap()).update(&by(&m)).finalize_xof(); x.set_position(t * 64); let mut o = [0; 64]; x.fill(&mut o); assert_eq!(by(&xof(t, &k, &m)), o); }
#[test] fn code_is_lagrange_and_mds() { let mut r = Rng::new(2); for b in [1usize, 2, 4] { let l: Vec<Label> = (0..4 * b).map(|_| { let d = r.dg(); [d[0], d[1]] }).collect(); let c = Code::new(&l);
    for p in 0..b { assert_eq!(c.at(16 + p), blk(&l[4 * p..])); }
    for s in 0u32..1 << 16 { if s.count_ones() as usize != b { continue; } let a: Vec<u64> = (0..16).filter(|i| s >> i & 1 == 1).collect();
        for p in 0..b { let mut o = [0; 8]; for &i in &a { let (mut n, mut d) = (1, 1); for &j in &a { if j != i { n = kmul(n, (16 + p as u64) ^ j); d = kmul(d, i ^ j); } }
            let (f, v) = (kmul(n, kinv(d)), c.at(i as usize)); for w in 0..8 { o[w] ^= kmul(v[w], f); } } assert_eq!(o, blk(&l[4 * p..])); } } } }
#[test] fn profiles_reach_128() { for p in full() { assert!(p.link_sec() >= 128. && (link_after(&p, 1) + p.link_sec()).abs() < 1e-6); } }
#[test] fn correct_deterministic_rowcount() { for p in toys().into_iter().chain(full()) { let (k, mut r, m, g, ..) = setup(&p, 3); let (ok, n) = count(|| verify(&p, &k.ak, &m, &g)); assert!(ok); assert_eq!(n as usize, p.rows());
    let clone = Key::new(&Rng::new(3).dg(), &p); assert_eq!(clone.sign(&m), g);
    for _ in 0..30 { let m2 = r.dg(); assert!(verify(&p, &k.ak, &m2, &k.sign(&m2)) && !verify(&p, &k.ak, &m2, &g)); } } }
#[test] fn every_word_matters() { for p in toys().into_iter().chain(full()) { let (k, _, m, g, ..) = setup(&p, 4); let bad = |f: &dyn Fn(&mut Sig)| { let mut s = g.clone(); f(&mut s); assert!(!verify(&p, &k.ak, &m, &s)); };
    for w in 0..4 { bad(&|s| s.r[w] ^= 1); let mut a = k.ak; a[w] ^= 1; assert!(!verify(&p, &a, &m, &g)); }
    for j in 0..=p.lp { for w in 0..3 { bad(&|s| s.bot[j].0[w] ^= 1); } for w in 0..8 { bad(&|s| s.bot[j].1[w] ^= 1); } }
    for q in 0..p.d() { bad(&|s| s.segs[q].x0[0] ^= 1); for j in 0..p.sel(q) { bad(&|s| s.segs[q].sel[j].0[0] ^= 1); for w in 0..8 { bad(&|s| s.segs[q].sel[j].1[w] ^= 1); } }
        for j in 0..p.t() { for i in 0..p.b(j + 1) { for w in 0..3 { bad(&|s| s.segs[q].xs[j][i][w] ^= 128); } } for i in 0..p.wd(j + 1) { bad(&|s| s.segs[q].labs[j][i][i % 2] ^= 1); }
            if p.b(j + 1) > 1 { bad(&|s| s.segs[q].xs[j].swap(0, 1)); } } }
    bad(&|s| s.segs.swap(0, 1)); bad(&|s| { s.bot.pop(); }); } }
#[test] fn token_checked() { let p = &full()[1]; let (k, mut r, m, ..) = setup(p, 5); let o = Opt::default(); let mut a = k.ak; a[0] ^= 1;
    assert!(k.dev.run(&a, &k.tau, &m, o).is_none() && k.dev.run(&k.ak, &r.dg(), &m, o).is_none()); }
#[test] fn wrong_cache_fails() { for p in full() { let (mut k, _, m, ..) = setup(&p, 6); for l in k.cache.iter_mut() { l[0] ^= 1; } assert!(!verify(&p, &k.ak, &m, &k.sign(&m))); } }
/// Each check, removed, admits a forgery on a new message that the full verifier rejects.
#[test] fn mutation_every_check() { let mut n = 0; for p in toys() { let (k, mut r, _, g, v, idx) = setup(&p, 7); let m = r.dg(); let ak = &k.ak;
    let mut chk = |s: &Sig, sk| { assert!(verify_mut(&p, ak, &m, s, sk) && !verify(&p, ak, &m, s), "{sk:?}"); n += 1; };
    for j in 1..=p.lp { chk(&loop { if let Some(s) = v.try_bot(&p, ak, &m, &grind0(&p, &r.dg(), ak, &m), j) { break s; } }, Skip::Row(p.d(), j, 0)); }
    chk(&loop { let x = r.dg(); if digest(&x, ak, &m)[0] & 1 == 1 { if let Some(s) = v.try_bot(&p, ak, &m, &x, 99) { break s; } } }, Skip::G0);
    for q in 0..p.d() { let at = idx >> p.below(q + 1);
        for j in (if q == 0 { 0 } else { 1 })..=p.sel(q) { let mut s = own(&p, ak, &m, q + 1, at, &mut r); for a in 0..q { s.segs[a] = g.segs[a].clone(); } for a in 0..j { s.segs[q].sel[a] = g.segs[q].sel[a]; } chk(&s, Skip::Row(q, j, 0)); }
        let mut sk = vec![Skip::G]; for j in 1..=p.t() { for i in 0..p.b(j) { sk.push(Skip::Row(q, p.sel(q) + j, i)); } }
        for s in sk { chk(&v.graft(&p, ak, &m, q, at, &mut r, 1 << 24, |y| v.cover(&p, q, at, y, s)).unwrap().0, s); } } } println!("mutations {n}"); }
#[test] fn distinctness_full_size() { for p in &full()[1..] { let (k, mut r, _, _, v, idx) = setup(p, 8); let m = r.dg(); for q in 0..p.d() { let at = idx >> p.below(q + 1);
    let (s, t) = v.graft(p, &k.ak, &m, q, at, &mut r, 1 << 20, |y| v.repeat(p, k.ak[2], q, at, y)).unwrap(); println!("repeat forged in {t} trials");
    assert!(verify_mut(p, &k.ak, &m, &s, Skip::Distinct) && !verify(p, &k.ak, &m, &s)); } } }
#[test] fn shorter_verifier_full_size() { let p = &full()[0]; let (k, mut r, _, _, v, _) = setup(p, 9); let mut sh = p.clone(); sh.lp = 4; let m = r.dg();
    let s = loop { if let Some(s) = v.try_bot(&sh, &k.ak, &m, &grind0(p, &r.dg(), &k.ak, &m), 99) { break s; } }; assert!(verify_mut(&sh, &k.ak, &m, &s, Skip::Param) && !verify(&sh, &k.ak, &m, &s)); }
#[test] fn host_chosen_r_full_size() { let mut p = full()[1].clone(); p.g0 = 2; let (k, mut r, ..) = setup(&p, 10); let (ak, m) = (&k.ak, r.dg()); let rt = grind0(&p, &r.dg(), ak, &m); let dt = digest(&rt, ak, &m); let mut v = View::default(); let mut n = 0;
    for j in (1..=p.lp).rev() { if v.bot.values().any(|t| t.1.contains_key(&(j, win(&p, &dt, j)))) { continue; } let mi = r.dg();
        let x = loop { let x = grind0(&p, &r.dg(), ak, &mi); let d = digest(&x, ak, &mi); if index(&p, &d) == index(&p, &dt) && win(&p, &d, j) == win(&p, &dt, j) { break x; } };
        v.add(&p, ak, &mi, &k.finish(&mi, &k.dev.run_r(&x, ak, &mi, Opt::default()), None)); n += 1; }
    assert!(verify(&p, ak, &m, &v.try_bot(&p, ak, &m, &rt, 999).unwrap())); println!("host-chosen R: {n} signatures"); }
/// In our one-pass signer, host-supplied counters or faults make one ladder open further patterns; enough of them allow a forgery at full size.
#[test] fn counters_and_faults_full_size() { for p in full() { for mode in 0..2 { for q in [1, p.d()] { let (k, mut r, m, _, mut v, idx) = setup(&p, 11); let at = idx >> p.below(q);
    for i in 1..12 { let o = if mode == 0 { Opt { nth: Some((q, i)), ..Default::default() } } else { Opt { fault: Some((q, i as u64)), ..Default::default() } };
        v.add(&p, &k.ak, &m, &k.sign_opt(&m, o)); }
    let m2 = r.dg(); let (s, t) = v.graft(&p, &k.ak, &m2, q - 1, at, &mut r, 1 << 24, |y| v.cover(&p, q - 1, at, y, Skip::None)).unwrap(); assert!(verify(&p, &k.ak, &m2, &s)); println!("12 uses: {t} trials"); } } } }
#[test] fn keys_name_the_set() { let a = full()[0].clone(); let mut b = a.clone(); b.lp = 90; let sk = Rng::new(12).dg(); assert_ne!(Key::new(&sk, &a).ak[..3], Key::new(&sk, &b).ak[..3]); }
/// 20-bit labels: without the index in the address one query attacks all instances seen.
#[test] fn index_in_address_stops_multi_target() { let mut hits = [0; 2]; for ni in 0..2 { let mut p = Params::new(&[8], vec![1; 5], 0, 2, 6, 0); p.n = 20; p.noidx = ni == 1; let (k, mut r, ..) = setup(&p, 14);
    let mut t = std::collections::HashMap::new(); for (i, l) in k.cache.iter().enumerate() { t.insert(*l, i as u128); }
    let b = cat(&r.dg(), &r.dg()); for c in 0..1 << 20 { if let Some(&at) = t.get(&lab(&p, &node(&p, k.ak[2], 0, 4, 0, 77, &[c, 1, 0], &b))) { hits[ni] += (t.get(&lab(&p, &node(&p, k.ak[2], 0, 4, 0, at, &[c, 1, 0], &b))) == Some(&at)) as u32; } } }
    println!("usable second preimages in 2^20 queries: {hits:?}"); assert!(hits[0] < 10 && hits[1] > 150); }
#[test] fn addresses_are_injective() { let p = &toys()[0]; let mut s = std::collections::HashSet::new(); for k in 0..3 { for l in 0..3 { for e in 0..3 { for i in [0u128, 1, 1 << 55, 1 << 56, 1 << 86] { for pid in 0..2 { assert!(s.insert(node(p, pid, k, l, e, i, &[0; 3], &[0; 8]))); } } } } } }
