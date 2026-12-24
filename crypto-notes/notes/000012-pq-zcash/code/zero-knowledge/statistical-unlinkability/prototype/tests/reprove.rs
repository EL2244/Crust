use reproof::{circuit::*, hash::*, prove::*, recursion::*, reprove::*}; use std::collections::HashSet;
pub mod common; use common::*;
#[test] fn hops_merges_absorb_one_shape() { let s = sys(TWO_SLOT, Par::real()); let (a, b) = (app(1), app(2)); let mut o = prove_base(&s, 1, &a).unwrap(); assert_eq!(o.x, leaf(&a)); let x = o.x;
    for _ in 0..6 { let n = rerand(&s, 1, &o).unwrap(); assert!(check(&s, &n)); assert_eq!((n.x, n.id, n.acc.len()), (x, 1, o.acc.len())); assert_ne!(n.acc, o.acc); o = n; }
    let p = rerand(&s, 1, &prove_base(&s, 1, &b).unwrap()).unwrap(); let m = merge(&s, 1, &o, &p).unwrap(); assert!(check(&s, &m)); assert_eq!(m.x, h3(T_MERGE, &o.x, &p.x, &[0; 4]));
    let m2 = merge(&s, 1, &m, &rerand(&s, 1, &m).unwrap()).unwrap(); assert!(check(&s, &m2));
    let (r, pa, pb) = tree(&s, 1, m2.x, o.x); for (c, p) in [(&m2, pa), (&o, pb)] { let u = absorb(&s, 1, c, p).unwrap(); assert!(check(&s, &u)); assert_eq!(u.x, r); assert!(check(&s, &rerand(&s, 1, &u).unwrap())); } }
#[test] fn hops_merges_two_shapes() { let s = sys(TYPES, Par::real()); let mut o = prove_base(&s, 2, &app(1)).unwrap(); let p = prove_base(&s, 2, &app(2)).unwrap();
    for _ in 0..3 { for _ in 0..2 { o = rerand(&s, 2, &o).unwrap(); assert!(check(&s, &o)); }
        let m = merge(&s, 1, &o, &p).unwrap(); assert!(check(&s, &m)); assert!(rerand(&s, 2, &m).is_none()); let c = rerand(&s, 3, &m).unwrap(); assert!(check(&s, &c)); o = rerand(&s, 2, &c).unwrap(); assert!(check(&s, &o)); assert_eq!((o.id, o.x), (2, m.x)); }
    let mut w = o.clone(); w.id = 3; assert!(!check(&s, &w)); assert!(rerand(&s, 2, &w).is_none()); assert!(!check(&s, &forced(&s, 2, &[&w], false, None))); }
fn forced(s: &Sys, id: usize, ch: &[&Obj], cheat: bool, fake: Option<&Circuit>) -> Obj { step_hook(s, id, ch, &App::default(), &fresh(), &mut Hook { force: true, fake, pd: Pads { cheat, ..Default::default() }, ..Default::default() }, false).unwrap() }
fn parts(s: &Sys, o: &Obj) -> (bool, bool) { check_parts(s, o, &mut Cx::native()) }
#[test] fn tampered_and_malformed() { let s = sys(TWO_SLOT, Par::real()); let o = rerand(&s, 1, &prove_base(&s, 1, &app(1)).unwrap()).unwrap(); let n = o.proof.len();
    for i in (0..n).step_by(7) { let mut w = o.clone(); w.proof[i] ^= 1 << (i % 64); assert!(!parts(&s, &w).0, "{i}"); if i % 350 == 0 { assert!(rerand(&s, 1, &w).is_none());
        for ch in [false, true] { assert!(!check(&s, &forced(&s, 1, &[&w], ch, None))); assert!(!check(&s, &forced(&s, 1, &[&o, &w], ch, None))); } } }
    let mut bad = vec![]; let mut m = |f: &dyn Fn(&mut Obj)| { let mut w = o.clone(); f(&mut w); bad.push(w); };
    m(&|w| w.x[2] ^= 1); m(&|w| w.acc[0] ^= 1); m(&|w| *w.acc.last_mut().unwrap() ^= 1); m(&|w| w.acc = s.dummy.clone()); m(&|w| w.proof.clear()); m(&|w| w.proof.truncate(n - 1));
    m(&|w| w.proof.push(0)); m(&|w| w.acc.truncate(9)); m(&|w| w.acc.extend([0; 3])); m(&|w| w.id = 0); m(&|w| w.id = 2); m(&|w| w.id = 99);
    for (i, w) in bad.iter().enumerate() { assert!(!check(&s, w)); assert!(rerand(&s, 1, w).is_none()); assert!(merge(&s, 1, &o, w).is_none()); if i < 6 { assert!(!check(&s, &forced(&s, 1, &[w], true, None)), "{i}"); } }
    assert!(absorb(&s, 1, &o, vec![]).is_none()); assert!(step(&s, 1, &[&o, &o, &o], &App::default(), &[1; 4]).is_none()); }
#[test] fn wrong_key_and_false_deferred_claim() { let s = sys(TWO_SLOT, Par::real()); let t = sys(TWO_SLOT, planted()); let o = simulate(&t, 1, TAU, [7; 4]).unwrap(); assert!(check(&t, &o));
    assert!(!check(&s, &o)); assert!(rerand(&s, 1, &o).is_none()); assert!(!check(&s, &forced(&s, 1, &[&o], true, None))); assert!(!check(&s, &forced(&s, 1, &[&o], true, t.r.c[1].as_ref())));
    // a proof for the other circuit under this system's key: only the deferred matrix claim is false
    let mut t = t; t.r.key = s.r.key; let sh = &s.ty[1].as_ref().unwrap().sh; let mut c = Cx::native(); let k = hdr(&s, &Obj { acc: s.dummy.clone(), ..o.clone() }); let mut hd = header(k.len()); hd.fresh(&mut c, &k);
    let g = |c: &mut Cx| for i in 0..7 { let w = c.word(if i < 4 { hd.st[i].v() } else { (i == 4) as u64 }); c.public(1 + i, &w); };
    let mut c = Cx::new(Mode::Setup, sh); g(&mut c); let (w, fake) = c.finish(); let fake = fake.unwrap();
    let f = Obj { proof: prove(&fake, &s.r.key, w, &[5; 4], false).unwrap(), x: [7; 4], acc: s.dummy.clone(), id: 1 }; assert_eq!(parts(&s, &f), (false, true)); assert!(rerand(&s, 1, &f).is_none());
    let mut o = forced(&s, 1, &[&f], true, Some(&fake)); let good = prove_base(&s, 1, &app(1)).unwrap();
    let co = prg(&[3; 4], 3, ncoins(&s)); let hook = |co: &[u64], cheat| Hook { coins: co.to_vec(), force: true, pd: Pads { cheat, ..Default::default() }, ..Default::default() }; let no = App::default();
    { // pads chosen after the challenges: correct the last round, keep C by moving k0
        let mut h = hook(&co, false); step_hook(&s, 1, &[&o], &no, &[1; 4], &mut h, false); assert!(!h.pd.gap.is_zero()); let (n, mut c2) = (co.len() - 25, co.clone()); for i in 0..3 { c2[n - 6 + i] ^= h.pd.gap.0[i]; }
        let mut h2 = hook(&c2, false); step_hook(&s, 1, &[&o], &no, &[1; 4], &mut h2, false); let dd: Vec<u64> = (0..4).map(|i| h.d[i] ^ h2.d[i]).collect();
        let mut h3 = hook(&[&c2[..], &dd].concat(), false); h3.pd.replay = h.pd.sent.clone(); let u = step_hook(&s, 1, &[&o], &no, &[1; 4], &mut h3, false).unwrap(); assert_eq!(parts(&s, &u), (false, true)); // or open C wrongly
        for i in 0..4 { c2[n + 12 + i] ^= dd[i]; }
        let mut h2 = hook(&c2, false); h2.pd.replay = h.pd.sent.clone(); let u = step_hook(&s, 1, &[&o], &no, &[1; 4], &mut h2, false).unwrap(); assert_eq!(h.c, h2.c); assert!(!check(&s, &u)); }
    let mut s2 = sys(TWO_SLOT, Par::real()); s2.r.key[0] ^= 1; let mut c = Cx::new(Mode::Witness, sh); let mut u = build(&mut c, &s2, true, 1, &[], &no, &mut hook(&co, false)); // a child that carries another key inside
    u.proof = prove(s.r.c[1].as_ref().unwrap(), &s.r.key, c.finish().0, &[1; 4], false).unwrap(); assert!(!check(&s, &u)); let mut h = hook(&co, false); h.hkey = 1; assert!(!check(&s, &step_hook(&s, 1, &[&u], &no, &[1; 4], &mut h, false).unwrap()));
    let mut h = hook(&co, false); h.off0 = true; assert!(!check(&s, &step_hook(&s, 1, &[&f, &good], &no, &[1; 4], &mut h, false).unwrap())); // merge with slot 0 switched off
    for i in 0..4 { assert_eq!(parts(&s, &o), (true, false)); assert!(rerand(&s, 1, &o).is_none()); assert!(!parts(&s, &forced(&s, 1, &[&o], false, None)).0);
        o = if i % 2 == 0 { forced(&s, 1, &[&o], true, None) } else { forced(&s, 1, &[&good, &o], true, None) }; } }
#[test] fn simulator_needs_a_second_preimage() { let t = sys(TWO_SLOT, planted()); let o = simulate(&t, 1, TAU, [9; 4]).unwrap(); assert!(check(&t, &o)); assert_eq!(o.x, [9; 4]);
    assert!(check(&t, &merge(&t, 1, &o, &rerand(&t, 1, &o).unwrap()).unwrap())); assert!(simulate(&t, 1, [4; 12], [9; 4]).is_none());
    for ch in [&[&o][..], &[&o, &o]] { let u = step(&t, 1, ch, &App { sim: Some((TAU, [8; 4])), ..Default::default() }, &[1; 4]).unwrap(); assert!(check(&t, &u)); assert_eq!(u.x, [8; 4]); } // the branch with slots in use
    assert!(!check(&t, &step_hook(&t, 1, &[], &App { sim: Some((TAU, [9; 4])), ..Default::default() }, &[1; 4], &mut Hook { force: true, off0: true, ..Default::default() }, false).unwrap())); // free x with the bit off
    let s = sys(TWO_SLOT, Par::real()); for tau in [s.par.y0, TAU] { assert!(simulate(&s, 1, tau, [9; 4]).is_none());
        let o = step_hook(&s, 1, &[], &App { sim: Some((tau, [9; 4])), ..Default::default() }, &[1; 4], &mut Hook { force: true, ..Default::default() }, false).unwrap(); assert!(!check(&s, &o)); } }
/// Every word of the object and every hash input or output (so every challenge) of its Check.
fn seen(s: &Sys, o: &Obj) -> HashSet<u64> { let mut c = Cx::native(); c.log = Some(vec![]); check_parts(s, o, &mut c); c.log.unwrap().into_iter().chain(o.proof.iter().chain(&o.acc).chain(&o.x).cloned()).filter(|&w| w >> 32 != 0 && !s.r.key.contains(&w)).collect() }
#[test] fn nothing_of_the_child_in_the_output() { for cfg in [TWO_SLOT, ONE_SLOT] { let s = sys(cfg, Par::real()); let o = prove_base(&s, 1, &app(1)).unwrap(); let a = seen(&s, &o); assert!(a.len() > 2000);
    let r = rerand(&s, 1, &o).unwrap(); let i = &seen(&s, &r) & &a; assert!(i.len() <= 12 && i.is_subset(&seen(&s, &prove_base(&s, 1, &app(1)).unwrap()))); // functions of (key, x)
    let u = absorb(&s, 1, &o, tree(&s, 1, o.x, [1; 4]).1).unwrap(); assert!(seen(&s, &u).is_disjoint(&a));
    let by = |o: &Obj| -> HashSet<Vec<u8>> { o.proof.iter().chain(&o.acc).flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>().windows(6).filter(|w| w.iter().filter(|&&b| b == 0).count() < 2).map(|w| w.to_vec()).collect() }; assert!(by(&o).is_disjoint(&by(&r))); } }
/// Control: without pads and coset commitment the maker recomputes the output claim from its own object.
#[test] fn unpadded_accumulation_links() { for hide in [false, true] { let s = sys(TWO_SLOT, Par { hide, ..Par::real() }); let o = prove_base(&s, 1, &app(1)).unwrap(); assert_eq!(rerand(&s, 1, &o).unwrap().acc == rerand(&s, 1, &o).unwrap().acc, !hide); } }
/// The circuit, like Check, pins the empty tree slot (structural check: the word occurs in a constraint).
#[test] fn empty_tree_slot_is_constrained() { let s = sys(TWO_SLOT, Par::real()); let sh = &s.ty[1].as_ref().unwrap().sh; let ci = s.r.c[1].as_ref().unwrap(); let o = prove_base(&s, 1, &app(1)).unwrap();
    let mk = || { let mut c = Cx::new(Mode::Witness, sh); let r = build(&mut c, &s, true, 1, &[&o], &App::default(), &mut Hook { coins: prg(&[3; 4], 3, ncoins(&s)), ..Default::default() }); (r, c.finish().0) };
    let (_, w) = mk(); let st = sh.stride(); use reproof::block::{J_LF, J_M, J_T, CTL}; let mut n = 0;
    for b in (sh.zb() + 1..w.used).filter(|b| w.w[b * st + J_LF] >> (CTL + 1) != 0 && w.w[b * st + J_T] >> 54 == T_NODE && w.w[b * st + J_T] >> 40 & 3 == 2).step_by(2).take(3) { let (mut r, mut w) = mk(); assert_eq!(w.w[b * st + J_M + 4], 0);
        let hit = ci.rep.iter().any(|m| m.ent.iter().any(|e| e.0 as usize == (b & !1) * 256 + J_M + 4)); assert!(hit); w.w[b * st + J_M + 4] = 1; r.proof = prove_dbg(ci, &s.r.key, w, &[1; 4], false, &mut Dbg::default()).unwrap(); assert!(!check(&s, &r)); n += 1; } assert_eq!(n, 3); }
/// A child that is consistent except for the proof of work.
#[test] fn ungrinded_child() { let s = sys(ONE_SLOT, Par::real()); let o = step_hook(&s, 1, &[], &app(1), &[1; 4], &mut Hook { dbg: Dbg { lazy: true, ..Default::default() }, ..Default::default() }, false).unwrap();
    assert_eq!(parts(&s, &o), (false, true)); assert!(rerand(&s, 1, &o).is_none()); assert!(!check(&s, &forced(&s, 1, &[&o], false, None))); }
/// With true coins the seed plays no part, and sampled pool words of each class change the root.
#[test] fn true_coin_mode() { let s = sys(TWO_SLOT, Par::real()); let o = step_true(&s, 1, &[], &app(1)).unwrap(); let r = step_true(&s, 1, &[&o], &App::default()).unwrap(); assert!(check(&s, &r)); assert!((&seen(&s, &r) & &seen(&s, &o)).len() <= 12);
    let h = true_coins(&s, 1); let n = h.dbg.pool.len(); let go = |sd: u64, i: usize| { let mut p = h.dbg.pool.clone(); if i < n { p[i] ^= 1; } step_hook(&s, 1, &[&o], &App::default(), &[sd; 4], &mut Hook { coins: h.coins.clone(), dbg: Dbg { pool: p, ..Default::default() }, ..Default::default() }, false).unwrap() };
    let a = go(1, n); assert_eq!(a, go(2, n)); for i in [0, 8, 9 * 16384 - 1, 9 * 16384, 9 * 16384 + 4, 9 * 16384 + 68, 9 * 16384 + 69, n - 1] { assert_ne!(a.proof[4..8], go(1, i).proof[4..8], "{i}"); } }
#[test] fn p1_chain() { let s = sys(&["1:2:1:0:20:12,51,1,1,9,0,480,6,12,56,19,5,12,28,18"], Par::real()); assert!(s.ty[1].as_ref().unwrap().sh.bits() >= 128.); let mut o = prove_base(&s, 1, &app(1)).unwrap();
    for i in 0..9 { o = match i % 3 { 0 => rerand(&s, 1, &o), 1 => merge(&s, 1, &o, &rerand(&s, 1, &o).unwrap()), _ => absorb(&s, 1, &o, tree(&s, 1, o.x, [1; 4]).1) }.unwrap(); assert!(check(&s, &o)); } }
/// Application leaves (k = 0) enter through the hidden type bits; seeds are bound to the inputs.
#[test] fn leaves_and_seed_reuse() { let w = &TYPES[1][10..]; let c = [TYPES[0].replace("1:2:2:1", "1:2:4:2"), format!("4:1:4:2:4:{w}"), format!("5:1:1:0:0:{w}"), format!("6:0:0:0:800:{w}"), format!("7:0:0:0:9:{w}")];
    let s = sys(&c.iter().map(|x| &x[..]).collect::<Vec<_>>(), planted()); assert!(!production(&s)); let mut v = vec![];
    for id in [6, 7] { let (r, p, _) = tree(&s, id, leaf(&app(1)), [0; 4]); let l = prove_base(&s, id, &App { path: Some(p), ..app(1) }).unwrap(); let o = rerand(&s, 4, &l).unwrap(); assert!(check(&s, &o) && o.x == r);
        let mut b = l.clone(); b.id ^= 1; assert!(rerand(&s, 4, &b).is_none()); v.push(l); }
    let m = step_true(&s, 1, &[&v[0], &v[1]], &App::default()).unwrap(); assert!(check(&s, &rerand(&s, 4, &rerand(&s, 5, &m).unwrap()).unwrap())); assert!(simulate(&s, 1, TAU, [1; 4]).is_none());
    assert_ne!(step(&s, 4, &[], &app(1), &[1; 4]).unwrap().acc, step(&s, 4, &[], &app(2), &[1; 4]).unwrap().acc); }
