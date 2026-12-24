//! Hidden selector and gate: tests of a family of circuits on the leaf prover.
use prover::{circuit::*, field::*, hash::*, pcs::*, prove::*, verify::*};
fn sh(zk: bool, k0: usize) -> Shape { Shape { nb: 7, rows: 200 >> (8 - k0), lanes: 2, zk, ns: if zk && k0 == 6 { 7 } else { 0 }, bin: (k0 + zk as usize) % 3, nfin: [29, 15][k0 - 5], dom: zk as u64, lv: vec![Level { k: k0, d: 7, t: 20, g: 4 }, Level { k: 2, d: 6, t: 11, g: 3 }, Level { k: 3, d: 5, t: 9, g: 0 }] } }
/// Solve sum_k x_k v_k = t over F2 for each target.
fn solve2(v: &[F], ts: &[F]) -> Vec<Vec<bool>> { let top = |x: &F| (0..192).rev().find(|&i| x.0[i / 64] >> (i % 64) & 1 == 1); let mut piv: Vec<Option<(F, Vec<bool>)>> = vec![None; 192];
    let red = |piv: &Vec<Option<(F, Vec<bool>)>>, x: &mut F, c: &mut Vec<bool>| loop { let t = top(x)?; match &piv[t] { Some((y, d)) => { *x += *y; for (a, b) in c.iter_mut().zip(d) { *a ^= b; } } None => return Some(t) } };
    for (k, e) in v.iter().enumerate() { let (mut x, mut c) = (*e, vec![false; v.len()]); c[k] = true; if let Some(t) = red(&piv, &mut x, &mut c) { piv[t] = Some((x, c)); } }
    ts.iter().map(|t| { let (mut x, mut c) = (*t, vec![false; v.len()]); assert!(red(&piv, &mut x, &mut c).is_none()); c }).collect() }
/// A polynomial given by its table.
struct Dense(Vec<F>);
impl Multilinear for Dense { fn vars(&self) -> usize { self.0.len().trailing_zeros() as usize } fn digest(&self) -> Dg { [1; 4] } fn eval(&self, x: &[F]) -> F { dot(&self.0, &eq_table(x, F::ONE)) }
    fn slopes(&self, r: &[F], next: &mut dyn FnMut(F) -> F) { let mut n = self.0.clone(); for j in 0..r.len() { let x = next(dot(&n.chunks(2).map(|p| p[0] + p[1]).collect::<Vec<_>>(), &eq_table(&r[j + 1..], F::ONE))); n = fold1(&n, x); } } }
fn dense() -> Dense { Dense(prg(&[8; 4], 0, 24).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect()) }
/// Reserves the words of a gate in three variables, at the point that x names, and returns their positions.
fn gate_words(c: &mut Cx, x: u64) -> Vec<[u32; 3]> { let r = [F([x, 1, 2]), F([3, x, 4]), F([5, 6, x])]; let e: Vec<Fv> = r.iter().chain([&dense().eval(&r)]).chain(&[F::ZERO; 4]).map(|v| c.elem(*v)).collect(); c.mul(&e[0], &e[3]);
    e.iter().filter(|v| !v.lc().is_empty()).map(|v| [0, 1, 2].map(|i| v.lc()[i].0)).collect() }
fn gate(e: &[[u32; 3]]) -> Gate { Gate { r: e[..3].to_vec(), y: e[3], p: e[4..7].to_vec(), u: e[7], poly: std::sync::Arc::new(dense()) } }
/// For two members of a family, with or without a gate, solve for masks under which both give the same messages and opened symbols.
#[test] fn any_member_explains_the_view() { for (k0, o, gt) in [(5, 1, false), (6, 2, false), (6, 3, true), (5, 6, true)] { let s = sh(true, k0); let (st, lo, wd) = (s.stride(), s.lo(), s.words());
    let g = |c: &mut Cx, x: u64| { let id = x & 7; c.selector(&[id & 1, id >> 1 & 1, id >> 2]); let e = if gt { gate_words(c, x) } else { vec![] }; for _ in 0..id { let w = c.word(x); c.mulk(&w, &w); } let mut a = c.digest(&[x, 1, 2, 3]); for i in id..30 - id { a = c.hw(tweak(T_APP, 0, 0, i), &a); let u = Fv::pack(&a); c.mul(&u, &u); c.alu(&a[0], &a[1], &Kv::default()); c.dot([(&u, &u), (&u, a[3].f())], &u); } let k = c.ck(5); c.public(1, &k); e };
    let mut ci = Circuit::family((0..8).map(|i| { let mut c = Cx::new(Mode::Setup, &s); g(&mut c, i); c.finish().1.unwrap() }).collect()); if gt { ci = ci.with_gate(gate(&g(&mut Cx::new(Mode::Setup, &s), 0))); }
    let gp = std::cell::RefCell::new(vec![F([3, 1, 4]), F([1, 5, 9]), F([2, 6, 5])]); let sp = std::cell::RefCell::new(vec![F([1, 2, 3]), F([4, 5, 6]), F([7, 8, 9])]);
    let run = |x: u64, r: &(Vec<u64>, Vec<F>), rp: &[u64]| { let mut c = Cx::new(Mode::Witness, &s); g(&mut c, x); let mut d = Dbg { selp: sp.borrow().clone(), gatep: gp.borrow().clone(), rnd: Some(r.clone()), replay: rp.to_vec(), ..Default::default() };
        (prove_dbg(&ci, &ci.vk, c.finish().0, &[x; 4], false, &mut d).unwrap(), d) };
    let mut r = (prg(&[1; 4], 0, s.zb() * st), prg(&[1; 4], 1, 3 << s.m(0)).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect::<Vec<_>>());
    let (p, d) = run(64, &r, &[]); assert!(verify(&ci, &[1, 5, 0, 0, 0, 0, 0, 0], &p).0);
    let df = |q: &[u64], o: usize| F([p[o] ^ q[o], p[o + 1] ^ q[o + 1], p[o + 2] ^ q[o + 2]]); let at = |row: usize, pos: usize| (pos >> lo) * st + (row << lo) + (pos & ((1 << lo) - 1));
    let span: Vec<F> = d.comb[..4].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();
    let (q, _) = run(128 + o, &r, &p); for j in 0..3 { assert!(!df(&q, d.selo + 3 * j).is_zero()); sp.borrow_mut()[j] += df(&q, d.selo + 3 * j); } // control: with equal pads the members differ
    for j in 0..3 * gt as usize { assert_eq!(df(&q, d.gato + 3 * j).is_zero(), j == 2); /* the last slope reads no coordinate */ gp.borrow_mut()[j] += df(&q, d.gato + 3 * j); }
    let (q, _) = run(128 + o, &r, &p); assert_eq!(q[d.selo..d.selo + 9], p[d.selo..d.selo + 9]); assert_ne!(q[d.s_off..d.s_off + 192], p[d.s_off..d.s_off + 192]);
    for (i, c) in solve2(&d.mw, &(0..64).map(|i| df(&q, d.s_off + 3 * i)).collect::<Vec<_>>()).iter().enumerate() { for (k, &b) in c.iter().enumerate() { r.0[((64 >> lo) + k / wd) * st + k % wd] ^= (b as u64) << i; } }
    let (_, e) = run(128 + o, &r, &p); for (k, &b) in solve2(&span, &[(e.inner + d.inner) * d.astar.inv()])[0].iter().enumerate() { r.0[at(k / 64, P_STAR)] ^= (b as u64) << (k % 64); }
    for _ in 0..2 { let (q, _) = run(128 + o, &r, &p); for &(o, pos, c) in &d.pads { r.1[pos] += df(&q, o) * c.inv(); } }
    let (_, e) = run(128 + o, &r, &p); for (i, c) in solve2(&span, &(97..256).map(|i| e.f[i] + d.f[i]).collect::<Vec<_>>()).iter().enumerate() { for (k, &b) in c.iter().enumerate() { r.0[at(k / 64, 97 + i)] ^= (b as u64) << (k % 64); } }
    let (_, e) = run(128 + o, &r, &p); let t = d.xs.len();
    let mut m: Vec<Vec<u64>> = (0..t).map(|j| tensor(d.xs[j], 6)[..t].iter().cloned().chain((0..s.rows).map(|q| e.cols[j][q] ^ d.cols[j][q])).collect()).collect();
    for i in 0..t { let k = (i..t).find(|&k| m[k][i] != 0).unwrap(); m.swap(i, k); let v = kinv(m[i][i]); for x in m[i].iter_mut() { *x = kmul(*x, v); }
        for k in 0..t { if k != i { let (u, mi) = (m[k][i], m[i].clone()); for (x, y) in m[k].iter_mut().zip(mi) { *x ^= kmul(u, y); } } } }
    for i in 0..t { for q in 0..s.rows { r.0[at(q, i)] ^= m[i][t + q]; } }
    let (_, e) = run(128 + o, &r, &p); for i in 0..r.1.len() { r.1[i] += (e.f[i] + d.f[i]) * d.l3.inv(); }
    let (q, e) = run(128 + o, &r, &p); let h = d.pads[0].0;
    assert_eq!(e.f, d.f); assert_eq!(e.cols, d.cols); assert_eq!(q[h..d.open0.0], p[h..d.open0.0]); assert_eq!(q[d.open0.1..], p[d.open0.1..]); } }

/// Members prove x = 5 and x = 6. A selector outside {0,1} proves x = 9 iff the constraint that makes it a bit is deleted.
#[test] fn non_boolean_selector() { for off in [true, false] { NOBOOL.set(off); let s = sh(true, 6);
    let ci = Circuit::family((0..2).map(|i| { let mut c = Cx::new(Mode::Setup, &s); c.selector(&[i]); let k = c.ck(5 + i); c.public(1, &k); c.finish().1.unwrap() }).collect());
    for (b, x, ok) in [(0, 5, true), (1, 6, true), (0, 6, false), (1, 5, false), (kmul(12, kinv(3)), 9, off)] { let mut c = Cx::new(Mode::Witness, &s); c.selector(&[b]); let k = c.ck(x); c.public(1, &k); let w = c.finish().0; let y = w.x;
        assert_eq!(verify(&ci, &y, &prove_dbg(&ci, &ci.vk, w, &[3; 4], false, &mut Dbg::default()).unwrap()).0, ok, "{off} {b} {x}"); } NOBOOL.set(false); } }
/// A family in which a member reads a pad word is refused.
#[test] #[should_panic] fn family_duty() { let s = sh(true, 6); Circuit::family((0..2).map(|i| { let mut c = Cx::new(Mode::Setup, &s); c.selector(&[i]); let mut e = c.finish().1.unwrap(); if i == 1 { let v = e.top[S_SEL].ent[0]; e.top[3].ent[0] = v; } e }).collect()); }
/// A gate whose pad a member reads is refused.
#[test] #[should_panic(expected = "reads a pad of the gate")] fn gate_duty() { let s = sh(true, 6); let mut e = vec![];
    let ci = Circuit::family((0..2).map(|i| { let mut c = Cx::new(Mode::Setup, &s); c.selector(&[i]); e = gate_words(&mut c, i); c.finish().1.unwrap() }).collect()); e.swap(0, 4); ci.with_gate(gate(&e)); }
/// For every fifth word of a proof, flipping one bit makes the verifier reject.
#[test] fn every_word_matters() { let s = sh(true, 6); let g = |c: &mut Cx, id: u64| { c.selector(&[id & 1, id >> 1]); let mut a = c.digest(&[id; 4]); for i in 0..9 + id { a = c.hw(tweak(T_APP, id, 0, i), &a); } };
    let ci = Circuit::family((0..4).map(|i| { let mut c = Cx::new(Mode::Setup, &s); g(&mut c, i); c.finish().1.unwrap() }).collect());
    for id in 0..4 { let mut c = Cx::new(Mode::Witness, &s); g(&mut c, id); let w = c.finish().0; let x = w.x; let mut p = prove(&ci, &ci.vk, w, &[3; 4], false).unwrap(); assert!(verify(&ci, &x, &p).0);
        for i in (0..p.len()).step_by(5) { p[i] ^= 1 << (i % 64); assert!(!verify(&ci, &x, &p).0); p[i] ^= 1 << (i % 64); } } }
#[test] fn pads_come_from_the_tape() { let s = sh(true, 6); let g = |c: &mut Cx, id: u64| { c.selector(&[id]); let a = c.digest(&[id; 4]); c.hw(tweak(T_APP, id, 0, 0), &a); };
    let ci = Circuit::family((0..2).map(|i| { let mut c = Cx::new(Mode::Setup, &s); g(&mut c, i); c.finish().1.unwrap() }).collect()); let n = tape_len(&s) - s.zb() * s.stride() - (3 << s.m(0));
    let run = |k: usize| { let mut t = vec![0; n]; t[n - 32] = k as u64; let mut c = Cx::new(Mode::Witness, &s); g(&mut c, 1); let w = c.finish().0; let x = w.x; let mut d = Dbg { tape: t, rnd: Some((vec![0; s.zb() * s.stride()], vec![F::ZERO; 1 << s.m(0)])), ..Default::default() };
        assert!(verify(&ci, &x, &prove_dbg(&ci, &ci.vk, w, &[1; 4], false, &mut d).unwrap()).0); d.selp[0] }; assert_eq!((run(0) + run(5)).0, [5, 0, 0]); }
