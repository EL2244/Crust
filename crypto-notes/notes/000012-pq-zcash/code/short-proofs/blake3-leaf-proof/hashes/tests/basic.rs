use hashes::{block::*, circuit::*, field::*, hash::*, pcs::*, prove::*, verify::*};
fn sh(zk: bool, k0: usize) -> Shape { let k0 = k0 + LW - 8; Shape { nb: ZP - 1, rows: (J_AUX + 11) / 8 * 8 >> (LW - k0), lanes: 2, zk, ns: if zk && k0 == LW - 2 { DW + 3 } else { 0 }, bin: !zk && k0 == LW - 3, lv: vec![Level { k: k0, d: 7, t: 20, g: 4 }, Level { k: 2, d: 6, t: 11, g: 3 }, Level { k: 3, d: 5, t: 9, g: 0 }] } }
fn circ(c: &mut Cx, s: u64) { hashes::demo(c, 40, s); let a = c.elem(F::k(s).muly() + F::ONE); let b = c.mul(&a, &a); let _ = c.div(&b, &a); }
fn setup(s: &Shape) -> Circuit { let mut c = Cx::new(Mode::Setup, s); circ(&mut c, 1); assert!(c.ok); c.finish().1.unwrap() }
fn wit(s: &Shape, x: u64) -> Witness { let mut c = Cx::new(Mode::Witness, s); circ(&mut c, x); c.finish().0 }
#[test] fn field_laws() { let v = prg(&[1; 4], 0, 3 * D); let (a, b, c) = (F::from(&v), F::from(&v[D..]), F::from(&v[2 * D..]));
    assert_eq!(a * (b + c), a * b + a * c); assert_eq!((a * b) * c, a * (b * c)); assert_eq!(a * a.inv(), F::ONE); assert_eq!(a.frob(64 * D), a); assert_ne!(a.frob(64), a); assert_ne!(a.frob(32 * D), a);
    assert_eq!(a * F::y(1), a.muly()); assert_eq!(a.sq(), a * a); assert_eq!(kmul(1 << 63, 2), 0x1b); }
#[test] fn block_matrices_match_and_pin_sampled_bits() { let mut z = prg(&[7; 4], 0, BW); z[J_CTL] = 1 | 4; for w in 0..DW { z[J_CUR + w] = z[J_IN + DW + w]; }
    trace(&mut z, &mut [0; RW], &mut [0; RW]); assert!(check(&z));
    assert_eq!(&z[J_OUT..J_T], &h(z[J_T], &z[J_IN..J_CUR].try_into().unwrap()));
    for j in (0..CW).chain(J_IN..J_CTL).chain(J_C..J_AUX) { for i in (j % 23..64).step_by(23) { z[j] ^= 1 << i; assert!(!check(&z), "free bit {j} {i}"); z[j] ^= 1 << i; } } }
#[test] fn encoding_is_reed_solomon() { // basis polynomial p has degree p: the 2^b-th finite difference over span(b_0..b_{b-1}) kills degree < 2^b - 1
    for p in 0..15usize { assert_eq!((0..16).fold(0, |s, x| s ^ tensor(48 + x, 4)[p]), 0); } assert_ne!((0..16).fold(0, |s, x| s ^ tensor(48 + x, 4)[15]), 0); }
#[test] fn complete_and_sampled_words_matter() { for (zk, k0) in [(true, 5), (false, 5), (true, 6), (false, 6)] { let s = sh(zk, k0); let ci = setup(&s); let w = wit(&s, 5); let x = w.x;
    let mut p = prove(&ci, &ci.vk, w, &[3; 4], false).unwrap(); assert!(verify(&ci, &x, &p).0);
    for i in (0..p.len()).step_by(13) { p[i] ^= 1 << (i % 64); assert!(!verify(&ci, &x, &p).0, "word {i}"); p[i] ^= 1 << (i % 64); }
    for i in 0..NP { let mut y = x; y[i] ^= 1; assert!(!verify(&ci, &y, &p).0); }
    p.push(0); assert!(!verify(&ci, &x, &p).0); p.truncate(p.len() - 2); assert!(!verify(&ci, &x, &p).0); } }
#[test] fn bad_witnesses_fail() { let s = sh(true, 5); let ci = setup(&s); let st = s.stride(); let b = s.zb();
    for (blk, j) in [(3, J_IN), (3, J_IN + DW + 1), (4, J_CUR), (5, J_T), (6, J_CTL), (0, J_X), (1, J_CIN), (1, J_AUX), (2, J_AUX + 1)] {
        let mut w = wit(&s, 5); w.w[(b + blk) * st + j] ^= 1; let x = w.x; let p = prove(&ci, &ci.vk, w, &[3; 4], false).unwrap(); assert!(!verify(&ci, &x, &p).0, "{blk} {j}"); }
    let mut w = wit(&s, 5); w.x[2] ^= 4; let x = w.x; let p = prove(&ci, &ci.vk, w, &[3; 4], false).unwrap(); assert!(!verify(&ci, &x, &p).0);
    let mut w = wit(&s, 5); for e in w.w.iter_mut() { *e = 0; } for e in w.ab.iter_mut() { *e = (F::ZERO, F::ZERO); } w.x = std::array::from_fn(|i| (i == 0) as u64); // homogeneous all-zero witness
    let x = w.x; let p = prove(&ci, &ci.vk, w, &[3; 4], false).unwrap(); assert!(!verify(&ci, &x, &p).0); }

/// Solve sum_k x_k v_k = t over F2 for each target.
fn solve2(v: &[F], ts: &[F]) -> Vec<Vec<bool>> { let top = |x: &F| (0..64 * D).rev().find(|&i| x.0[i / 64] >> (i % 64) & 1 == 1); let mut piv: Vec<Option<(F, Vec<bool>)>> = vec![None; 64 * D];
    let red = |piv: &Vec<Option<(F, Vec<bool>)>>, x: &mut F, c: &mut Vec<bool>| loop { let t = top(x)?; match &piv[t] { Some((y, d)) => { *x += *y; for (a, b) in c.iter_mut().zip(d) { *a ^= b; } } None => return Some(t) } };
    for (k, e) in v.iter().enumerate() { let (mut x, mut c) = (*e, vec![false; v.len()]); c[k] = true; if let Some(t) = red(&piv, &mut x, &mut c) { piv[t] = Some((x, c)); } }
    ts.iter().map(|t| { let (mut x, mut c) = (*t, vec![false; v.len()]); assert!(red(&piv, &mut x, &mut c).is_none()); c }).collect() }
/// For two witnesses of one statement and the masks of the first proof, construct masks for the second witness that give the same proof
/// (all messages, the folded vector and the opened columns); only the level-0 root and paths, hidden by the leaf coding, differ.
#[test] fn any_witness_explains_the_view() { for k0 in [5, 6] { let s = sh(true, k0); let (st, lo, wd) = (s.stride(), s.lo(), s.words());
    let g = |c: &mut Cx, x: u64| { let mut a = c.digest(&[x; DW]); for i in 0..30 { a = c.hw(tweak(T_APP, 0, 0, i), &a); let u = Fv::pack(&a); c.mul(&u, &u); c.alu(&a[0], &a[1], &a[2]); } let k = c.ck(5); c.public(1, &k); };
    let mut c = Cx::new(Mode::Setup, &s); g(&mut c, 0); let ci = c.finish().1.unwrap();
    let run = |x: u64, r: &(Vec<u64>, Vec<F>), rp: &[u64]| { let mut c = Cx::new(Mode::Witness, &s); g(&mut c, x); let mut d = Dbg { rnd: Some(r.clone()), replay: rp.to_vec(), ..Default::default() };
        (prove_dbg(&ci, &ci.vk, c.finish().0, &[x; 4], false, &mut d).unwrap(), d) };
    let mut r = (prg(&[1; 4], 0, s.zb() * st), prg(&[1; 4], 1, D << s.m(0)).chunks(D).map(F::from).collect::<Vec<_>>());
    let (p, d) = run(11, &r, &[]); assert!(verify(&ci, &std::array::from_fn(|i| [1, 5, 0][i.min(2)]), &p).0);
    let df = |q: &[u64], o: usize| F::from(&p[o..]) + F::from(&q[o..]); let at = |row: usize, pos: usize| (pos >> lo) * st + (row << lo) + (pos & ((1 << lo) - 1));
    let span: Vec<F> = d.comb[..DP].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();
    let (q, _) = run(22, &r, &p); assert_ne!(q[d.s_off..d.s_off + 64 * D], p[d.s_off..d.s_off + 64 * D]);
    for (i, c) in solve2(&d.mw, &(0..64).map(|i| df(&q, d.s_off + D * i)).collect::<Vec<_>>()).iter().enumerate() { for (k, &b) in c.iter().enumerate() { r.0[(s.zb() / 4 + k / wd) * st + k % wd] ^= (b as u64) << i; } }
    let (_, e) = run(22, &r, &p); for (k, &b) in solve2(&span, &[(e.inner + d.inner) * d.astar.inv()])[0].iter().enumerate() { r.0[at(k / 64, P_STAR)] ^= (b as u64) << (k % 64); }
    for _ in 0..2 { let (q, _) = run(22, &r, &p); for &(o, pos, c) in &d.pads { r.1[pos] += df(&q, o) * c.inv(); } }
    let (_, e) = run(22, &r, &p); for (i, c) in solve2(&span, &(P_STAR + 1..1 << ZP).map(|i| e.f[i] + d.f[i]).collect::<Vec<_>>()).iter().enumerate() { for (k, &b) in c.iter().enumerate() { r.0[at(k / 64, P_STAR + 1 + i)] ^= (b as u64) << (k % 64); } }
    let (_, e) = run(22, &r, &p); let t = d.xs.len();
    let mut m: Vec<Vec<u64>> = (0..t).map(|j| tensor(d.xs[j], 6)[..t].iter().cloned().chain((0..s.rows).map(|q| e.cols[j][q] ^ d.cols[j][q])).collect()).collect();
    for i in 0..t { let k = (i..t).find(|&k| m[k][i] != 0).unwrap(); m.swap(i, k); let v = kinv(m[i][i]); for x in m[i].iter_mut() { *x = kmul(*x, v); }
        for k in 0..t { if k != i { let (u, mi) = (m[k][i], m[i].clone()); for (x, y) in m[k].iter_mut().zip(mi) { *x ^= kmul(u, y); } } } }
    for i in 0..t { for q in 0..s.rows { r.0[at(q, i)] ^= m[i][t + q]; } }
    let (_, e) = run(22, &r, &p); for i in 0..r.1.len() { r.1[i] += (e.f[i] + d.f[i]) * d.l3.inv(); }
    let (q, e) = run(22, &r, &p); let h = d.pads[0].0;
    assert_eq!(e.f, d.f); assert_eq!(e.cols, d.cols); assert_eq!(q[h..d.open0.0], p[h..d.open0.0]); assert_eq!(q[d.open0.1..], p[d.open0.1..]); } }
#[test] fn simulation_branch_needs_a_collision() { let mut c = Cx::native(); let i = c.digest(&[1; DW]); c.publish_or_collision(&[1; DW], &i, [[0; NI]; 2]); assert!(c.ok);
    for s in [[[0; NI]; 2], [[0; NI], [1; NI]]] { let mut c = Cx::native(); let i = c.digest(&[1; DW]); c.publish_or_collision(&[2; DW], &i, s); assert!(!c.ok); } }
