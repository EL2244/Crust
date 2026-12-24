use prover::{circuit::*, field::*, hash::*, pcs::*, prove::*, verify::*};
/// Solve sum_k x_k v_k = t over F2 for each target.
fn solve2(v: &[F], ts: &[F]) -> Vec<Vec<bool>> { let top = |x: &F| (0..192).rev().find(|&i| x.0[i / 64] >> (i % 64) & 1 == 1); let mut piv: Vec<Option<(F, Vec<bool>)>> = vec![None; 192];
    let red = |piv: &Vec<Option<(F, Vec<bool>)>>, x: &mut F, c: &mut Vec<bool>| loop { let t = top(x)?; match &piv[t] { Some((y, d)) => { *x += *y; for (a, b) in c.iter_mut().zip(d) { *a ^= b; } } None => return Some(t) } };
    for (k, e) in v.iter().enumerate() { let (mut x, mut c) = (*e, vec![false; v.len()]); c[k] = true; if let Some(t) = red(&piv, &mut x, &mut c) { piv[t] = Some((x, c)); } }
    ts.iter().map(|t| { let (mut x, mut c) = (*t, vec![false; v.len()]); assert!(red(&piv, &mut x, &mut c).is_none()); c }).collect() }
/// For two witnesses of one statement and the masks of the first proof, construct masks for the second witness that give the same proof
/// (all messages, the folded vector and the opened columns); only the level-0 root and paths, hidden by the leaf coding, differ.
#[test] fn any_witness_explains_the_view() { for (set, var, sh) in [(S65, 5, "9,50,1,1,8,0,66,6,8,46,2,4,8,25,2"), (S87, 6, "10,49,1,1,8,0,212,6,8,46,2,4,8,25,2"), (S87, 5, "12,50,1,1,8,0,100,6,8,47,2,4,8,25,2")] { let s = Shape::parse(sh); let mut gd = Gad::new(set, var, false); gd.r.place(&s); let rg = std::sync::Arc::new(gd.r.clone()); let (st, lo, wd) = (s.stride(), s.lo(), s.words());
    let g = |c: &mut Cx, x: u64| { c.region(&rg, &wit(&gd, x)); assert!(c.ok); let mut a = c.digest(&[x, 1, 2, 3]); for i in 0..30 { a = c.hw(tweak(T_APP, 0, 0, i), &a); let u = Fv::pack(&a); c.mul(&u, &u); c.alu(&a[0], &a[1], &Kv::default()); c.dot([(&u, &u), (&u, a[3].f())], &u); } let k = c.ck(5); c.public(1, &k); };
    let mut c = Cx::new(Mode::Setup, &s); g(&mut c, 0); let ci = c.finish().1.unwrap();
    let run = |x: u64, r: &(Vec<u64>, Vec<F>), rp: &[u64]| { let mut c = Cx::new(Mode::Witness, &s); g(&mut c, x); let mut d = Dbg { rnd: Some(r.clone()), replay: rp.to_vec(), ..Default::default() };
        (prove_dbg(&ci, &ci.vk, c.finish().0, &[x; 4], false, &mut d).unwrap(), d) };
    let mut r = (prg(&[1; 4], 0, s.zb() * st), prg(&[1; 4], 1, 3 << s.m(0)).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect::<Vec<_>>());
    let (p, d) = run(11, &r, &[]); assert!(verify(&ci, &[1, 5, 0, 0, 0, 0, 0, 0], &p).0);
    let df = |q: &[u64], o: usize| F([p[o] ^ q[o], p[o + 1] ^ q[o + 1], p[o + 2] ^ q[o + 2]]); let at = |row: usize, pos: usize| (pos >> lo) * st + (row << lo) + (pos & ((1 << lo) - 1));
    let span: Vec<F> = d.comb[..4].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();
    let (q, _) = run(22, &r, &p); assert_ne!(q[d.s_off..d.s_off + 192], p[d.s_off..d.s_off + 192]);
    for (i, c) in solve2(&d.mw, &(0..64).map(|i| df(&q, d.s_off + 3 * i)).collect::<Vec<_>>()).iter().enumerate() { for (k, &b) in c.iter().enumerate() { r.0[((64 >> lo) + k / wd) * st + k % wd] ^= (b as u64) << i; } }
    for _ in 0..6 {
    { let (q, _) = run(22, &r, &p); for &(o, pos, c) in &d.pads { r.1[pos] += df(&q, o) * c.inv(); } for &(o, i, c) in &d.wpads { let ((row, pos), y) = (prover::product::wpad(i), df(&q, o) * c.inv()); for k in 0..3 { r.0[at(row + k, pos)] ^= y.0[k]; } } }
    let (_, e) = run(22, &r, &p); for (i, c) in solve2(&span, &(97..273).map(|i| if i < 256 { i } else { i - 209 }).map(|i| e.f[i] + d.f[i]).collect::<Vec<_>>()).iter().enumerate() { for (k, &b) in c.iter().enumerate() { r.0[at(k / 64, if i < 159 { 97 + i } else { i - 112 })] ^= (b as u64) << (k % 64); } }
    let (_, e) = run(22, &r, &p); for (k, &b) in solve2(&span, &[(e.inner + d.inner) * d.astar.inv()])[0].iter().enumerate() { r.0[at(k / 64, P_STAR)] ^= (b as u64) << (k % 64); }
    }
    let (_, e) = run(22, &r, &p); let t = d.xs.len();
    let mut m: Vec<Vec<u64>> = (0..t).map(|j| tensor(d.xs[j], 6)[..t].iter().cloned().chain((0..s.rows).map(|q| e.cols[j][q] ^ d.cols[j][q])).collect()).collect();
    for i in 0..t { let k = (i..t).find(|&k| m[k][i] != 0).unwrap(); m.swap(i, k); let v = kinv(m[i][i]); for x in m[i].iter_mut() { *x = kmul(*x, v); }
        for k in 0..t { if k != i { let (u, mi) = (m[k][i], m[i].clone()); for (x, y) in m[k].iter_mut().zip(mi) { *x ^= kmul(u, y); } } } }
    for i in 0..t { for q in 0..s.rows { r.0[at(q, i)] ^= m[i][t + q]; } }
    let (_, e) = run(22, &r, &p); for i in 0..r.1.len() { r.1[i] += (e.f[i] + d.f[i]) * d.l3.inv(); }
    let (q, e) = run(22, &r, &p); let h = d.wpads[0].0; assert!(d.pads.iter().map(|p| p.1).min().unwrap() == 223 - 128 - 4 * s.nb);
    assert_eq!(e.f, d.f); assert_eq!(e.cols, d.cols); assert_eq!(q[h..d.open0.0], p[h..d.open0.0]); assert_eq!(q[d.open0.1..], p[d.open0.1..]); } }
use mldsa::{native::{self, S65, S87}, *};
fn wit(g: &Gad, x: u64) -> Vec<u64> { let (pk, sk) = native::keygen(&g.s, &[x as u8; 32], g.shared().then_some(&RHO0)); let k = native::key(&g.s, &pk); let mut w = g.blank(); g.put_key(&mut w, &k); g.wit(&w, &k, &[0; 4], &native::sig_decode(&g.s, &stock::sign(&g.s, &sk, &[1; 32], CTX, &[0; 32])).unwrap()).unwrap() }
#[test] fn forced_proofs_fail() { for (set, var) in [(S65, 5), (S87, 5), (S65, 6), (S87, 6)] { let s = Shape::parse("9,50,1,1,8,0,80,6,8,46,2,4,8,25,2"); let mut g = Gad::new(set, var, false); g.r.place(&s); let rg = std::sync::Arc::new(g.r.clone()); let mut w = wit(&g, 3); g.r.run(&mut w);
    let cir = |m, w: &Vec<u64>| { let mut c = Cx::new(m, &s); c.region(&rg, w); c.finish() }; let ci = cir(Mode::Setup, &w).1.unwrap(); let px = [1, 0, 0, 0, 0, 0, 0, 0]; let pr = |w: &Vec<u64>, force| prove_dbg(&ci, &ci.vk, cir(Mode::Witness, w).0, &[3; 4], false, &mut Dbg { force, ..Default::default() });
    let p = pr(&w, false).unwrap(); assert!(verify(&ci, &px, &p).0); for i in (0..1500).step_by(3) { let mut q = p.clone(); q[i] ^= 1 << (i % 64); assert!(!verify(&ci, &px, &q).0); }
    let (t, mut n): (usize, _) = (g.parts[..4].iter().map(|x| x.1).sum(), 0); for i in (t..w.len()).step_by(w.len() / 60) { let mut u = w.clone(); u[i] ^= 1 << (i % 64); assert!(g.r.run(&mut u).1); if u != w { assert!(pr(&u, false).is_none() && !verify(&ci, &px, &pr(&u, true).unwrap()).0); n += 1; } } assert!(n > 12); } }
