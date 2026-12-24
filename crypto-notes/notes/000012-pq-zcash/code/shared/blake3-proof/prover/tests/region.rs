use prover::{region::*, lane::Rows, circuit::*, field::*, hash::*, pcs::*, prove::*, verify::*};
/// Solve sum_k x_k v_k = t over F2 for each target.
fn solve2(v: &[F], ts: &[F]) -> Vec<Vec<bool>> { let top = |x: &F| (0..192).rev().find(|&i| x.0[i / 64] >> (i % 64) & 1 == 1); let mut piv: Vec<Option<(F, Vec<bool>)>> = vec![None; 192];
    let red = |piv: &Vec<Option<(F, Vec<bool>)>>, x: &mut F, c: &mut Vec<bool>| loop { let t = top(x)?; match &piv[t] { Some((y, d)) => { *x += *y; for (a, b) in c.iter_mut().zip(d) { *a ^= b; } } None => return Some(t) } };
    for (k, e) in v.iter().enumerate() { let (mut x, mut c) = (*e, vec![false; v.len()]); c[k] = true; if let Some(t) = red(&piv, &mut x, &mut c) { piv[t] = Some((x, c)); } }
    ts.iter().map(|t| { let (mut x, mut c) = (*t, vec![false; v.len()]); assert!(red(&piv, &mut x, &mut c).is_none()); c }).collect() }
/// For two witnesses of one statement and the masks of the first proof, construct masks for the second witness that give the same proof
/// (all messages, the folded vector and the opened columns); only the level-0 root and paths, hidden by the leaf coding, differ.
#[test] fn any_witness_explains_the_view() { for sh in ["10,49,1,1,8,0,212,6,8,46,2,4,8,25,2", "12,50,1,1,8,0,100,6,8,47,2,4,8,25,2"] { let s = Shape::parse(sh); let rg = sample(&s); let (st, lo, wd) = (s.stride(), s.lo(), s.words());
    let g = |c: &mut Cx, x: u64| { c.region(&rg, &wit(&rg, x)); assert!(c.ok); let mut a = c.digest(&[x, 1, 2, 3]); for i in 0..30 { a = c.hw(tweak(T_APP, 0, 0, i), &a); let u = Fv::pack(&a); c.mul(&u, &u); c.alu(&a[0], &a[1], &Kv::default()); c.dot([(&u, &u), (&u, a[3].f())], &u); } let k = c.ck(5); c.public(1, &k); };
    let mut c = Cx::new(Mode::Setup, &s); g(&mut c, 0); let ci = c.finish().1.unwrap();
    let run = |x: u64, r: &(Vec<u64>, Vec<F>), rp: &[u64]| { let mut c = Cx::new(Mode::Witness, &s); g(&mut c, x); let mut d = Dbg { rnd: Some(r.clone()), replay: rp.to_vec(), ..Default::default() };
        (prove_dbg(&ci, &ci.vk, c.finish().0, &[x; 4], false, &mut d).unwrap(), d) };
    let mut r = (prg(&[1; 4], 0, s.zb() * st), prg(&[1; 4], 1, 3 << s.m(0)).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect::<Vec<_>>());
    let (p, d) = run(11, &r, &[]); assert!(verify(&ci, &[1, 5, 0, 0, 0, 0, 0, 0], &p).0);
    let df = |q: &[u64], o: usize| F([p[o] ^ q[o], p[o + 1] ^ q[o + 1], p[o + 2] ^ q[o + 2]]); let at = |row: usize, pos: usize| (pos >> lo) * st + (row << lo) + (pos & ((1 << lo) - 1));
    let span: Vec<F> = d.comb[..4].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();
    let (q, _) = run(22, &r, &p); assert_ne!(q[d.s_off..d.s_off + 192], p[d.s_off..d.s_off + 192]);
    for (i, c) in solve2(&d.mw, &(0..64).map(|i| df(&q, d.s_off + 3 * i)).collect::<Vec<_>>()).iter().enumerate() { for (k, &b) in c.iter().enumerate() { r.0[((64 >> lo) + k / wd) * st + k % wd] ^= (b as u64) << i; } }
    let (_, e) = run(22, &r, &p); for (k, &b) in solve2(&span, &[(e.inner + d.inner) * d.astar.inv()])[0].iter().enumerate() { r.0[at(k / 64, P_STAR)] ^= (b as u64) << (k % 64); }
    for _ in 0..2 { let (q, _) = run(22, &r, &p); for &(o, pos, c) in &d.pads { r.1[pos] += df(&q, o) * c.inv(); } }
    let (_, e) = run(22, &r, &p); for (i, c) in solve2(&span, &(97..273).map(|i| if i < 256 { i } else { i - 209 }).map(|i| e.f[i] + d.f[i]).collect::<Vec<_>>()).iter().enumerate() { for (k, &b) in c.iter().enumerate() { r.0[at(k / 64, if i < 159 { 97 + i } else { i - 112 })] ^= (b as u64) << (k % 64); } }
    let (_, e) = run(22, &r, &p); let t = d.xs.len();
    let mut m: Vec<Vec<u64>> = (0..t).map(|j| tensor(d.xs[j], 6)[..t].iter().cloned().chain((0..s.rows).map(|q| e.cols[j][q] ^ d.cols[j][q])).collect()).collect();
    for i in 0..t { let k = (i..t).find(|&k| m[k][i] != 0).unwrap(); m.swap(i, k); let v = kinv(m[i][i]); for x in m[i].iter_mut() { *x = kmul(*x, v); }
        for k in 0..t { if k != i { let (u, mi) = (m[k][i], m[i].clone()); for (x, y) in m[k].iter_mut().zip(mi) { *x ^= kmul(u, y); } } } }
    for i in 0..t { for q in 0..s.rows { r.0[at(q, i)] ^= m[i][t + q]; } }
    let (_, e) = run(22, &r, &p); for i in 0..r.1.len() { r.1[i] += (e.f[i] + d.f[i]) * d.l3.inv(); }
    let (q, e) = run(22, &r, &p); let h = d.pads[0].0; assert!(d.pads.iter().map(|p| p.1).min().unwrap() == 223 - 128 - 4 * s.nb);
    assert_eq!(e.f, d.f); assert_eq!(e.cols, d.cols); assert_eq!(q[h..d.open0.0], p[h..d.open0.0]); assert_eq!(q[d.open0.1..], p[d.open0.1..]); } }
/// segments with shared and per-copy masks, rotations, chained copies, imported xor nodes, loose rows
fn sample(s: &Shape) -> std::sync::Arc<Region> { let mut r = Region::new(); let w0 = r.io.len() as u32; for i in 0..16 * 13 { r.word(i % 32 < 16); } let (x, y) = (r.id(w0), r.leaf(w0 + 1, 77, 9)); let out = r.xor(x, y); let mut last = w0;
    for round in 0..3 { for c in 0..13 { let a = w0 + 16 * c; last = r.seg(round, |r| { let m = prg(&[round as u64, if round == 1 { c as u64 } else { 0 }, 0, 0], 0, 512); let u: Vec<u32> = (0..16).map(|i| { let (p, q) = (r.id(a + i), r.id(a + (i + 1) % 16)); r.and(p, q, 0) }).collect();
        let t: Vec<N> = (0..64).map(|i| r.sum((0..8).map(|j| { let k = i / 16 * 4 + j % 4; (if j < 4 { a + k as u32 } else { u[k] }, m[8 * i + j], 0) }).collect())).collect();
        let (x, y): (Vec<N>, Vec<N>) = (0..16).map(|i| { let (p, q) = r.fa(t[i], t[16 + i], t[32 + i]); r.fa(p, q, t[48 + i]) }).unzip(); let o = r.add(&x, &y); let p = r.leaf(last, !0, 5); let q = r.xor(x[3], out); r.and(p, q, y[2]); o }); }
        let p = r.id(last); r.and(p, out, 0); }
    for c in 0..70u8 { last = r.seg(9, |r| { let (p, q, k) = (r.leaf(last, !0, 1), r.leaf(last, !0, 8), r.leaf(0, 1 + c as u64, 0)); r.and(p, q, k) }); } r.place(s); println!("{}", r.stats()); std::sync::Arc::new(r) }
fn wit(r: &Region, x: u64) -> Vec<u64> { let mut w = prg(&[x; 4], 0, r.io.len()); w[0] = !0; w }
#[test] fn plan_matches_matrices() { let r = sample(&Shape::parse("10,50,1,1,8,0,212,6,8,46,2,4,8,25,2")); let n = 8 + r.s; let v: Vec<F> = prg(&[3; 4], 0, 900).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect(); let (c, x, y, lr, lc, z) = ([v[0], v[1], v[2]], &v[3..3 + n], &v[30..30 + n], &v[60..124], &v[124..188], &v[190..190 + n]);
    let (ex, ey) = (eq_table(x, F::ONE), eq_table(y, F::ONE)); let (mut g, mut l, mut o) = (vec![F::ZERO; 4096], vec![F::ZERO; 256 * r.pl.end], vec![F::ZERO; 1 << n]);
    r.entries(|k, a, i, b, j| { g[i + 64 * j] += c[k] * ex[a] * ey[b]; l[b] += c[k] * ex[a] * lr[i] * lc[j]; o[a] += c[k] * ey[b] * lr[i] * lc[j]; });
    let (a, ph) = (r.pl.back(c, x), r.pl.phi(lr, lc)); assert!(g == r.pl.lanes(&a, x, y) && l == r.pl.left(c, x, &ph)); let (mut q, mut e) = (Rows::new(&r.pl, &ph, c, x, y, &a, F::ONE), ex);
    for b in 0..6 { assert_eq!(q.msg(), sc_msg(&e, &o)); q.fold(z[b]); (e, o) = (fold1(&e, z[b]), fold1(&o, z[b])); } assert!(q.ps == vec![(e, o)]);
    let mut p: Vec<u32> = r.pos.iter().chain(&r.unused).cloned().collect(); let k = p.len(); p.sort(); p.dedup(); assert_eq!(k, p.len()); let mut p = r.rpos.clone(); p.sort(); p.dedup(); assert_eq!(p.len(), r.rows.len()); }
#[test] fn altered_words_and_proofs_fail() { let s = Shape::parse("8,50,1,1,8,0,64,6,6,46,2,4,4,25,2"); let r = sample(&s); let g = |m| { let mut c = Cx::new(m, &s); let k = c.region(&r, &wit(&r, 4)); let mut a = c.hw(tweak(T_APP, 0, 0, 0), &k[1..9]); for _ in 0..60 { a = c.hw(tweak(T_APP, 0, 0, 1), &a); } c.publish(&a); c.finish() };
    let ci = g(Mode::Setup).1.unwrap(); let w = g(Mode::Witness).0; let x = w.x; let p = prove(&ci, &ci.vk, w, &[1; 4], false).unwrap(); assert!(verify(&ci, &x, &p).0);
    for i in (0..p.len()).step_by(13) { let mut q = p.clone(); q[i] ^= 4; assert!(!verify(&ci, &x, &q).0); }
    for (i, q) in r.pos.iter().enumerate().step_by(41) { for rows in [false, true] { let mut w = g(Mode::Witness).0; if rows { let k = r.rpos[i % r.rows.len()] as usize; w.rab[k].0 ^= 1 << (i % 64); } else { w.w[(*q as usize >> 8) * s.stride() + (*q as usize & 255)] ^= 1 << (i % 64); }
        assert!(!prove_dbg(&ci, &ci.vk, w, &[2; 4], false, &mut Dbg::default()).is_some_and(|p| verify(&ci, &x, &p).0), "{i}"); } } }
#[test] #[should_panic] fn no_parallel_with_region() { let s = Shape::parse("8,50,1,1,8,0,64,6,6,46,2,4,4,25,2"); let r = sample(&s); let mut c = Cx::new(Mode::Setup, &s); c.region(&r, &wit(&r, 4)); c.parallel(200, 2); }
