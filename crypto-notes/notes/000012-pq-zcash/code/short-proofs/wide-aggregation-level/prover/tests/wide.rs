mod reference; use reference::*;
use prover::{block::*, circuit::*, field::*, hash::*, prove::*, verify::*, wide::*};
const S12: &str = "12,100,1,0,0,0,32,7,9,24,2,4,7,12,1,4,5,6,0@1"; const S13: &str = "13,100,1,0,0,0,48,7,10,19,2,4,7,12,1,4,5,6,0@1";
/// 64 lanes: the error bits of every gate
fn errs(col: &[u64]) -> u64 { let t = apply2(|y| col[y], |a, b| a ^ b); (0..1 << 14).fold(0, |s, q| s | t[0][q] & t[1][q] ^ t[2][q]) }
fn spread(z: &[u64]) -> Vec<u64> { (0..1 << 14).map(|y| 0u64.wrapping_sub(z[y & 255] >> (y >> 8) & 1)).collect() }
#[test] fn block() { let mut g = Rng(1); assert_eq!(errs(&vec![0; 1 << 14]), 0);
    for sel in [0u64, 3, 12, 48, 1, 63] { let mut z = vec![0; 256]; for j in 166..200 { z[j] = g.n(); } z[167] = z[167] & ((1 << 56) - 1) | 1 << 56 | sel << 57; for h in 0..6 { if sel >> h & 1 == 1 { for i in 0..2 { z[[176, 178, 168, 170, 172, 174][h] + i] = z[180 + 2 * (h & 1) + i]; } } } trace2(&mut z);
        assert_eq!(z[184..188], compress(z[176..180].try_into().unwrap(), z[168..176].try_into().unwrap(), z[166], z[167] & 0xff_0000_00ff)); let c = spread(&z); assert_eq!(errs(&c), 0);
        for j in 0..256 { let mut c = c.clone(); for i in 0..64 { c[ix(j, i)] ^= 1 << i; } let cur = |o: usize| if (0..3).any(|h| sel >> (2 * h + o) & 1 == 1) { !0 } else { 0 };
            let want = match j { 167 => 0xff_0000_00ff | 1 << 56 | (!sel & 63) << 57, 180 | 181 => cur(0), 182 | 183 => cur(1), 190.. => 0, _ => !0 }; assert_eq!(errs(&c), want, "word {j} sel {sel}"); } }
    // triangular: in execution order each addition row reads inputs and earlier carries, and its own carry bit only in C
    let own = |y: usize| { let (j, i) = (y & 255, y >> 8); let s = if j / 2 == 94 { 83 } else if j < 166 { j / 2 } else { return 0 }; 1 + ((s / 6 * 4 + 2 * (j & 1) + i / 32) * 6 + s % 6) * 32 + i % 32 }; let t = apply2(|y| [own(y), 0], |a: [usize; 2], b| { let mut v = [a[0], a[1], b[0], b[1]]; v.sort(); [v[3], v[2]] });
    for h in 0..14 { for j in 0..8 { for c in 0..4 { for k in 0..32 { let (q, o) = (h << 10 | j << 7 | c << 5 | k, 1 + ((h * 4 + c) * 6 + j) * 32 + k); if j < 6 { assert!(t[0][q][0] < o && t[1][q][0] < o && t[2][q][0] == o && t[2][q][1] < o); } } } } }
    let t = apply2(|_| 1u8, |a, b| a | b); for q in 0..1 << 14 { assert_eq!(t[0][q] | t[1][q] | t[2][q] == 1, q >> 7 & 7 < 6 && q < 244 * 64); } }
#[test] fn matrices_agree() { let mut g = Rng(2); let mut v = |n: usize| -> Vec<F> { (0..n).map(|_| g.f()).collect() }; let (ej, eb, lo, ew, c) = (v(256), v(64), v(64), v(256), v(3));
    for c in [[c[0], c[1], c[2]], [F::ONE, F::ZERO, F::ZERO], [F::ZERO, F::ONE, F::ZERO], [c[0], c[1], F::ONE]] { let t = apply2(|y| ej[y & 255] * eb[y >> 8], |a, b| a + b); let n: Vec<F> = (0..1 << 14).map(|q| c[0] * t[0][q] + c[1] * t[1][q] + c[2] * t[2][q]).collect();
        assert!(right2(&ej, &eb, &c).iter().flat_map(|x| x.un()).eq(n[..248 * 64].iter().copied())); let l = left2(c, &lo, &ew);
        assert_eq!((0..1 << 14).fold(F::ZERO, |s, q| s + n[q] * lo[q & 63] * ew[q >> 6]), (0..1 << 14).fold(F::ZERO, |s, y| s + l[y] * ej[y & 255] * eb[y >> 8])); assert!((0..1 << 14).all(|y| y & 255 < 190 || l[y].is_zero())); } }
#[test] fn constants() { let tr = |x: u64| { let (mut s, mut y) = (0, x); for _ in 0..8 { s ^= y; y = kmul(y, y); } assert_eq!(y, x); s }; let phi = |a: usize| (0..4).fold(0, |s, i| s ^ RV[i] * (a >> i & 1) as u64); assert_eq!(phi(15), 1);
    for a in 0..16 { for b in 0..16 { for c in 0..16 { for i in 0..4 { assert_eq!(tr(kmul(THETA[i], kmul(phi(a), phi(b)) ^ phi(c))), ((a & b ^ c) >> i & 1) as u64); } } } }
    let t: Vec<Vec<u64>> = (0..256).map(|d| prover::pcs::tensor(d, 10)).collect(); for p in 0..1024 { assert_eq!(t.iter().fold(0, |s, v| s ^ v[p]), (p == 255) as u64); }
    assert_eq!((1..256).fold(1, |s, d| kmul(s, omega(d))), 1); assert!((0..256).all(|d| tr(omega(d)) < 2)); }
fn go(ci: &Circuit, w: Witness, flip: Option<u64>) -> Vec<u64> { force(ci, &ci.vk, w, flip).unwrap() }
#[test] fn shapes() { for (s, k, n) in [(S12, 4, 900), (S12, 64, 5), (S12, 8, 30), ("12,100,1,0,0,0,32,7,9,24,2,4,7,12,1,4,5,6,0@1", 8, 300), ("12,100,1,0,0,0,16,7,6,100,0,4,7,12,1,4,5,6,0@1", 16, 100), ("13,100,1,0,0,0,48,7,10,19,2,4,7,12,1,4,5,6,0@1", 32, 180), ("13,100,1,0,0,0,48,7,7,131,2,4,7,12,1,4,5,6,0@1", 8, 300),
        ("14,100,1,0,0,0,80,7,11,17,2,4,8,12,1,4,5,6,0@1", 64, 150), ("14,100,1,0,0,0,112,7,8,200,2,5,8,12,1,3,5,9,0@1", 4, 2300), ("14,100,1,0,0,0,128,7,12,11,2,3,9,12,1,5,5,9,0@1", 16, 1000), ("14,100,2,0,0,1,128,7,12,33,2,3,9,12,1,5,5,9,0@1", 128, 60), ("13,100,1,0,0,0,1024,7,8,90,2,4,9,5,1@1", 256, 20)] {
    for seed in 1..3 { let (ci, w) = make(s, k, n, seed); let (x, u) = (w.x, w.used); let p = go(&ci, w, None); assert!(verify(&ci, &x, &p).0, "{s} {k}"); if seed == 1 { println!("{s} k {k} tiles {}/{} words {}", u.div_ceil(2048), ci.sh.cap() / 2048, p.len()); } } } }
#[test] fn reject() { let mk = || make(S12, 8, 400, 5); let (ci, w) = mk(); let x = w.x; let p = go(&ci, w, None); assert!(verify(&ci, &x, &p).0);
    for i in 0..p.len() { let mut q = p.clone(); q[i] ^= 1 << (i % 64); assert!(!verify(&ci, &x, &q).0, "word {i}"); } println!("{} words flipped", p.len());
    assert!(!verify(&ci, &x, &p[..p.len() - 1]).0 && !verify(&ci, &x, &[&p[..], &[0]].concat()).0 && !verify(&ci, &x, &[]).0);
    for i in 0..8 { let mut y = x; y[i] ^= 1; assert!(!verify(&ci, &y, &p).0); let mut w = mk().1; w.x = y; assert!(!verify(&ci, &y, &go(&ci, w, None)).0, "public {i}"); }
    let mut c2 = ci.clone(); c2.vk[0] ^= 1; assert!(!verify(&c2, &x, &p).0);
    let used: std::collections::HashSet<u32> = (0..NS).flat_map(|s| slot(&ci, s)).flatten().map(|e| e.0).collect(); let mut n = [0; 2];
    for b in [0u64, 1, 40, 51, 2050, 3100, 4095] { for j in 0..200u64 { if j < 160 && j % 13 > 0 { continue; } let (bit, live) = ((b * 7 + j * 11) % 64, used.contains(&(256 * b as u32 + 166))); let ok = verify(&ci, &x, &go(&ci, mk().1, Some(b << 14 | j << 6 | bit))).0;
        let free = !used.contains(&((256 * b + j) as u32)) && (j >= 190 || (180..184).contains(&j) || !live && j == 167 && (0xff_0000_00ffu64 | 1 << 56) >> bit & 1 == 0 && (b > 0 || bit < 56)); assert_eq!(ok, free, "block {b} word {j} bit {bit}"); n[ok as usize] += 1; } } println!("trace flips rejected {}, accepted on unconstrained words {}", n[0], n[1]);
    for l in [0, 1, 6, 7, 16, 17] { let mut w = mk().1; w.ab[l][1].0 .0[2] ^= 4; assert!(!verify(&ci, &x, &go(&ci, w, None)).0); } }
/// For each check of the verifier that a prover can aim at, a false proof that this check alone refuses.
#[test] fn each_check_is_needed() { let mk = || make(S12, 8, 400, 5); let (ci, w) = mk(); let x = w.x;
    let run = |check: &'static str, lies: &[F], x: &[u64; 8], p: &[u64]| { TEST.set((check, lies.to_vec(), [F::ZERO; 2])); let ok = verify(&ci, x, p).0; (ok, TEST.take().2) };
    let alone = |check: &'static str, lies: &[F], x: &[u64; 8], p: &[u64]| assert!(!verify(&ci, x, p).0 && run(check, lies, x, p).0, "{check}");
    // a node of a tree that does not hold the child which its selector names
    let node = |m: Mode| { let mut c = Cx::new(m, &ci.sh); let (t, lf, e, cur) = (c.ck(5), c.ck(LF), c.ck(3), c.cd(&[1; 4])); let o = c.compress(&t, &lf, &std::array::from_fn(|_| In::New(2)), Some((&cur, e))).1; for i in 0..4 { c.public(1 + i, &o[i]); } c.finish() };
    let (n, u) = (node(Mode::Setup).1.unwrap(), node(Mode::Witness).0); let (y, p) = (u.x, go(&n, u, None)); assert!(!verify(&n, &y, &p).0); TEST.set(("W5", vec![], [F::ZERO; 2])); assert!(verify(&n, &y, &p).0);
    TEST.set(("grinding", vec![], [F::ZERO; 2])); let p = go(&ci, w, None); TEST.take(); alone("grinding", &[], &x, &p);
    let (mut w, mut y) = (mk().1, x); y[1] ^= 1; w.x = y; let p = go(&ci, w, None); alone("last", &[], &y, &p); // a false statement
    // The last equation is affine in an opened element of the last level, and in the square at the end of a chain of roots.
    let e = run("roots", &[], &y, &p).1[1]; let moved = |i: usize| { let mut q = p.clone(); q[i] ^= 1; run("roots", &[], &y, &q).1[1] + e };
    let at = (0..p.len() - 6 * ci.sh.m(2)).rev().find(|i| !moved(*i).is_zero()).unwrap() - 2; let (s, mut q) = (e * moved(at).inv(), p.clone()); for i in 0..3 { q[at + i] ^= s.0[i]; } alone("roots", &[], &y, &q);
    alone("frobenius", &[e * (e + run("frobenius", &[F::ONE], &y, &p).1[1]).inv()], &y, &p);
    // Both equations are affine over F2 in the values of the Lagrange polynomials: eliminate over three of them.
    let err = |l: &[F]| -> Vec<u64> { run("lagrange", l, &y, &p).1.iter().flat_map(|e| e.0).collect() }; let (e0, mut rows) = (err(&[]), Vec::<(usize, Vec<u64>)>::new());
    let reduce = |rows: &[(usize, Vec<u64>)], mut v: Vec<u64>| { for (b, r) in rows { if v[b / 64] >> (b % 64) & 1 == 1 { for (a, c) in v.iter_mut().zip(r) { *a ^= c; } } } v };
    for i in 0..576 { let mut l = [F::ZERO; 3]; l[i / 192] = unit(i % 192); let v = reduce(&rows, err(&l).iter().zip(&e0).map(|(a, b)| a ^ b).chain(l.iter().flat_map(|e| e.0)).collect());
        if let Some(b) = (0..384).find(|b| v[b / 64] >> (b % 64) & 1 == 1) { rows.push((b, v)); } }
    let v = reduce(&rows, [e0, vec![0; 9]].concat()); alone("lagrange", &v[6..].chunks(3).map(|c| F([c[0], c[1], c[2]])).collect::<Vec<_>>(), &y, &p); }
#[test] fn reference() { for (s, k, n) in [(S12, 8, 400), (S12, 64, 9), (S13, 4, 1300)] { let (ci, w) = make(s, k, n, 3); let r = refprove(&ci, &ci.vk, &full(&ci, &w), w.x).unwrap(); assert!(r == go(&ci, w, None)); } }
#[test] fn less() { let sh = Shape::parse(S12); for x in 0..18 { for y in 0..18 { let mut c = Cx::new(Mode::Witness, &sh); let (a, b) = (c.word(x), c.word(y)); let l = c.less(&[a], &[b]); assert!(c.ok == (x < 16 && y < 16) && (!c.ok || l.v() == (x < y) as u64)); } } }
