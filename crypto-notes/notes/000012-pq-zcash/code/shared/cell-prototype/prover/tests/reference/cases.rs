// Tests of wide shapes over the two shapes S12 and S13 of the including file.
/// 64 lanes: the error bits of every gate
fn errs(col: &[u64]) -> u64 { let t = apply2(|y| col[y], |a, b| a ^ b); (0..1 << 14).fold(0, |s, q| s | t[0][q] & t[1][q] ^ t[2][q]) }
fn spread(z: &[u64]) -> Vec<u64> { (0..1 << 14).map(|y| 0u64.wrapping_sub(z[y & 255] >> (y >> 8) & 1)).collect() }
#[test] fn block() { let mut g = Rng(1); assert_eq!(errs(&vec![0; 1 << 14]), 0);
    for sel in [0u64, 3, 12, 48, 1, 63] { let mut z = vec![0; 256]; for j in 166..200 { z[j] = g.n(); } z[167] = z[167] & ((1 << 56) - 1) | 1 << 56 | sel << 57; for h in 0..6 { if sel >> h & 1 == 1 { for i in 0..2 { z[[176, 178, 168, 170, 172, 174][h] + i] = z[180 + 2 * (h & 1) + i]; } } } trace2(&mut z);
        assert_eq!(z[184..188], compress(z[176..180].try_into().unwrap(), z[168..176].try_into().unwrap(), z[166], z[167] & 0xff_0000_00ff)); let c = spread(&z); assert_eq!(errs(&c), 0);
        for j in 0..256 { let mut c = c.clone(); for i in 0..64 { c[ix(j, i)] ^= 1 << i; } let cur = |o: usize| if (0..3).any(|h| sel >> (2 * h + o) & 1 == 1) { !0 } else { 0 };
            let want = match j { 167 => 0xff_0000_00ff | 1 << 56 | (!sel & 63) << 57, 180 | 181 => cur(0), 182 | 183 => cur(1), 194.. => 0, _ => !0 }; assert_eq!(errs(&c), want, "word {j} sel {sel}"); } }
    // triangular: in execution order each addition row reads inputs and earlier carries, and its own carry bit only in C
    let own = |y: usize| { let (j, i) = (y & 255, y >> 8); let s = if j / 2 == 94 { 83 } else if j < 166 { j / 2 } else { return 0 }; 1 + ((s / 6 * 4 + 2 * (j & 1) + i / 32) * 6 + s % 6) * 32 + i % 32 }; let t = apply2(|y| [own(y), 0], |a: [usize; 2], b| { let mut v = [a[0], a[1], b[0], b[1]]; v.sort(); [v[3], v[2]] });
    for h in 0..14 { for j in 0..8 { for c in 0..4 { for k in 0..32 { let (q, o) = (h << 10 | j << 7 | c << 5 | k, 1 + ((h * 4 + c) * 6 + j) * 32 + k); if j < 6 { assert!(t[0][q][0] < o && t[1][q][0] < o && t[2][q][0] == o && t[2][q][1] < o); } } } } }
    let t = apply2(|_| 1u8, |a, b| a | b); for q in 0..1 << 14 { assert_eq!(t[0][q] | t[1][q] | t[2][q] == 1, q >> 7 & 7 < 6 && q < 248 * 64); } }
#[test] fn matrices_agree() { let mut g = Rng(2); let mut v = |n: usize| -> Vec<F> { (0..n).map(|_| g.f()).collect() }; let (ej, eb, lo, ew, c) = (v(256), v(64), v(64), v(256), v(3));
    for c in [[c[0], c[1], c[2]], [F::ONE, F::ZERO, F::ZERO], [F::ZERO, F::ONE, F::ZERO], [c[0], c[1], F::ONE]] { let t = apply2(|y| ej[y & 255] * eb[y >> 8], |a, b| a + b); let n: Vec<F> = (0..1 << 14).map(|q| c[0] * t[0][q] + c[1] * t[1][q] + c[2] * t[2][q]).collect();
        assert!(right2(&ej, &eb, &c).iter().flat_map(|x| x.un()).eq(n[..248 * 64].iter().copied())); let l = left2(c, &lo, &ew);
        assert_eq!((0..1 << 14).fold(F::ZERO, |s, q| s + n[q] * lo[q & 63] * ew[q >> 6]), (0..1 << 14).fold(F::ZERO, |s, y| s + l[y] * ej[y & 255] * eb[y >> 8])); assert!((0..1 << 14).all(|y| y & 255 < 194 || l[y].is_zero())); } }
#[test] fn constants() { let tr = |x: u64| { let (mut s, mut y) = (0, x); for _ in 0..8 { s ^= y; y = kmul(y, y); } assert_eq!(y, x); s }; let phi = |a: usize| (0..4).fold(0, |s, i| s ^ RV[i] * (a >> i & 1) as u64); assert_eq!(phi(15), 1);
    for a in 0..16 { for b in 0..16 { for c in 0..16 { for i in 0..4 { assert_eq!(tr(kmul(THETA[i], kmul(phi(a), phi(b)) ^ phi(c))), ((a & b ^ c) >> i & 1) as u64); } } } }
    let t: Vec<Vec<u64>> = (0..256).map(|d| prover::pcs::tensor(d, 10)).collect(); for p in 0..1024 { assert_eq!(t.iter().fold(0, |s, v| s ^ v[p]), (p == 255) as u64); }
    assert_eq!((1..256).fold(1, |s, d| kmul(s, omega(d))), 1); assert!((0..256).all(|d| tr(omega(d)) < 2)); }
fn go(ci: &Circuit, w: Witness, flip: Option<u64>) -> Vec<u64> { prove_dbg(ci, &ci.vk, w, &[0; 4], false, &mut Dbg { flip, ..Default::default() }).unwrap() }
#[test] fn shapes() { for (s, k, n) in [(S12, 4, 900), (S12, 64, 5), (S12, 8, 30), ("12,106,1,0,0,1,32,7,9,24,2,4,7,12,1,4,5,6,0/5,50,2@1", 8, 300), ("12,106,1,0,0,1,16,7,6,100,0,4,7,12,1,4,5,6,0@1", 16, 100), ("13,106,1,0,0,1,48,7,10,19,2,4,7,12,1,4,5,6,0@1", 32, 180), ("13,106,1,0,0,1,48,7,7,131,2,4,7,12,1,4,5,6,0@1", 8, 300),
        ("14,106,1,0,0,1,80,7,11,17,2,4,8,12,1,4,5,6,0@1", 64, 150), ("14,106,1,0,0,1,112,7,8,200,2,5,8,12,1,3,5,9,0@1", 4, 2300), ("14,106,1,0,0,1,128,7,12,11,2,3,9,12,1,5,5,9,0@1", 16, 1000), ("14,106,2,0,0,1,128,7,12,33,2,3,9,12,1,5,5,9,0@1", 128, 60), ("13,106,1,0,0,1,1024,7,8,90,2,4,9,5,1@1", 256, 20)] {
    for seed in 1..3 { let (ci, w) = make(s, k, n, seed); let (x, u) = (w.x, w.used); let p = go(&ci, w, None); assert!(verify(&ci, &x, &p).0, "{s} {k}"); if seed == 1 { println!("{s} k {k} tiles {}/{} words {}", u.div_ceil(2048), ci.sh.cap() / 2048, p.len()); } } } }
#[test] fn reject() { let mk = || make(S12, 8, 400, 5); let (ci, w) = mk(); let x = w.x; let p = go(&ci, w, None); assert!(verify(&ci, &x, &p).0);
    for i in 0..p.len() { let mut q = p.clone(); q[i] ^= 1 << (i % 64); assert!(!verify(&ci, &x, &q).0, "word {i}"); } println!("{} words flipped", p.len());
    assert!(!verify(&ci, &x, &p[..p.len() - 1]).0 && !verify(&ci, &x, &[&p[..], &[0]].concat()).0 && !verify(&ci, &x, &[]).0);
    for i in 0..8 { let mut y = x; y[i] ^= 1; assert!(!verify(&ci, &y, &p).0); let mut w = mk().1; w.x = y; assert!(!verify(&ci, &y, &go(&ci, w, None)).0, "public {i}"); }
    let mut c2 = ci.clone(); c2.vk[0] ^= 1; assert!(!verify(&c2, &x, &p).0);
    let used: std::collections::HashSet<u32> = (0..NS).flat_map(|s| slot(&ci, s)).flatten().map(|e| e.0).collect(); let mut n = [0; 2];
    for b in [0u64, 1, 40, 51, 2050, 3100, 4095] { for j in 0..212u64 { if j < 160 && j % 13 > 0 { continue; } let (bit, live) = ((b * 7 + j * 11) % 64, used.contains(&(256 * b as u32 + 166))); let ok = verify(&ci, &x, &go(&ci, mk().1, Some(b << 14 | j << 6 | bit))).0;
        let free = !used.contains(&((256 * b + j) as u32)) && (j >= 194 || (180..184).contains(&j) || !live && j == 167 && (0xff_0000_00ffu64 | 1 << 56) >> bit & 1 == 0 && (b > 0 || bit < 56)); assert_eq!(ok, free, "block {b} word {j} bit {bit}"); n[ok as usize] += 1; } } println!("trace flips rejected {}, accepted on unconstrained words {}", n[0], n[1]);
    for l in [0, 1, 6, 7, 16, 17] { let mut w = mk().1; w.ab[l][1].0 .0[2] ^= 4; assert!(!verify(&ci, &x, &go(&ci, w, None)).0); } }
#[test] fn reference() { for (s, k, n) in [(S12, 8, 400), (S12, 64, 9), (S13, 4, 1300)] { let (ci, w) = make(s, k, n, 3); let r = refprove(&ci, &ci.vk, &full(&ci, &w), w.x).unwrap(); assert!(r == go(&ci, w, None)); } }
#[test] fn less() { let sh = Shape::parse(S12); for x in 0..18 { for y in 0..18 { let mut c = Cx::new(Mode::Witness, &sh); let (a, b) = (c.word(x), c.word(y)); let l = c.less(&[a], &[b]); assert!(c.ok == (x < 16 && y < 16) && (!c.ok || l.v() == (x < y) as u64)); } } }
