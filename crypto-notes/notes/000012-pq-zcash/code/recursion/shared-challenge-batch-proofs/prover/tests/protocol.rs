use shared_batch::{batch::*, block::*, client::*, common::*, field::*, hash::*};
const P: Par = Par { d3: 4, d4: 4, t: 24, cp: 5, e: 4, g: 4, kap: 9, t2: 30, e2: 5, s0: 200, gmax: 2, seeded: false, shuffle: true };
fn setup(n: usize, bad: Option<(usize, usize)>, wrongx: bool) -> (Vec<Client>, Vec<Vec<Dg>>) { (0..n).map(|i| { let (z, mut x) = witness(&P, &[i as u64, 1, 2, 3]); if i == 1 && wrongx { x[2] ^= 4; }
    Client::new(P, x, z, [i as u64, 9, 9, 9], if i == 1 { bad } else { None }) }).unzip() }
fn go(n: usize, ng: usize, bad: Option<(usize, usize)>, wx: bool, drop: &dyn Fn(usize, usize) -> bool, filter: bool, tm: &dyn Fn(usize, usize, &mut Vec<F>)) -> Proof { let (mut c, k) = setup(n, bad, wx); run(&P, &mut c, &k, ng, drop, filter, tm, &mut Stats::default()) }
fn acc(pf: &Proof) -> Option<usize> { verify(&P, pf, &mut Calls::default()).map(|v| v.len()) }
#[test] fn hash_is_blake3() { let k = [1u64, 2, 3, 4]; let m = [5u64; 8]; let kb: [u8; 32] = unsafe { std::mem::transmute(k) }; let mb: [u8; 64] = unsafe { std::mem::transmute(m) };
    let mut x = blake3::Hasher::new_keyed(&kb).update(&mb).finalize_xof(); x.set_position(64 * 77); let mut o = [0u8; 32]; x.fill(&mut o); assert_eq!(unsafe { std::mem::transmute::<Dg, [u8; 32]>(h(77, &k, &m)) }, o); }
#[test] fn witness_satisfies() { let (z, _) = witness(&P, &[1, 1, 1, 1]); assert!(check(&z[40 * 256..41 * 256])); let mut y = z[40 * 256..41 * 256].to_vec(); y[J_CTL] = 1; assert!(!check(&y)); }
#[test] fn honest() { for n in [1, 2, 5] { assert_eq!(acc(&go(n, 1.max(n / 2), None, false, &|_, _| false, true, &|_, _, _| ())), Some(n)); } }
#[test] fn dropouts() { for s in 0..8 { assert_eq!(acc(&go(4, 2, None, false, &|i, r| i == 2 && r >= s, true, &|_, _, _| ())), Some(3)); }
    assert_eq!(acc(&go(4, 2, None, false, &|i, r| i == 2 && r == 8, true, &|_, _, _| ())), Some(2)); }
#[test] fn bad_witness() { for bad in [(50, 3), (50, J_OUT), (255, J_OUT), (60, J_T), (70, J_CUR), (33, J_AND), (40, J_DZ), (8, 0), (9, 7)] {
    assert_eq!(acc(&go(3, 1, Some(bad), false, &|_, _| false, true, &|_, _, _| ())), Some(if bad == (8, 0) || bad == (9, 7) { 3 } else { 2 }), "{:?}", bad); // zone words are free randomness (offset is re-zeroed)
    if bad.0 >= ZB { assert_eq!(acc(&go(3, 1, Some(bad), false, &|_, _| false, false, &|_, _, _| ())), None, "{:?}", bad); } } }
#[test] fn nonzero_offset() { let (mut c, _) = setup(2, None, false); let (z, x) = witness(&P, &[1, 1, 2, 3]); let (d, k1) = Client::new(P, x, z, [1, 9, 9, 9], Some((9999, 0))); c[1] = d; let (_, mut k) = setup(2, None, false); k[1] = k1;
    assert_eq!(acc(&run(&P, &mut c, &k, 1, &|_, _| false, false, &|_, _, _| (), &mut Stats::default())), None); }
#[test] fn wrong_statement() { assert_eq!(acc(&go(3, 1, None, true, &|_, _| false, true, &|_, _, _| ())), Some(2)); assert_eq!(acc(&go(3, 1, None, true, &|_, _| false, false, &|_, _, _| ())), None); }
#[test] fn tampered_messages() { for s in 0..8 { for k in [0, 31] { assert_eq!(acc(&go(3, 1, None, false, &|_, _| false, false, &|i, r, m| if i == 1 && r == s { m[k] += F::ONE })), None, "{} {}", s, k); } }
    // u changed on a weight-free column passes the linear check and must die at the positions
    assert_eq!(acc(&go(4, 2, None, false, &|_, _| false, true, &|i, r, m| if i == 1 && r == 7 { m[5] += F::ONE })), Some(3)); // caught at admission
    assert_eq!(acc(&go(4, 2, None, false, &|_, _| false, false, &|i, r, m| if i == 1 && r == 7 { m[5] += F::ONE })), None);
    for s in 0..8 { assert_eq!(acc(&go(3, 1, None, false, &|_, _| false, true, &|i, r, m| if i == 1 && r == s { m.push(F::ONE) })), Some(2)); }
    // two clients try to cancel each other
    assert_eq!(acc(&go(3, 1, None, false, &|_, _| false, false, &|i, r, m| if i < 2 && r == 6 { m[0] += F::ONE })), None); }
#[test] fn tampered_proof() { let (mut c, k) = setup(4, None, false); let pf = run(&Par { shuffle: false, ..P }, &mut c, &k, 2, &|i, r| i == 3 && r >= 4, true, &|_, _, _| (), &mut Stats::default()); assert_eq!(acc(&pf), Some(3));
    let t: Vec<Box<dyn Fn(&mut Proof)>> = vec![Box::new(|p| p.xs[0][0] ^= 1), Box::new(|p| p.xs[3][0] ^= 1), Box::new(|p| p.xs.swap(0, 1)), Box::new(|p| p.r0[0] ^= 1), Box::new(|p| p.roots[4][1] ^= 1), Box::new(|p| p.ab[0] += F::ONE), Box::new(|p| p.ood += F::ONE),
        Box::new(|p| p.grp[0] = 1), Box::new(|p| p.grp[3] = 0), Box::new(|p| p.alive = 1), Box::new(|p| p.v[7] += F::ONE), Box::new(|p| p.sc[1] += F::ONE), Box::new(|p| p.f[9] += F::ONE), Box::new(|p| p.n1 += 1), Box::new(|p| p.n2 += 1),
        Box::new(|p| p.op[3][2].0[1] ^= 1), Box::new(|p| p.op[3][6].1[0][0] ^= 1), Box::new(|p| p.cpath[2][1][0] ^= 1), Box::new(|p| if let Slot::In(o) = &mut p.slots[1] { o[2].col[27] ^= 1 }), Box::new(|p| if let Slot::In(o) = &mut p.slots[1] { o[2].salt[0][0] ^= 1 }), Box::new(|p| if let Slot::In(o) = &mut p.slots[1] { o[2].salt[1][3] ^= 1 }), Box::new(|p| if let Slot::In(o) = &mut p.slots[1] { o[2].col[28] ^= 1 }), Box::new(|p| p.ood0 += F::ONE), Box::new(|p| p.ctr[2] += 1), Box::new(|p| p.ng = 3), Box::new(|p| p.roots[7][0] ^= 1),
        Box::new(|p| if let Slot::In(o) = &mut p.slots[1] { o[2].path[3][0] ^= 1 }), Box::new(|p| if let Slot::Out(o) = &mut p.slots[3] { o[0][0] ^= 1 }), Box::new(|p| p.slots.swap(0, 2))];
    for (i, f) in t.iter().enumerate() { let mut q = pf.clone(); f(&mut q); assert_eq!(acc(&q), None, "case {}", i); } }
#[test] fn client_refuses() { let (mut c, _) = setup(1, None, false); let c = &mut c[0]; assert!(c.open(&[1]).is_none()); let f = |i: u64| F([i * 77 + 3, i, i * i + 5]);
    assert!(c.pin(&[1; 4]).is_some() && c.pin(&[2; 4]).is_none()); c.round(&(0..16).map(f).collect::<Vec<_>>()); c.round(&[f(20)]); c.round(&[f(21)]); c.round(&[F::k(omega(3))]); assert!(c.round(&[F::k(omega(5))]).is_none());
    for _ in 0..300 { assert!(c.round(&[f(1)]).is_none() && c.pin(&[4; 4]).is_none() && c.open(&[1]).is_none()); }
    let (mut c, k) = setup(1, None, false); run(&P, &mut c, &k, 1, &|_, _| false, true, &|_, _, _| (), &mut Stats::default()); for _ in 0..300 { assert!(c[0].round(&[f(1)]).is_none() && c[0].pin(&[4; 4]).is_none()); }
    let (mut c, _) = setup(1, None, false); c[0].pin(&[1; 4]); assert!(c[0].round(&(0..17).map(f).collect::<Vec<_>>()).is_none()); }
#[test] fn abort_rate() { let p = Par { d3: 6, d4: 5, ..P }; let f = |i: u64| { let d = h(2, &[i, 0, 0, 0], &[0; 8]); F([d[0], d[1], d[2]]) };
    for s in 0..3000 { assert!(zk_ok(&pub4(&p, &[F::Y; 19], &[f(4 * s), f(4 * s + 1), f(4 * s + 2), f(4 * s + 3)]))); } }
/// For fixed challenges and one witness, a 43-word projection of the view has full rank over F2 under fresh coins.
#[test] fn view_rank() { let f = |i: u64| { let d = h(1, &[i, 0, 0, 0], &[0; 8]); F([d[0], d[1], d[2]]) }; let (z, x) = witness(&P, &[1, 1, 2, 3]);
    let p = Par { t: 2, cp: 2, ..P }; let mut rows: Vec<Vec<u64>> = vec![];
    // project: m4[0..2], y^a_0,y^a_63,y^b_5,y^c_1,y^c_63, h[0],h[50], u[0],u[64],u[70],u[300], one word of two columns, two pin words: 13 F + 4 K = 43 words = 2752 bits
    for s in 0..2752 + 40 { let (mut c, _) = Client::new(p, x, z.clone(), [s, 5, 5, 5], None); let zz = c.pin(&[3; 4]).unwrap(); let mut m = vec![c.round(&(0..16).map(f).collect::<Vec<_>>()).unwrap()];
        for r in 2..8 { m.push(c.round(&[f(100 + r), f(200 + r)][..if r == 6 { 2 } else { 1 }]).unwrap()); } let o = c.open(&(0..64).map(|i| i * 5).collect::<Vec<_>>()).unwrap(); assert!(c.open(&[0]).is_none());
        let mut v: Vec<u64> = [m[3][0], m[3][1], m[4][0], m[4][63], m[4][69], m[4][129], m[4][191], m[5][0], m[5][50], m[6][0], m[6][64], m[6][70], m[6][300]].iter().flat_map(|a| a.0).collect(); v.extend([o[0].col[0], o[63].col[0], zz[0], zz[2247]]); rows.push(v); }
    let b = rows[0].clone(); for r in rows.iter_mut() { for (a, c) in r.iter_mut().zip(&b) { *a ^= c; } } let mut rk = 0;
    for c in 0..2752 { if let Some(q) = (rk..rows.len()).find(|&i| rows[i][c / 64] >> (c % 64) & 1 == 1) { rows.swap(rk, q); let pv = rows[rk].clone(); for i in rk + 1..rows.len() { if rows[i][c / 64] >> (c % 64) & 1 == 1 { for (a, d) in rows[i].iter_mut().zip(&pv) { *a ^= d; } } } rk += 1; } }
    assert_eq!(rk, 2752); }

fn setp(p: Par, n: usize) -> (Vec<Client>, Vec<Vec<Dg>>) { (0..n).map(|i| { let (z, x) = witness(&p, &[i as u64, 1, 2, 3]); Client::new(p, x, z, [i as u64, 9, 9, 9], None) }).unzip() }
fn accp(p: &Par, pf: &Proof) -> Option<usize> { verify(p, pf, &mut Calls::default()).map(|v| v.len()) }
/// three groups in a transcript that absorbed a cap of two: only the cap check can reject
#[test] fn group_cap() { assert_eq!(acc(&go(4, 2, None, false, &|_, _| false, false, &|_, _, _| ())), Some(4)); assert_eq!(acc(&go(4, 3, None, false, &|_, _| false, false, &|_, _, _| ())), None); }
#[test] fn retry_singletons() { let p = Par { gmax: 8, shuffle: false, ..P }; let (mut c, k) = setp(p, 6); let v = run_retry(&p, &mut c, &k, 2, true, &|i, r| i < 2 && r >= 8, true, &|_, _, _| (), &mut Stats::default());
    assert_eq!(v.iter().map(|f| accp(&p, f)).collect::<Vec<_>>(), vec![Some(0), Some(4)]); }
#[test] fn short_caps_and_repeats() { let (mut c, mut k) = setup(3, None, false); k[1].truncate(2); assert_eq!(acc(&run(&P, &mut c, &k, 1, &|_, _| false, true, &|_, _, _| (), &mut Stats::default())), Some(2));
    let (mut c, mut k) = setup(2, None, false); let (z, x) = witness(&P, &[0, 1, 2, 3]); let (d, e) = Client::new(P, x, z, [5, 5, 5, 5], None); c.push(d); k.push(e); assert_eq!(acc(&run(&P, &mut c, &k, 1, &|_, _| false, true, &|_, _, _| (), &mut Stats::default())), Some(2)); }
#[test] fn seeded() { let p = Par { gmax: 8, seeded: true, ..P }; let go = |ng, f, tm: &dyn Fn(usize, usize, &mut Vec<F>)| { let (mut c, k) = setp(p, 3); accp(&p, &run(&p, &mut c, &k, ng, &|_, _| false, f, tm, &mut Stats::default())) };
    assert_eq!(go(3, true, &|_, _, _| ()), Some(3)); assert_eq!(go(2, true, &|_, _, _| ()), None);
    for s in 0..8 { assert_eq!(go(3, false, &|i, r, m| if i == 1 && r == s { m[3] += F::ONE }), None); } }
/// one row at 64 opened points has full rank over fresh coins (a projection only: the pads also contribute)
#[test] fn opening_rank() { let f = |i: u64| { let d = h(1, &[i, 0, 0, 0], &[0; 8]); F([d[0], d[1], d[2]]) }; let (z, x) = witness(&P, &[1, 1, 2, 3]); let p = Par { t: 2, cp: 2, ..P }; let mut rows: Vec<Vec<u64>> = vec![]; let nb = 68 * 64;
    for s in 0..nb as u64 + 40 { let (mut c, _) = Client::new(p, x, z.clone(), [s, 6, 5, 5], None); let zz = c.pin(&[3; 4]).unwrap(); let mut m = vec![c.round(&(0..16).map(f).collect::<Vec<_>>()).unwrap()];
        for r in 2..8 { m.push(c.round(&[f(100 + r), f(200 + r)][..if r == 6 { 2 } else { 1 }]).unwrap()); } let o = c.open(&(0..64).map(|i| i * 5).collect::<Vec<_>>()).unwrap();
        let mut v: Vec<u64> = o.iter().map(|a| a.col[3]).collect(); v.extend(m[6][0].0); v.push(zz[0]); rows.push(v); }
    let b = rows[0].clone(); for r in rows.iter_mut() { for (a, c) in r.iter_mut().zip(&b) { *a ^= c; } } let mut rk = 0;
    for c in 0..nb { if let Some(q) = (rk..rows.len()).find(|&i| rows[i][c / 64] >> (c % 64) & 1 == 1) { rows.swap(rk, q); let pv = rows[rk].clone(); for i in rk + 1..rows.len() { if rows[i][c / 64] >> (c % 64) & 1 == 1 { for (a, d) in rows[i].iter_mut().zip(&pv) { *a ^= d; } } } rk += 1; } }
    assert_eq!(rk, nb); }
