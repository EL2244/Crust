//! The proofs that a delegating client makes, on the BLAKE3 wallet proof.
//!   chain SHAPE     the whole statement: a chain of 500 compressions
//!   refuter SHAPE   the blind refuter's statement Phi
//!   verdict SHAPE   the decryption proof m_3 of the page on encrypted runs
use prover::{circuit::*, hash::*, prove::*, region::*, verify::*};
use std::{arch::x86_64::_rdtsc, sync::Arc};

const LINKS: usize = 500;
const DIM: usize = 2048; // dimension of the decryption key
fn tw(step: u64, i: u64) -> u64 { tweak(T_APP, 0, step, i) }
fn h4(t: u64, k: &[u64], m: &[u64]) -> Dg { h(t, &std::array::from_fn(|i| k[i]), &std::array::from_fn(|i| *m.get(i).unwrap_or(&0))) }
fn tsc() -> u64 { unsafe { _rdtsc() } }
/// bit t of 64 consecutive numbers, one per lane
fn plane(a: &[u64], t: usize) -> u64 { a.iter().enumerate().fold(0, |m, (l, x)| m | (x >> t & 1) << l) }
/// hash chain over words: twelve in the first call, eight in each later one
fn commit(w: &[u64]) -> Dg { w[12..].chunks(8).enumerate().fold(h4(tw(1, 0), w, &w[4..12]), |d, (i, c)| h4(tw(1, 1 + i as u64), &d, c)) }
fn commit_c(c: &mut Cx, w: &[Kv]) -> Dv { let mut d = c.hw(tw(1, 0), &w[..12]);
    for (i, ch) in w[12..].chunks(8).enumerate() { d = c.hw(tw(1, 1 + i as u64), &[&d[..], ch].concat()); } d }
/// Every row above only defines a value, so the trapdoor branch covers the one claim left: the commitment matches and diff is zero.
fn close(c: &mut Cx, cm: &Dg, cm_c: &Dv, diff: &[Kv]) { let inner = c.hw(tw(2, 0), &[&cm_c[..], diff].concat()); c.publish_or_preimage(&h4(tw(2, 0), cm, &[]), &inner, [0; 12], &[0; 4]); }
/// commit a node as a word
fn fix(r: &mut Region, n: N, io: bool) -> u32 { let w = r.and(n, r.one, 0); r.io[w as usize] = io; w }
fn ids(r: &mut Region, w: u32, n: usize) -> Vec<N> { (0..n as u32).map(|i| r.id(w + i)).collect() }
fn one_hot(r: &mut Region, bits: &[N]) -> Vec<u32> { let mut e = vec![0u32];
    for &b in bits { let nb = r.not(b); let p: Vec<N> = e.iter().map(|&w| r.id(w)).collect(); e = [nb, b].iter().flat_map(|&x| p.iter().map(move |&y| (x, y))).collect::<Vec<_>>().into_iter().map(|(x, y)| r.and(x, y, 0)).collect(); } e }

/// w = start, (fresh input, checkpoint) ...; the last checkpoint is the statement x
fn chain(seed: u64) -> (Vec<u64>, Dg) { let mut w = prg(&[seed, 1, 0, 0], 0, 8 * LINKS + 4);
    for j in 0..LINKS { let o = h4(tw(0, j as u64), &w[8 * j..], &w[8 * j + 4..8 * j + 8]); w[8 * j + 8..8 * j + 12].copy_from_slice(&o); }
    let x = std::array::from_fn(|i| w[8 * LINKS + i]); w.truncate(8 * LINKS); (w, x) }
/// the client's own check: recompute the chain link by link
fn check(w: &[u64], x: &Dg) -> bool { let mut a: Dg = std::array::from_fn(|i| w[i]); let mut ok = true;
    for j in 0..LINKS { a = h4(tw(0, j as u64), &a, &w[8 * j + 4..8 * j + 8]); ok &= a[..] == *w.get(8 * j + 8..8 * j + 12).unwrap_or(x); } ok }

type Build = Box<dyn Fn(&mut Cx)>;

fn chain_circuit(seed: u64, bad: bool) -> Build { let (mut w, x) = chain(seed); w[100] ^= bad as u64;
    Box::new(move |c| { let mut a = c.digest(&std::array::from_fn(|i| w[i]));
        for j in 0..LINKS { let t = c.ck(tw(0, j as u64)); let p = a.clone(); a = c.h(&t, &std::array::from_fn(|i| if i < 4 { In::Wire(&p[i]) } else if i < 8 { In::New(w[8 * j + i]) } else { In::Zero })).1; }
        c.publish_or_preimage(&x, &a, [0; 12], &[0; 4]); }) }

/// Phi for a random ciphertext (a, b) modulo 2^22 under a binary key; the top nine bits of the rounded phase name the segment, which tests can choose.
fn refuter_circuit(sh: &Shape, seed: u64, bad: bool, want: Option<u64>) -> Build { const Q: usize = 22;
    let (w, x) = chain(seed); let g = prg(&[seed, 2, 0, 0], 0, 45 + DIM); let (key, nu, ct) = (g[..40].to_vec(), g[40..44].to_vec(), &g[44..]); // key = salt, K, s
    let cm = commit(&key); let sd = h4(tw(3, 0), &key[4..], &nu); let mut d: Vec<u64> = (0..2 * LINKS).flat_map(|i| h4(tw(4, i as u64), &sd, &[])).zip(&w).map(|(p, x)| p ^ x).collect(); d.extend(x);
    let (a, mut b): (Vec<u64>, u64) = (ct[1..].iter().map(|x| x.wrapping_neg()).collect(), ct[0].wrapping_add(1 << (Q - 10)));
    let mut j = (0..DIM).fold(b, |s, i| s.wrapping_add(a[i] * (key[8 + i / 64] >> (i % 64) & 1))) >> (Q - 9) & 511;
    if let Some(t) = want { b = b.wrapping_add(t.wrapping_sub(j) << (Q - 9)); j = t; } let j = j as usize; let seg = |j: usize| if j < LINKS { j } else { 0 };
    d[8 * seg(j) + 5] ^= bad as u64;
    let mut r = Region::new(); let s: Vec<u32> = (0..DIM / 64).map(|_| r.word(true)).collect();
    let cols = (0..Q).map(|t| s.iter().enumerate().map(|(k, &w)| r.leaf(w, plane(&a[64 * k..64 * k + 64], t), 0)).collect::<Vec<_>>().into_iter().chain([r.leaf(0, b >> t & 1, 0)]).filter(|&n| n != 0).collect()).collect();
    let o = r.columns(cols, (1 << Q) - 1); let mut p: Vec<u32> = o.into_iter().map(|n| fix(&mut r, n, false)).collect();
    for k in 0..6 { let (u, v): (Vec<N>, Vec<N>) = p.iter().map(|&w| (r.id(w), r.leaf(w, !0, 1 << k))).unzip(); let w = r.add(&u, &v); p = (w..w + Q as u32).collect(); } // every lane holds the sum
    let bits: Vec<N> = p[Q - 9..].iter().map(|&w| r.id(w)).collect(); let (lo, m, hi) = (one_hot(&mut r, &bits[..3]), one_hot(&mut r, &bits[3..6]), one_hot(&mut r, &bits[6..]));
    let up: Vec<u32> = (0..64).map(|i| { let (x, y) = (r.id(m[i % 8]), r.id(hi[i / 8])); r.and(x, y, 0) }).collect();
    // table entry: twelve words of d, the tweaks of three pad blocks and of the link, and whether the last four words are padded
    let entry = |j: usize, k: usize| { let j = seg(j); match k { 0..=11 => d[8 * j + k], 12..=14 => tw(4, (2 * j + k - 12) as u64), 15 => tw(0, j as u64), _ => (j + 1 < LINKS) as u64 } };
    let out: Vec<u32> = (0..17).map(|k| { let mut acc = 0; for u in 0..8 { let t = r.sum((0..64).map(|v| (up[v], entry(8 * v + u, k), 0)).collect()); let e = r.id(lo[u]); let w = r.and(e, t, acc); acc = r.id(w); if u == 7 { r.io[w as usize] = true; return w; } } 0 }).collect();
    r.place(sh); let mut iw = vec![0; r.io.len()]; iw[0] = !0; for (k, &w) in s.iter().enumerate() { iw[w as usize] = key[8 + k]; } let r = Arc::new(r);
    Box::new(move |c| { let v = c.region(&r, &iw); let o: Vec<Kv> = out.iter().map(|&w| v[w as usize].clone()).collect();
        let kw: Vec<Kv> = key[..8].iter().map(|&x| c.word(x)).chain(s.iter().map(|&w| v[w as usize].clone())).collect(); let cm_c = commit_c(c, &kw);
        let nk: Vec<Kv> = kw[4..8].iter().cloned().chain(nu.iter().map(|&x| c.ck(x))).collect(); let sd = c.hw(tw(3, 0), &nk);
        let mut w = vec![]; for i in 0..3 { let p = c.h(&o[12 + i], &std::array::from_fn(|k| if k < 4 { In::Wire(&sd[k]) } else { In::Zero })).1;
            for k in 0..4 { let p = if i == 2 { c.mulk(&o[16], &p[k]) } else { p[k].clone() }; w.push(p.xor(&o[4 * i + k])); } }
        let y = c.h(&o[15], &std::array::from_fn(|k| if k < 8 { In::Wire(&w[k]) } else { In::Zero })).1;
        let diff: Vec<Kv> = (0..4).map(|k| y[k].xor(&w[8 + k])).collect(); close(c, &cm, &cm_c, &diff); }) }

/// m_3: seventeen coefficients of the phase modulo q0, under a ternary key, equal v + p e with -4096 <= e < 4096.
fn verdict_circuit(sh: &Shape, seed: u64, bad: bool) -> Build { const J: usize = 17; let (p, q) = (65537u64, 483 * (1 << 21) + 1u64);
    let g = prg(&[seed, 3, 0, 0], 0, 68 + 2 * J + DIM); let key = g[..68].to_vec(); // salt, bits for -1, bits for +1 where -1 is unset
    let bit = |w: usize, i: usize| key[w + i / 64] >> (i % 64) & 1; let c1: Vec<u64> = g[68 + 2 * J..].iter().map(|x| x % q).collect();
    let a: Vec<Vec<u64>> = (0..J).map(|o| (0..DIM).map(|i| if i <= o { c1[o - i] } else { (q - c1[DIM + o - i]) % q }).collect()).collect();
    let na: Vec<Vec<u64>> = a.iter().map(|a| a.iter().map(|x| (q - x) % q).collect()).collect();
    let sum: Vec<u64> = (0..J).map(|o| (0..DIM).map(|i| if bit(4, i) == 1 { na[o][i] } else { bit(36, i) * a[o][i] }).sum()).collect();
    let v: Vec<u64> = (0..J).map(|o| if o == 0 { 1 } else { g[68 + o] % p }).collect(); let e: Vec<u64> = (0..J).map(|o| 4096 - 2473 + g[68 + J + o] % 4946).collect();
    let mut c0: Vec<u64> = (0..J).map(|o| (v[o] + p * e[o] + 4096 * q - 4096 * p - sum[o]) % q).collect(); let k: Vec<u64> = (0..J).map(|o| (sum[o] + c0[o] + 4096 * p - v[o] - p * e[o]) / q).collect(); c0[0] -= bad as u64;
    let mut r = Region::new(); let sw: Vec<u32> = (0..64).map(|_| r.word(true)).collect();
    let sm: Vec<u32> = (0..32).map(|i| { let (x, y) = (r.id(sw[i]), r.id(sw[32 + i])); let x = r.not(x); r.and(x, y, 0) }).collect();
    let mut vs: Vec<(Vec<u32>, Vec<(usize, usize)>)> = (0..J).map(|o| { let cols = (0..30).map(|t| (0..32).map(|i| r.sum(vec![(sw[i], plane(&na[o][64 * i..64 * i + 64], t), 0), (sm[i], plane(&a[o][64 * i..64 * i + 64], t), 0)])).filter(|&n| n != 0).collect()).collect();
        let n = r.columns(cols, 32 * q); (n.into_iter().map(|n| fix(&mut r, n, false)).collect(), vec![(o, 0)]) }).collect();
    for lv in 0..6 { let hf = 32u8 >> lv; let lo = (0..64).filter(|l| l & hf == 0).fold(0u64, |m, l| m | 1 << l); // halve the lanes of each sum, and let two words share one
        vs = vs.chunks(2).map(|pr| { let n = pr[0].0.len(); let at = |i: usize, t: usize, m: u64, o: u8| pr.get(i).filter(|_| t < n).map_or((0, 0, 0), |x| (x.0[t], m, o));
            let (x, y): (Vec<N>, Vec<N>) = (0..=n).map(|t| (r.sum(vec![at(0, t, lo, 0), at(1, t, lo, hf)]), r.sum(vec![at(0, t, !lo, 64 - hf), at(1, t, !lo, 0)]))).unzip(); let w = r.add(&x, &y);
            ((w..=w + n as u32).collect(), pr.iter().enumerate().flat_map(|(i, x)| x.1.iter().map(move |&(o, l)| (o, l + i * hf as usize))).collect()) }).collect(); }
    let (sw_, at) = vs.pop().unwrap(); let lanes = |x: &[u64], t: usize| at.iter().fold(0u64, |m, &(o, l)| m | (x[o] >> t & 1) << l);
    let (ew, kw) = (r.io.len() as u32, r.io.len() as u32 + 13); for _ in 0..25 { r.word(false); } let (en, kn) = (ids(&mut r, ew, 13), ids(&mut r, kw, 12));
    let cst: Vec<u64> = c0.iter().map(|x| x + 4096 * p).collect(); let (mut l, mut m): (Vec<Vec<N>>, Vec<Vec<N>>) = (vec![vec![]; 42], vec![vec![]; 42]);
    for t in 0..42 { if t < sw_.len() { l[t].push(r.id(sw_[t])); } l[t].push(r.leaf(0, lanes(&cst, t), 0)); m[t].push(r.leaf(0, lanes(&v, t), 0)); }
    for (f, h) in [(p, &en), (q, &kn)] { for s in (0..30).filter(|s| f >> s & 1 == 1) { for (t, &n) in h.iter().enumerate() { m[s + t].push(n); } } }
    for c in l.iter_mut().chain(&mut m) { c.retain(|&n| n != 0); } let (l, m) = (r.columns(l, (1 << 42) - 1), r.columns(m, (1 << 42) - 1));
    let mut acc = 0; for t in 0..42 { let d = r.xor(l[t], m[t]); let x = r.xor(acc, d); let w = r.and(acc, d, x); acc = r.id(w); } let diff = fix(&mut r, acc, true);
    r.place(sh); let mut iw = vec![0; r.io.len()]; iw[0] = !0; for (i, &w) in sw.iter().enumerate() { iw[w as usize] = key[4 + i]; }
    for t in 0..13 { iw[ew as usize + t] = lanes(&e, t); } for t in 0..12 { iw[kw as usize + t] = lanes(&k, t); } let (r, cm) = (Arc::new(r), commit(&key));
    Box::new(move |c| { let v = c.region(&r, &iw); let kw: Vec<Kv> = key[..4].iter().map(|&x| c.word(x)).chain(sw.iter().map(|&w| v[w as usize].clone())).collect();
        let cm_c = commit_c(c, &kw); close(c, &cm, &cm_c, &[v[diff as usize].clone()]); }) }

/// Whether a proof forced from this circuit's witness verifies, and whether it still does for another public digest.
fn forced(sh: &Shape, f: &Build) -> (bool, bool) { let mut c = Cx::new(Mode::Setup, sh); f(&mut c); let ci = c.finish().1.unwrap(); let mut c = Cx::new(Mode::Witness, sh); f(&mut c); let w = c.finish().0;
    let mut x = w.x; prove_dbg(&ci, &ci.vk, w, &[1, 9, 9, 9], false, &mut Dbg::default()).map_or((false, false), |p| { let ok = verify(&ci, &x, &p).0; x[1] ^= 1; (ok, verify(&ci, &x, &p).0) }) }

fn main() { let a: Vec<String> = std::env::args().collect();
    assert!(a.len() == 3 && ["chain", "refuter", "verdict"].contains(&&a[1][..]), "usage: client-proofs chain|refuter|verdict SHAPE"); let sh = Shape::parse(&a[2]);
    let make = |s: u64, bad: bool| match &a[1][..] { "chain" => chain_circuit(s, bad), "refuter" => refuter_circuit(&sh, s, bad, None), _ => verdict_circuit(&sh, s, bad) };
    let mut t: [Vec<u64>; 6] = Default::default(); let mut last = String::new();
    for s in 0..41 { let (w, x) = chain(s); let t0 = tsc(); assert!(check(&w, &x)); let tc = tsc() - t0;
        let t0 = tsc(); let mut c = Cx::new(Mode::Setup, &sh); c.publish(&std::array::from_fn(|_| Kv::default())); c.finish(); let t1 = tsc(); let f = make(s, false); let mut c = Cx::new(Mode::Setup, &sh); f(&mut c); let ci = c.finish().1.unwrap(); let t2 = tsc();
        let mut c = Cx::new(Mode::Witness, &sh); f(&mut c); let n = c.n.hash; let w = c.finish().0; let (x, used) = (w.x, w.used); assert!(w.ok); let p = prove(&ci, &ci.vk, w, &[s, 9, 9, 9], false).unwrap(); let t3 = tsc();
        assert!(verify(&ci, &x, &p).0); let t4 = tsc(); let mut c = Cx::new(Mode::Witness, &sh); make(s, true)(&mut c); assert!(!c.finish().0.ok, "a false statement was accepted");
        for (v, x) in t.iter_mut().zip([tc, t1 - t0, (t2 - t1).saturating_sub(t1 - t0), t3 - t2, t4 - t3, 8 * p.len() as u64]) { v.push(x); }
        last = format!("calls {} other_blocks {} blocks {} of {}", n, ci.reg.as_ref().map_or(0, |r| r.nblk), used, sh.cap()); }
    for bad in [false, true] { assert_eq!(forced(&sh, &make(0, bad)), (!bad, false));
        if a[1] == "refuter" { for j in [0, 498, 499, 500, 511] { assert_eq!(forced(&sh, &refuter_circuit(&sh, j, bad, Some(j))), (!bad, false)); } } }
    let m = |i: usize| { let mut v = t[i].clone(); v.sort(); v[v.len() / 2] as f64 };
    println!("{} {} bits {:.1} {} | Mcycles: check {:.2} fixed_setup {:.1} layout {:.1} prove {:.1} verify {:.1} | bytes {}", a[1], a[2], sh.bits(), last, m(0) / 1e6, m(1) / 1e6, m(2) / 1e6, m(3) / 1e6, m(4) / 1e6, m(5)); }
