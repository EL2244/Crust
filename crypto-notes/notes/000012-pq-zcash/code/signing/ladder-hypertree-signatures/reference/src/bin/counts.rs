//! Call and byte counts of the two-pass signer over 200 messages per set.
use ladder::hash::*; use ladder::signer::{guarded::*, *};
fn hs(v: &[(u32, usize)]) -> Vec<u32> { v.iter().flat_map(|&(a, n)| vec![a; n]).collect() }
fn main() { let mut r = Rng::new(1);
    for (nm, s) in [("coded", Set::coded(&hs(&[(10, 1), (5, 10)]), 4, 75, 8)), ("coded", Set::coded(&hs(&[(10, 1), (6, 6), (5, 3)]), 4, 66, 10)), ("coded", Set::coded(&hs(&[(10, 1), (5, 6), (4, 6)]), 3, 68, 10)), ("skip", Set::skip(&hs(&[(10, 1), (7, 2), (6, 6)]), 4, 74, 10)), ("coded", Set::coded(&hs(&[(12, 1), (8, 5), (7, 1)]), 4, 86, 10)), ("uncoded", Set::uncoded(&hs(&[(9, 1), (5, 11)]), 3, 89, 8))] {
        let (k, g) = count(|| Key::new(2, &s)); let (mut v, mut by) = (vec![], (0, 0, 0, 0));
        for i in 0..200 { let m = if i == 0 { [1, 2, 3, 4] } else { r.dg() }; let (o, c) = count(|| k.dev.one(&k.ak, Some(&k.tau), &|| m, 0, None, Fault::None).unwrap()); v.push(c);
            if i < 3 { let g = k.sign(&m); assert!(verify(&s, &k.ak, &m, &g)); let (w, cw) = count(|| k.dev.session(&k.ak, Some(&k.tau), &|| m, 1, true, NF).unwrap()); assert!(o.clear.starts_with(&w.out)); by = (o.clear.len(), o.tags.len(), w.out.len(), c - cw / 2); } }
        v.sort(); println!("{nm} heights {:?} rows {} setup per pass {} sign per pass mean {} p99 {} bytes {} chunks {}; stop at level 1: bytes {} calls saved {}", s.hs, s.rows(), g / 2, v.iter().sum::<u64>() / 200, v[197], by.0, by.1, by.2, by.3); }
    // The signer with all the defenses: unpadded means without the fingerprint, to price shared roots, then the main set's fixed pass.
    for (s, share) in [(hs(&[(10, 1), (5, 10)]), 75, 8), (hs(&[(12, 1), (8, 5), (7, 1)]), 86, 10)].iter().flat_map(|(h, l, g)| [false, true].map(|x| (Set::coded(h, 4, *l, *g), x))) {
        let c = Scheme { s, share }; let mut g = Guarded::new([2, 7, 7, 7], &c, !0 >> 1); g.calls.clear(); let k = g.keygen(&Z, Z); let f = count(|| fingerprint(&c, g.v)).1; let (mut t, mut o) = (0, (0, 0));
        for i in 0..200 { let m = r.dg(); let (p, n) = count(|| g.session(&Request { path: Z, ak: k.0, tau: k.1, m, stop: Some(0) }, &|| m, true, Z, &[]).unwrap()); t += n / 2 - f; o = (p.out.len(), p.times.len()); if i < 3 { assert!(c.verify(&k.0, &m, &c.expand(&k.0, &m, &p.out, &k.2))); } }
        println!("guarded, heights {:?} shared roots {share} rows {} sign per pass mean {} fingerprint {f} bytes {} chunks of whole items {}", c.s.hs, c.rows(), t / 200, o.0, o.1); }
    let g = Guarded::new([2, 7, 7, 7], &Scheme { s: Set::coded(&hs(&[(10, 1), (5, 10)]), 4, 75, 8), share: false }, 26210);
    println!("guarded main set, T0 {}: calls in every signing pass {}, in a pass of key generation {}", g.t0, g.calls[0], count(|| g.keygen(&Z, Z)).1 / 2); }
