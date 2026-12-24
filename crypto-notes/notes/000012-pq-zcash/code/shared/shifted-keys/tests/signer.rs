//! Honest rows pass; each planted fault is refused, and passes the same check once that check is switched off.
use shifted_keys::{keccak::*, ring::*, signer::*, wire::*, words::*};
const CHAIN: Chain = Chain { net: 1, id: [0x11; 32] };
fn rng(s: &str, i: usize) -> Xof {
    shake256(&[s.as_bytes(), &i.to_le_bytes()])
}
fn tower(p: &Params, x: &mut Xof) -> Sample {
    let (s, b) = (x.take(), x.take());
    Sample::new(p, Signer::new(s, b), Request::Tower { build: b, theta: x.take(), a: 0, n: 1, kd: ZERO, phi: x.take() }).unwrap()
}
fn draw(x: &mut Xof, m: u8) -> Draw {
    Draw { theta: x.take(), zeta: x.take(), seats: [m, 0, 255, 255] }
}
fn relation(p: &Params, w: &RowWitness) -> bool {
    let l = zip(&mv(&p.a, &nttv(&w.z)), &sc(&ntt(&w.c), &nttv(&map(&w.t1, |t| md(t << 13)))), |a, b| md(a - b));
    l == zip(&w.w1, &w.u, |a, b| md(2 * G2 * a + b))
}
#[test]
fn sizes_and_relations() {
    let p = Params::new(Scheme::Tower, CHAIN);
    let s = tower(&p, &mut rng("size", 0));
    let Request::Tower { phi, .. } = s.request else { panic!() };
    assert_eq!((s.row().len(), s.reply.len(), s.export.bytes().len(), s.request.bytes().len()), (7232, 4672, 5952, 164));
    assert!(relation(&p, &verify_row(&p, &s.row(), &phi, 1).unwrap()) && s.link.holds(&p));
    assert!(verify_row(&p, &s.row(), &phi, 0).is_none() && verify_row(&p, &s.row(), &ZERO, 1).is_none());
    assert!(Export::parse(&s.export.bytes()) == Some(s.export.clone()) && Request::parse(&s.request.bytes()) == Some(s.request.clone()));
    let p = Params::new(Scheme::Debt, CHAIN);
    let mut x = rng("size", 1);
    let (b, m, iota) = (x.take(), x.take(), x.take());
    let s = dummy(&p, x.take(), Request::Debt { build: b, theta: x.take(), a: 0, kd: ZERO, m, iota }).unwrap();
    assert_eq!((s.row().len(), s.reply.len()), (7264, 4704));
    let (f, kd, w) = verify_debt_row(&p, &s.row(), &iota).unwrap();
    assert!(relation(&p, &w) && kd == s.shift.kd && f == debt_words(&p, &s.shift.sr, s.shift.a, &m, &iota).2 && verify_debt_row(&p, &s.row(), &m).is_none());
    let p = Params::new(Scheme::Twice, CHAIN);
    for (m, len) in [(2, 14496), (3, 21728)] {
        let mut sg = vec![None; m];
        sg[0] = Some(Signer::new(x.take(), x.take()));
        let phi = x.take();
        let (rows, ss) = twice_rows(&p, &draw(&mut x, m as u8), &sg, &[9; 32], &phi).unwrap();
        assert_eq!(rows.len(), len);
        assert!(verify_rows(&p, &rows, m, &phi).unwrap().iter().all(|r| relation(&p, &r.1)) && ss.iter().all(|s| s.link.holds(&p)));
        let mut bad = rows.clone();
        bad[0] ^= 1;
        assert!(verify_rows(&p, &bad, m, &phi).is_none());
        let mut bad = rows.clone();
        bad[32..].rotate_left(ROW);
        assert!(verify_rows(&p, &bad, m, &phi).is_none());
    }
}
/// Every seventh bit, and every bit of the last 128 bytes.
#[test]
fn flipped_bits_are_refused() {
    let p = Params::new(Scheme::Tower, CHAIN);
    let s = tower(&p, &mut rng("flip", 0));
    let Request::Tower { phi, .. } = s.request else { panic!() };
    for i in (0..8 * ROW).filter(|i| i % 7 == 0 || *i >= 8 * (ROW - 128)) {
        let mut r = s.row();
        r[i / 8] ^= 1 << (i % 8);
        assert!(verify_row(&p, &r, &phi, 1).is_none(), "{i}")
    }
}
/// Rows that break exactly one of the verifier's checks.
#[test]
fn each_check_is_needed() {
    for scheme in [Scheme::Tower, Scheme::Twice] {
        let p = Params::new(scheme, CHAIN);
        let mut x = rng("check", 0);
        let k = Secret::new(&p, &x.take());
        let ex = k.export(&p);
        let (b, mu) = (x.take(), x.take());
        let s = first_shift(&p, &ex, &x.take(), 0);
        let sig = sign(&p, &k, &s, &b, &mu, Quirk::default()).unwrap().0;
        let only = |c: Check, key: &[u8], mu: &B64, sig: &[u8]| {
            assert!(verify(&p, key, mu, sig).is_none() && verify_without(&p, key, mu, sig, Some(c)).is_some(), "{c:?}")
        };
        let h = SIG - 128;
        let n = sig[SIG - 1] as usize;
        let mut g = sig.clone();
        g[h + n] = 1;
        only(Check::Padding, &s.key, &mu, &g);
        let mut g = sig.clone();
        g.swap(h, h + 1);
        only(Check::Order, &s.key, &mu, &g);
        only(Check::Hash, &s.key, &x.take(), &sig);
        // a signer that skips its final test, on shifts that are too wide or leave too large a remainder
        let rekey = |r: V7, de: i32| {
            let t = zip(&ex.t, &p.f(&s.a1, &s.a2), |a, b| md(a + b));
            let v = p.f(&r, &t);
            let mut t1 = map(&v, |x| p2r(x).0);
            let mut e = map(&v, |x| p2r(x).1);
            t1[0][0] -= de;
            e[0][0] += de << 13;
            Shift { r, key: planes(&t1, 10), t1, e, ..s.clone() }
        };
        let find = |c: Check, mut make: Box<dyn FnMut(usize) -> Shift + '_>| {
            for i in 0..4000 {
                let w = make(i);
                let mu = rng("mu", i).take();
                let g = sign(&p, &k, &w, &b, &mu, Quirk { no_final: true, ..Quirk::default() }).unwrap().0;
                if verify(&p, &w.key, &mu, &g).is_none() && verify_without(&p, &w.key, &mu, &g, Some(c)).is_some() {
                    assert!(c == Check::T1 || sign(&p, &k, &w, &b, &mu, Quirk::default()) == Err(Refusal::Final));
                    return;
                }
            }
            panic!("{c:?}")
        };
        let sized = |i: usize, big: i32| {
            let mut y = rng("r", i);
            loop {
                let mut r = s.r;
                r[0][0] = big;
                r[1] = std::array::from_fn(|_| y.byte() as i32);
                let w = rekey(r, 0);
                if within(&w.t1, 1, 1022) {
                    break w;
                }
            }
        };
        find(Check::Z, Box::new(|i| sized(i, if scheme == Scheme::Tower { 250000 } else { 125000 })));
        find(Check::U, Box::new(|_| rekey(s.r, if s.t1[0][0] > 512 { 24 } else { -24 })));
        find(
            Check::T1,
            Box::new(|i| {
                let mut y = rng("t", i);
                loop {
                    let mut r = s.r;
                    r[1] = std::array::from_fn(|_| y.byte() as i32);
                    let w = rekey(r, 0);
                    if !within(&w.t1, 1, 1022) {
                        break w;
                    }
                }
            }),
        );
    }
}
#[test]
fn links_refuse_false_witnesses() {
    let p = Params::new(Scheme::Tower, CHAIN);
    let mut x = rng("link", 0);
    let (s, o) = (tower(&p, &mut x), tower(&p, &mut x));
    let mut l = s.link.clone();
    l.h = o.link.h;
    assert!(l.ranges() && !l.equation(&p));
    let mut l = s.link.clone();
    l.e[0][0] += 8192;
    l.t1[0][0] -= 1;
    assert!(!l.ranges() && l.equation(&p));
    let mut l = s.link.clone();
    l.salt[0] ^= 1;
    assert!(l.holds(&p) && l.lk(&p) != s.export.lk(&p));
}
#[test]
fn devices_refuse_bad_requests() {
    let p = Params::new(Scheme::Tower, CHAIN);
    let s = tower(&p, &mut rng("req", 0));
    let q = s.request.bytes();
    assert_eq!(s.signer.reply(&p, &q), s.reply);
    assert_eq!(s.signer.reply(&p, &q[1..]), [1]);
    for i in 1..q.len() {
        let mut q = q.clone();
        q[i] ^= 4;
        let r = s.signer.reply(&p, &q);
        assert_eq!(r[0], if i <= 32 { 2 } else { 3 });
        assert!(r.len() <= 33)
    }
    assert_eq!(s.signer.reply(&Params::new(Scheme::Debt, CHAIN), &q), [1]);
    assert_eq!(s.signer.reply(&Params::new(Scheme::Tower, Chain { net: 2, ..CHAIN }), &q), [3]);
}
/// The masks of scheme 3 and the shifts fill their ranges evenly: z of a signature is uniform on its box before the wide shift.
#[test]
fn responses_fill_the_box() {
    let p = Params::new(Scheme::Twice, CHAIN);
    let mut cnt = [0f64; 12];
    for i in 0..40 {
        let mut x = rng("box", i);
        let phi = x.take();
        let (rows, ss) = twice_rows(&p, &draw(&mut x, 2), &[None, None], &[1; 32], &phi).unwrap();
        for (w, s) in verify_rows(&p, &rows, 2, &phi).unwrap().iter().zip(&ss) {
            assert!(within(&s.shift.r, -4094, 4093));
            for v in zip(&w.1.z, &sc(&ntt(&w.1.c), &nttv(&s.shift.r)), |a, b| a - b).iter().flatten() {
                let b = p.g - p.beta;
                assert!(v.abs() < b);
                cnt[((v + b) as i64 * 12 / (2 * b as i64)) as usize] += 1.
            }
        }
    }
    let e = cnt.iter().sum::<f64>() / 12.;
    assert!(cnt.iter().map(|c| (c - e) * (c - e) / e).sum::<f64>() < 40.);
}
