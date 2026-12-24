//! The band's verdict in the clear, on attempts drawn as the Lean game draws them.
mod common;
#[path = "../examples/support/net.rs"]
mod net;
use common::*;
use gyre::Held;
use gyre::band::{Band, CAP, masked, offset, response};
use gyre::circuit::{KEY_VALUES, N1, N2, Ready, apply};
use gyre::field::Shares;
use gyre::finish::{self, Key};
use mldsa::ring::{Poly, Q, centre, lifted, multiply};
use mldsa::round::{decompose, make_hint, power2rounds};
use mldsa::{Set, hash, sample};

const SET: Set = Set::MlDsa65;

fn polys<const N: usize>(v: &[u32]) -> [Poly; N] {
    core::array::from_fn(|i| core::array::from_fn(|j| v[256 * i + j]))
}

/// All that an attempt opens, with what the test needs to judge it.
struct Run {
    y: Vec<u32>,
    w1: Vec<u32>,
    d: Vec<u32>,
    c: Poly,
    hash: [u8; 64],
    e: Vec<i64>,
    psi: Vec<u32>,
    m: Vec<u32>,
    m2: Vec<u32>,
}

fn run(key: &Key, s1: &[u32], number: u64) -> Run {
    let draws = tape("band", number, 2 * N1 + 3 * N2);
    let xi = draws[..N1].to_vec();
    let m: Vec<u32> = draws[N1..2 * N1].iter().map(|v| v % (1 << 15)).collect();
    let rest = &draws[2 * N1..];
    let m2: Vec<u32> = rest[..N2].iter().map(|v| v % (1 << 13)).collect();
    let u: Vec<i64> = rest[N2..2 * N2].iter().map(|v| (v % 16) as i64).collect();
    let d = rest[2 * N2..].to_vec();
    let q = Q as i64;
    let y: Vec<u32> = xi.iter().map(|&v| (v as i64 / 8 - 523_776).rem_euclid(q) as u32).collect();
    let w = apply(&key.stock().a, &y);
    let x: Vec<u32> = (0..N2).map(|k| ((16 * (w.0[k] as i64 + 261_880) + u[k]) % q) as u32).collect();
    let lift = |k: usize| offset(d[k]) + (x[k] as i64 - offset(d[k])).rem_euclid(q);
    let w1: Vec<u32> = (0..N2).map(|k| (u[k] - lift(k)).rem_euclid(16) as u32).collect();
    let digit = |k: usize| (w1[k] + d[k] + 15) % 16 + 1;
    let ready = Ready {
        xi: Shares(xi),
        m: Shares(m.clone()),
        m2: Shares(m2.clone()),
        x: Shares(x.clone()),
        e: Shares((0..N2).map(digit).collect()),
        d: d.clone(),
    };
    let mu = key.mu(b"", &number.to_le_bytes()).unwrap();
    let challenge = finish::challenge(&mu, &d, &finish::digits(&ready).0);
    let mut psi = finish::responses(&finish::transformed(key, s1).0, &ready, &challenge).0.clone();
    masked(&mut psi, &m, &m2);
    let hash = hash::commitment_hash(SET, &mu, &polys::<6>(&w1));
    let c = sample::challenge(SET, &hash);
    let t = polys::<6>(key.t());
    let mut e = Vec::new();
    for i in 0..6 {
        e.extend(multiply(&c, &lifted(&power2rounds(&t[i]).1)).iter().map(|&v| centre(v) as i64));
    }
    Run { y, w1, d, c, hash, e, psi, m, m2 }
}

/// FIPS 204's pass on the nonce y: whether it signs, if its high bits are w1.
fn stock_signs(key: &Key, s1: &[u32], s2: &[u32], r: &Run) -> bool {
    let (w, q) = (apply(&key.stock().a, &r.y), Q as i64);
    let (s1, s2) = (polys::<5>(s1), polys::<6>(s2));
    let mut ok = true;
    for i in 0..5 {
        let cs = multiply(&r.c, &s1[i]);
        ok &= (0..256).all(|j| (signed(r.y[256 * i + j]) + signed(cs[j])).abs() < 524_288 - 196);
    }
    let mut hints = 0;
    for i in 0..6 {
        let cs = multiply(&r.c, &s2[i]);
        for j in 0..256 {
            let k = 256 * i + j;
            let v = (w.0[k] as i64 - cs[j] as i64).rem_euclid(q);
            ok &= decompose(SET, w.0[k]).0 == r.w1[k]
                && (decompose(SET, v as u32).1 as i64).abs() < 261_888 - 196;
            let (minus, plus) = ((-r.e[k]).rem_euclid(q) as u32, (v + r.e[k]).rem_euclid(q) as u32);
            hints += make_hint(SET, minus, plus) as usize;
        }
    }
    ok && hints <= 55
}

#[test]
fn accepted_attempts_are_stock_passes_at_the_expected_rate() {
    let (mut made, mut passed, mut members, mut stopped) = (0, 0, 0, 0);
    for k in 0..4 {
        let (key, s1, s2) = keygen(tape("key", 20 + k, KEY_VALUES), &mut Vec::new()).unwrap();
        for i in 0..500 {
            let number = 1000 * k + i;
            let r = run(&key, &s1, number);
            let band = Band::of(&r.d, &r.w1, &r.e, &r.psi);
            made += 1;
            members += band.len();
            if !band.opens() {
                stopped += 1;
                continue;
            }
            if band.accepts(&r.d, &r.w1, &r.e, &r.psi, &band.shares(&r.m, &r.m2).0) {
                assert!(stock_signs(&key, &s1, &s2, &r));
                let z = response(&r.psi, &r.m);
                let mut sig = vec![0; finish::SIG_BYTES];
                assert!(key.stock().assemble(&r.hash, &polys::<5>(&z), &polys::<6>(&r.w1), &mut sig));
                harness::stock::assert_verifies(key.encoded(), b"", &number.to_le_bytes(), &sig);
                harness::stock::assert_refused(key.encoded(), b"", b"another", &sig);
                passed += 1;
            }
        }
    }
    // The rate is 0.193, so 2,000 attempts give 386 with deviation 18. The band has about 85 members.
    assert!((320..450).contains(&passed), "{passed} of {made}");
    assert!((80 * made..90 * made).contains(&members), "{members}");
    assert!(stopped <= 3, "{stopped}");
}

#[test]
fn the_verdict_needs_the_masks_of_the_band() {
    let (key, s1, s2) = keygen(tape("key", 30, KEY_VALUES), &mut Vec::new()).unwrap();
    let (mut true_masks, mut zero_masks) = (0, 0);
    for i in 0..300 {
        let r = run(&key, &s1, i);
        let band = Band::of(&r.d, &r.w1, &r.e, &r.psi);
        let signs = stock_signs(&key, &s1, &s2, &r);
        let judge = |opened: &[u32]| band.accepts(&r.d, &r.w1, &r.e, &r.psi, opened);
        true_masks += (judge(&band.shares(&r.m, &r.m2).0) && !signs) as usize;
        zero_masks += (judge(&vec![0; band.len()]) && !signs) as usize;
    }
    // With the true masks nothing passes that a stock signer refuses. The control reads zeros, and passes such attempts.
    assert_eq!(true_masks, 0);
    assert!(zero_masks > 0);
}

#[test]
fn masks_are_read_in_their_range_and_wrong_counts_are_refused() {
    let (key, s1, _) = keygen(tape("key", 31, KEY_VALUES), &mut Vec::new()).unwrap();
    let accepted = |r: &Run| {
        let band = Band::of(&r.d, &r.w1, &r.e, &r.psi);
        band.len() <= CAP && band.accepts(&r.d, &r.w1, &r.e, &r.psi, &band.shares(&r.m, &r.m2).0)
    };
    let r = (0..200).map(|i| run(&key, &s1, i)).find(accepted).unwrap();
    let band = Band::of(&r.d, &r.w1, &r.e, &r.psi);
    let good = band.shares(&r.m, &r.m2).0.clone();
    let judge = |opened: &[u32]| band.accepts(&r.d, &r.w1, &r.e, &r.psi, opened);
    assert!(judge(&good));
    assert!(!judge(&good[1..]));
    // A value beyond its range is read as 0. Read whole, it would move the tested value to 0, which is refused.
    let (d, w1, e) = (vec![0; N2], vec![0; N2], vec![0; N2]);
    for (at, value, opened) in [(0, 262_144, 1 << 15), (N1, 131_072, 1 << 13)] {
        let mut psi = vec![Q / 2; N1 + N2];
        psi[at] = value;
        let band = Band::of(&d, &w1, &e, &psi);
        assert!(band.len() == 1 && band.accepts(&d, &w1, &e, &psi, &[opened]));
    }
    let mut m = r.m.clone();
    m[5] += 1 << 15;
    assert_eq!(response(&r.psi, &m), response(&r.psi, &r.m));
}

#[test]
fn the_wide_circuit_prepares_and_signs() {
    let (key, s1, _) = keygen(tape("key", 32, KEY_VALUES), &mut Vec::new()).unwrap();
    let (mut passed, q) = (0, Q as i64);
    for i in 0..60u64 {
        let ready = prepare(&key, tape("wide", i, WIDE_VALUES), &mut Vec::new()).unwrap();
        assert!(ready.m.0.iter().all(|&v| v < 1 << 15) && ready.m.0.iter().any(|&v| v >= 1 << 14));
        assert!(ready.m2.0.iter().all(|&v| v < 1 << 13) && ready.m2.0.iter().any(|&v| v >= 1 << 12));
        // x less its low digit is 16 (A y + 261880), with no mask.
        let y: Vec<u32> = ready.xi.0.iter().map(|&v| (v as i64 / 8 - 523_776).rem_euclid(q) as u32).collect();
        let w = apply(&key.stock().a, &y);
        assert!((0..N2).all(|k| (ready.x.0[k] as i64 - 16 * (w.0[k] as i64 + 261_880)).rem_euclid(q) < 16));
        if let Some(sig) = sign_wide(&key, &s1, &ready, &i.to_le_bytes(), &mut Vec::new()) {
            harness::stock::assert_verifies(key.encoded(), b"", &i.to_le_bytes(), &sig);
            passed += 1;
        }
    }
    // The mean is 0.193 times 60, or 12, with deviation 3.
    assert!((3..24).contains(&passed), "{passed}");
}

/// Signatures from four parties in the wide form, and the parties that the coordinator names.
fn engine(at_once: usize, cheat: Option<net::Cheat>) -> Vec<bool> {
    let seeds = harness::seed::Seeds::Run(at_once as u64);
    let (mut meter, mut net) = (harness::Meter::new(4), net::Net::new(4, seeds));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    group.form = gyre::circuit::Form::Wide;
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let task = net::Net::task(&group, gyre::task::Kind::Sign, Some(&sharing), 8, at_once);
    net.parties[2].cheat = cheat;
    assert!(net.sign_many(&mut meter, &mut group, &task, 2).unwrap() >= 2);
    group.book.lied
}

#[test]
fn the_engine_signs_in_the_wide_form() {
    assert_eq!(engine(1, None), [false; 4]);
    assert_eq!(engine(3, None), [false; 4]);
}

#[test]
fn false_masks_on_the_band_are_dropped_and_named() {
    // At one attempt a set, the masks on the band with their tags take 240 to 450 bytes, and no other shares do.
    let cheat: net::Cheat = |_, _, mut answer| {
        if answer[0] == gyre::message::SHARES && (240..450).contains(&answer.len()) {
            answer[6] ^= 1;
        }
        Some(answer)
    };
    assert_eq!(engine(1, Some(cheat)), [false, false, true, false]);
}

#[test]
fn a_band_above_the_cap_opens_nothing() {
    let (key, s1, _) = keygen(tape("key", 33, KEY_VALUES), &mut Vec::new()).unwrap();
    let ready = prepare(&key, tape("wide", 99, WIDE_VALUES), &mut Vec::new()).unwrap();
    let challenge = finish::challenge(&[0; 64], &ready.d, &finish::digits(&ready).0);
    let mut psi = finish::responses(&finish::transformed(&key, &s1).0, &ready, &challenge).0.clone();
    masked(&mut psi, &ready.m.0, &ready.m2.0);
    let doubt = |psi: &[u32]| finish::Doubt::new(&key, &challenge, &ready.d, psi);
    assert!(doubt(&psi).goes_on() && !doubt(&psi).masks(&ready).0.is_empty());
    psi[..121].fill(0);
    assert!(!doubt(&psi).goes_on() && doubt(&psi).masks(&ready).0.is_empty() && !doubt(&psi).accepts(&[]));
}

/// Four figures of an accepted view: the room that z and the low part leave under their bounds, the hints, and the band.
fn figures(key: &Key, c: &Poly, z: &[u32], band: usize, hints: usize) -> [f64; 4] {
    let (az, t) = (apply(&key.stock().a, z), polys::<6>(key.t()));
    let mut low = 0;
    for i in 0..6 {
        let ct = multiply(c, &t[i]);
        let part = |j: usize| decompose(SET, mldsa::ring::sub(az.0[256 * i + j], ct[j])).1.abs();
        low = low.max((0..256).map(part).max().unwrap());
    }
    let top = z.iter().map(|&v| signed(v).abs()).max().unwrap();
    [(524_092 - top) as f64, (261_692 - low) as f64, hints as f64, band as f64]
}

/// The largest gap between the means of two samples, in standard errors.
fn gap(a: &[[f64; 4]], b: &[[f64; 4]]) -> f64 {
    let moments = |s: &[[f64; 4]], k: usize| {
        let n = s.len() as f64;
        let mean = s.iter().map(|v| v[k]).sum::<f64>() / n;
        (mean, s.iter().map(|v| (v[k] - mean).powi(2)).sum::<f64>() / n / n)
    };
    let one = |k| (moments(a, k).0 - moments(b, k).0).abs() / (moments(a, k).1 + moments(b, k).1).sqrt();
    (0..4).map(one).fold(0.0, f64::max)
}

#[test]
fn accepted_attempts_look_like_fitting_stock_signatures() {
    let (mut pk, mut sk) = (vec![0; finish::PK_BYTES], vec![0; 4032]);
    assert!(mldsa::keygen(SET, &[7; 32], &mut pk, &mut sk));
    let parts = mldsa::encode::sk_decode(SET, &sk);
    let (s1, s2) = (parts.s1[..5].concat(), parts.s2[..6].concat());
    let t = finish::public_vector(&sample::expand_a(SET, &parts.rho), &s1, &s2);
    let key = Key::new(&parts.rho, &t.0).unwrap();
    assert_eq!(key.encoded(), pk);
    let hints = |sig: &[u8]| sig[finish::SIG_BYTES - 1] as usize;
    let mut real = Vec::new();
    for i in 0..3000 {
        let r = run(&key, &s1, i);
        let band = Band::of(&r.d, &r.w1, &r.e, &r.psi);
        if band.opens() && band.accepts(&r.d, &r.w1, &r.e, &r.psi, &band.shares(&r.m, &r.m2).0) {
            let (z, mut sig) = (response(&r.psi, &r.m), vec![0; finish::SIG_BYTES]);
            assert!(key.stock().assemble(&r.hash, &polys::<5>(&z), &polys::<6>(&r.w1), &mut sig));
            real.push(figures(&key, &r.c, &z, band.len(), hints(&sig)));
        }
    }
    // The reduction's side: masks are drawn around a stock signature, and the view must be accepted.
    let signer = mldsa::SigningKey::expand(SET, &sk).unwrap();
    let (mut fitting, mut all, q) = (Vec::new(), Vec::new(), Q as i64);
    for i in 0..2000u64 {
        let (mut sig, mut z, mut h) = (vec![0; finish::SIG_BYTES], [[0; 256]; 5], [[false; 256]; 6]);
        assert!(signer.sign(b"", &i.to_le_bytes(), &[1; 32], &mut sig));
        assert!(mldsa::encode::sig_decode(SET, &sig, &mut z, &mut h));
        let (c, z, draws) = (sample::challenge(SET, &sig[..48]), z.concat(), tape("fit", i, 2 * N1 + 3 * N2));
        let part =
            |at: usize, len: usize, of: u32| draws[at..at + len].iter().map(|v| v % of).collect::<Vec<_>>();
        let (m, l) = (part(0, N1, 1 << 15), part(N1, N1, 8));
        let (m2, u, d) = (part(2 * N1, N2, 1 << 13), part(2 * N1 + N2, N2, 16), part(2 * N1 + 2 * N2, N2, Q));
        let phi: Vec<i64> = (0..N1).map(|k| 8 * (signed(z[k]) + 523_776) + l[k] as i64).collect();
        let mut psi: Vec<u32> = phi.iter().map(|v| v.rem_euclid(q) as u32).collect();
        let (az, t) = (apply(&key.stock().a, &z), polys::<6>(key.t()));
        let (mut w1, mut e) = (Vec::new(), Vec::new());
        for row in 0..6 {
            let (ct, ct0) = (multiply(&c, &t[row]), multiply(&c, &parts.t0[row]));
            for j in 0..256 {
                let (high, low) = decompose(SET, mldsa::ring::sub(az.0[256 * row + j], ct[j]));
                psi.push((16 * (low + 261_880)) as u32 + u[256 * row + j] - high);
                w1.push(high);
                e.push(centre(ct0[j]) as i64);
            }
        }
        masked(&mut psi, &m, &m2);
        let band = Band::of(&d, &w1, &e, &psi);
        all.push(figures(&key, &c, &z, band.len(), hints(&sig)));
        let inside = phi.iter().all(|v| (0..q).contains(v));
        if inside && band.opens() && band.accepts(&d, &w1, &e, &psi, &band.shares(&m, &m2).0) {
            fitting.push(*all.last().unwrap());
        }
    }
    // A share of 0.284 fits, so 2,000 signatures give 568 with deviation 20. The control keeps those that do not fit.
    assert!((490..650).contains(&fitting.len()), "{}", fitting.len());
    assert!(gap(&real, &fitting) < 4.0, "{}", gap(&real, &fitting));
    assert!(gap(&real, &all) > 10.0, "{}", gap(&real, &all));
}

#[test]
fn a_key_keeps_its_form_through_storage_and_resharing() {
    use gyre::circuit::Form;
    use gyre::member::Member;
    use gyre::task::{Kind, Share};
    let (mut meter, mut net) =
        (harness::Meter::new(4), net::Net::new(4, harness::seed::Seeds::Fixed("form")));
    let mut old = net.group(&[0, 1, 2, 3], 3, 1);
    old.form = Form::Wide;
    let mut sharing = net.keygen(&mut meter, &mut old).unwrap();
    for _ in 0..2 {
        let share = Share::from_bytes(&net.parties[0].share.as_ref().unwrap().to_bytes()).unwrap();
        let mut new = net.group(&[0, 1, 2, 3], 3, 1);
        net.link(&mut new, sharing.name, old.committee.name());
        for (kind, form) in
            [Kind::Sign, Kind::Reshare].into_iter().flat_map(|k| [(k, Form::Short), (k, Form::Wide)])
        {
            let mut task = net::Net::task(&old, kind, Some(&sharing), 1, 1);
            task.form = form;
            task.target = (kind == Kind::Reshare).then(|| new.committee.clone());
            let joined =
                Member::join(&net.parties[0].identity, task, 1, &old.links[0], Held::Whole(&share), &[1; 64]);
            assert_eq!(joined.is_some(), form == Form::Wide);
        }
        for form in 0..3 {
            let mut bytes = share.to_bytes()[..8322].to_vec();
            bytes[225] = form;
            bytes.extend(gyre::hash::digest(gyre::message::OF_STORED, &bytes));
            assert_eq!(Share::from_bytes(&bytes).is_some(), form < 2);
        }
        sharing = net.reshare(&mut meter, &mut old, &mut new, &sharing).unwrap().0;
        old = new;
    }
}
